//! The workspace's integration-test + benchmark suite (and the committed
//! circuit fixtures), gathered into one `publish = false` crate.
//!
//! Why a crate (not loose `/tests` files): the `#[svm_test]` cdylibs that
//! `svm-unit-test` generates depend on this crate's *lib*, so the fixture
//! `const`s must live here; and the CLI integration tests need to locate the
//! `xark` binary, which [`xark_bin`] does. The lib stays no_std / SBF-buildable
//! (only `xark-verifier` is a normal dependency, re-exported below); the
//! heavier test deps are dev-dependencies.
#![cfg_attr(any(target_os = "solana", target_arch = "bpf"), no_std)]

pub use xark_verifier::*;

// Re-export the BN254 group-op crate so the `#[svm_test]` cdylibs that
// svm-unit-test generates can reach it as `xark_tests::solana_nostd_alt_bn128`.
// Each generated cdylib's Cargo.toml only carries `xark-tests = { path = ... }`
// as its direct dep — the inner crate's deps are not in scope under cargo's
// resolver, so a bare `use solana_nostd_alt_bn128::...` in a #[svm_test] body
// fails to link on the SBF target. Routing through this re-export is the
// stable way to share the API.
pub use solana_nostd_alt_bn128;

/// The Cargo profile a test binary was built with, from either
/// `target/<profile>/deps/<test>` or
/// `target/<profile>/build/<pkg>/<hash>/out/<test>`.
#[cfg(not(any(target_os = "solana", target_arch = "bpf")))]
fn profile_from_exe(exe: &std::path::Path) -> Option<String> {
    exe.ancestors()
        .find_map(|dir| match dir.file_name()?.to_str()? {
            "deps" | "build" => dir.parent()?.file_name()?.to_str().map(str::to_string),
            _ => None,
        })
}

#[cfg(not(any(target_os = "solana", target_arch = "bpf")))]
fn publish_xark_copy(built: &std::path::Path, copy: &std::path::Path) -> std::io::Result<()> {
    use std::{fs, io::ErrorKind};

    let tmp = copy.with_extension(format!("{}.tmp", std::process::id()));
    let published = fs::copy(built, &tmp).and_then(|_| match fs::hard_link(&tmp, copy) {
        // Another test process placed its complete copy first. Leave that inode
        // in place because a running CLI can look itself up by path.
        Err(error) if error.kind() == ErrorKind::AlreadyExists => Ok(()),
        // Some filesystems (FAT, several FUSE and network mounts) refuse hard
        // links; the plain rename keeps the copy usable there.
        Err(error)
            if matches!(
                error.kind(),
                ErrorKind::Unsupported | ErrorKind::PermissionDenied
            ) =>
        {
            fs::rename(&tmp, copy)
        }
        result => result,
    });
    let removed = match fs::remove_file(&tmp) {
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(()),
        result => result,
    };
    published?;
    removed
}

/// Path to the built `xark` CLI binary, for the CLI integration tests.
/// Returns the `xark` CLI binary path.
#[cfg(not(any(target_os = "solana", target_arch = "bpf")))]
pub fn xark_bin() -> std::path::PathBuf {
    use std::sync::OnceLock;
    static BIN: OnceLock<std::path::PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let workspace_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        // The `xark` CLI (a workspace member → workspace target dir).
        // Always (re)build it with `--features debug` — do NOT reuse a pre-built
        // `target/release/xark`: the surrounding `cargo test --workspace` builds it
        // *without* the feature, and this harness asserts on the `debug`-only
        // diagnostic markers (`cached=`, timing). cargo cache-hits when it's already
        // debug-built, so this only recompiles after a non-debug workspace build.
        let exe = "xark";
        // A debug test build still gets a release `xark`.
        let profile = std::env::current_exe()
            .ok()
            .as_deref()
            .and_then(profile_from_exe)
            .filter(|p| p != "debug")
            .unwrap_or_else(|| "release".into());
        let status = std::process::Command::new(env!("CARGO"))
            .args([
                "build",
                "--profile",
                &profile,
                "--features",
                "debug",
                "-p",
                "xark-cli",
                "--bin",
                "xark",
            ])
            .current_dir(&workspace_root)
            .status()
            .expect("spawn cargo build for the xark CLI binary");
        assert!(status.success(), "failed to build the `xark` CLI binary");
        // A copy of its own, named for this build: another test process's cargo
        // relinks `target/release/xark` (a build without `debug`), and a test
        // starting it mid-relink got "No such file or directory".
        let built = workspace_root.join("target").join(&profile).join(exe);
        let meta = std::fs::metadata(&built).expect("the built `xark`");
        let stamp = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map_or(0, |d| d.as_nanos());
        // Still called `xark`: its usage text names it.
        let dir = workspace_root
            .join("target/xark-test-bin")
            .join(format!("{}-{stamp}", meta.len()));
        let copy = dir.join(exe);
        if !copy.exists() {
            std::fs::create_dir_all(&dir).expect("create target/xark-test-bin");
            publish_xark_copy(&built, &copy).expect("place the copy of `xark`");
        }
        copy
    })
    .clone()
}

#[cfg(all(test, not(any(target_os = "solana", target_arch = "bpf"))))]
mod cli_copy_tests {
    use super::publish_xark_copy;
    use std::{fs, path::PathBuf, time::SystemTime};

    fn temp_dir(label: &str) -> PathBuf {
        let stamp = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir =
            std::env::temp_dir().join(format!("xark-copy-{label}-{}-{stamp}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        dir
    }

    #[test]
    fn second_cli_publication_leaves_first_copy_in_place() {
        let dir = temp_dir("sequential");
        let built = dir.join("built");
        let copy = dir.join("xark");

        fs::write(&built, b"first").unwrap();
        publish_xark_copy(&built, &copy).unwrap();
        fs::write(&built, b"second").unwrap();
        publish_xark_copy(&built, &copy).unwrap();

        assert_eq!(fs::read(&copy).unwrap(), b"first");
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 2);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn failed_cli_copy_removes_an_incomplete_stage_without_publishing() {
        let dir = temp_dir("incomplete");
        let copy = dir.join("xark");
        let stale_stage = copy.with_extension(format!("{}.tmp", std::process::id()));
        fs::write(&stale_stage, b"incomplete").unwrap();

        let error = publish_xark_copy(&dir.join("missing"), &copy).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::NotFound);
        assert!(!copy.exists());
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
        fs::remove_dir_all(dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn concurrent_publishers_stage_distinct_executables() {
        use std::{
            os::unix::fs::PermissionsExt,
            path::Path,
            process::{Command, Stdio},
            thread,
            time::{Duration, Instant},
        };

        const CHILD_COPY: &str = "XARK_TEST_CONCURRENT_CLI_COPY";
        const TEST: &str = "cli_copy_tests::concurrent_publishers_stage_distinct_executables";

        fn wait_for(path: &Path) {
            let deadline = Instant::now() + Duration::from_secs(30);
            while !path.exists() {
                assert!(Instant::now() < deadline, "timed out waiting for {path:?}");
                thread::sleep(Duration::from_millis(1));
            }
        }

        if let Some(source) = std::env::var_os(CHILD_COPY) {
            let built = PathBuf::from(source);
            let dir = built.parent().unwrap();
            let gate = dir.join("gate");
            fs::write(gate.join(built.file_name().unwrap()), []).unwrap();
            wait_for(&gate.join("start"));
            publish_xark_copy(&built, &dir.join("xark")).unwrap();
            return;
        }

        let exe = std::env::current_exe().unwrap();
        for count in [2, 4, 8] {
            let dir = temp_dir("concurrent");
            let copy = dir.join("xark");
            let gate = dir.join("gate");
            fs::create_dir(&gate).unwrap();
            let mut publishers = Vec::new();
            for index in 0..count {
                let label = format!("publisher-{index}");
                let built = dir.join(&label);
                fs::write(&built, format!("#!/bin/sh\nprintf '%s\\n' {label}\n")).unwrap();
                fs::set_permissions(&built, fs::Permissions::from_mode(0o755)).unwrap();
                let child = Command::new(&exe)
                    .args(["--exact", TEST])
                    .env(CHILD_COPY, &built)
                    .stdin(Stdio::null())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()
                    .unwrap();
                let stage = copy.with_extension(format!("{}.tmp", child.id()));
                fs::write(stage, "incomplete staging file from an earlier run").unwrap();
                publishers.push((child, label));
            }
            // Every process has reached the publication gate before a single release.
            for (_, label) in &publishers {
                wait_for(&gate.join(label));
            }
            assert!(!copy.exists());
            fs::write(gate.join("start"), []).unwrap();

            for (child, label) in publishers {
                let output = child.wait_with_output().unwrap();
                assert!(
                    output.status.success(),
                    "{count} processes, {label}: {}\n{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
            }

            let output = Command::new(&copy).output().unwrap();
            assert!(output.status.success());
            let winner = std::str::from_utf8(&output.stdout)
                .unwrap()
                .strip_suffix('\n')
                .unwrap();
            assert!((0..count).any(|index| winner == format!("publisher-{index}")));
            assert_eq!(
                fs::read(&copy).unwrap(),
                fs::read(dir.join(winner)).unwrap()
            );
            assert_eq!(fs::read_dir(&dir).unwrap().count(), count + 2);
            fs::remove_dir_all(dir).unwrap();
        }
    }
}

/// Committed test fixtures, embedded as `const`s reachable from every
/// compilation context — including the auto-generated cdylib crates that
/// `svm-unit-test` spawns for each `#[svm_test]` body.
///
/// Update the byte contents by re-running `xark export` on the matching
/// fixture directory under `gadgets/tests/fixtures/groth16/`.
pub mod fixtures {
    /// LE Solana wire-format verifying key for the `arithmetic_square`
    /// circuit (1 public input).
    pub const ARITHMETIC_SQUARE_VK_LE: &[u8] =
        include_bytes!("../fixtures/groth16/arithmetic_square/verifying_key.solana.bin");

    /// LE Solana instruction-data blob for the `arithmetic_square` KAT:
    /// `proof_bytes (256 B) || public_inputs (32 B)`. Pass it straight into
    /// `xark_verifier::verify_proof_only(VK, INSTRUCTION_DATA)`.
    pub const ARITHMETIC_SQUARE_INSTRUCTION_DATA: &[u8] =
        include_bytes!("../fixtures/groth16/arithmetic_square/instruction_data.bin");

    /// 16 distinct valid `arithmetic_square` proofs, each `proof || input`
    /// (288 B): the batch for `verify_groth16_batch` (see `tests/batch.rs`).
    pub const ARITHMETIC_SQUARE_BATCH16: &[u8] =
        include_bytes!("../fixtures/groth16/arithmetic_square/batch16.bin");

    /// Generate the typed fixture consts (`<NAME>_VK: Verifier<N>`,
    /// `<NAME>_PROOF: Proof`, `<NAME>_INPUTS: [[u8; 32]; N]`) for one
    /// committed circuit. The `from_le_bytes` / `parse_public_inputs` const
    /// constructors check each blob's byte length against `N` at compile time,
    /// so a wrong `N` here is a build error, not a runtime one.
    macro_rules! typed_fixture {
        ($vk:ident, $proof:ident, $inputs:ident, $n:literal, $dir:literal) => {
            pub const $vk: xark_verifier::Verifier<$n> =
                xark_verifier::Verifier::from_le_bytes(include_bytes!(concat!(
                    "../fixtures/groth16/",
                    $dir,
                    "/verifying_key.solana.bin"
                )));
            pub const $proof: xark_verifier::Proof = xark_verifier::Proof::from_le_bytes(
                include_bytes!(concat!("../fixtures/groth16/", $dir, "/proof.solana.bin")),
            );
            pub const $inputs: [[u8; 32]; $n] = xark_verifier::parse_public_inputs(include_bytes!(
                concat!("../fixtures/groth16/", $dir, "/public_inputs.solana.bin")
            ));
        };
    }

    // One per committed circuit; `N` is the public-input count reported by
    // `xark export` (e.g. ecdsa's aggregate `Point`/`Fq` inputs flatten to 15).
    typed_fixture!(
        ARITHMETIC_SQUARE_VK,
        ARITHMETIC_SQUARE_PROOF,
        ARITHMETIC_SQUARE_INPUTS,
        1,
        "arithmetic_square"
    );
    typed_fixture!(
        AES128_BASIC_VK,
        AES128_BASIC_PROOF,
        AES128_BASIC_INPUTS,
        16,
        "aes128_basic"
    );
    typed_fixture!(
        ARITHMETIC_PUBLIC_INPUTS_VK,
        ARITHMETIC_PUBLIC_INPUTS_PROOF,
        ARITHMETIC_PUBLIC_INPUTS_INPUTS,
        1,
        "arithmetic_public_inputs"
    );
    typed_fixture!(
        BITWISE_BASIC_VK,
        BITWISE_BASIC_PROOF,
        BITWISE_BASIC_INPUTS,
        2,
        "bitwise_basic"
    );
    typed_fixture!(
        BLAKE2S_BASIC_VK,
        BLAKE2S_BASIC_PROOF,
        BLAKE2S_BASIC_INPUTS,
        2,
        "blake2s_basic"
    );
    typed_fixture!(
        BLAKE3_BASIC_VK,
        BLAKE3_BASIC_PROOF,
        BLAKE3_BASIC_INPUTS,
        2,
        "blake3_basic"
    );
    typed_fixture!(
        CURVE_BASIC_VK,
        CURVE_BASIC_PROOF,
        CURVE_BASIC_INPUTS,
        12,
        "curve_basic"
    );
    typed_fixture!(
        SECP256K1_ECDSA_VK,
        SECP256K1_ECDSA_PROOF,
        SECP256K1_ECDSA_INPUTS,
        10,
        "secp256k1_ecdsa"
    );
    typed_fixture!(
        SECP256R1_ECDSA_VK,
        SECP256R1_ECDSA_PROOF,
        SECP256R1_ECDSA_INPUTS,
        10,
        "secp256r1_ecdsa"
    );
    typed_fixture!(
        KECCAK_BASIC_VK,
        KECCAK_BASIC_PROOF,
        KECCAK_BASIC_INPUTS,
        2,
        "keccak_basic"
    );
    typed_fixture!(LARGE_PI_VK, LARGE_PI_PROOF, LARGE_PI_INPUTS, 16, "large_pi");
    typed_fixture!(
        MEMORY_CONST_VK,
        MEMORY_CONST_PROOF,
        MEMORY_CONST_INPUTS,
        1,
        "memory_const"
    );
    typed_fixture!(
        MEMORY_VAR_VK,
        MEMORY_VAR_PROOF,
        MEMORY_VAR_INPUTS,
        1,
        "memory_var"
    );
    typed_fixture!(MIXED_PI_VK, MIXED_PI_PROOF, MIXED_PI_INPUTS, 2, "mixed_pi");
    typed_fixture!(
        MULTI_FUNCTION_VK,
        MULTI_FUNCTION_PROOF,
        MULTI_FUNCTION_INPUTS,
        1,
        "multi_function"
    );
    typed_fixture!(
        NESTED_CALLS_VK,
        NESTED_CALLS_PROOF,
        NESTED_CALLS_INPUTS,
        1,
        "nested_calls"
    );
    typed_fixture!(
        POSEIDON_BASIC_VK,
        POSEIDON_BASIC_PROOF,
        POSEIDON_BASIC_INPUTS,
        3,
        "poseidon_basic"
    );
    typed_fixture!(
        RANGE_BASIC_VK,
        RANGE_BASIC_PROOF,
        RANGE_BASIC_INPUTS,
        1,
        "range_basic"
    );
    typed_fixture!(
        REORDER_PI_VK,
        REORDER_PI_PROOF,
        REORDER_PI_INPUTS,
        2,
        "reorder_pi"
    );
    typed_fixture!(
        RETURN_VALUES_ONLY_VK,
        RETURN_VALUES_ONLY_PROOF,
        RETURN_VALUES_ONLY_INPUTS,
        1,
        "return_values_only"
    );
    typed_fixture!(
        SHA256_BASIC_VK,
        SHA256_BASIC_PROOF,
        SHA256_BASIC_INPUTS,
        2,
        "sha256_basic"
    );
}

#[cfg(all(test, not(any(target_os = "solana", target_arch = "bpf"))))]
mod tests {
    use super::profile_from_exe;
    use std::path::Path;

    #[test]
    fn profile_is_read_from_known_cargo_layouts() {
        assert_eq!(
            profile_from_exe(Path::new("/w/target/ci/deps/it-abc")),
            Some("ci".into())
        );
        assert_eq!(
            profile_from_exe(Path::new("/w/target/ci/build/xark-tests/abc/out/it-abc")),
            Some("ci".into())
        );
        assert_eq!(
            profile_from_exe(Path::new(
                "/w/target/release/build/xark/abc/out/snapshot-abc"
            )),
            Some("release".into())
        );
        assert_eq!(
            profile_from_exe(Path::new("/w/target/debug/deps/it-abc")),
            Some("debug".into())
        );
        assert_eq!(profile_from_exe(Path::new("/w/elsewhere/it-abc")), None);
    }
}
