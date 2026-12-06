Tool record, nothing proved. Verifier rename measurement: all three rename variants built and changed the verifier bytes.

Source revision `3f7ef8d44b9` (Rust source `c88da9f6fbdf13b28290757f36ef3b03494e268d`). The archive path set was `.cargo Cargo.toml Cargo.lock audit crates docs/research/v8-r0-zk-20261009 programs tools xtask`; the source archive SHA-256 matched the recorded `d535a6c24236e96b386435447ff2490559396175cccf24760caef909618d694e`. Each source tree was extracted independently from that archive in `OFFLOADS/rename-measure-20261125/`. The recorded `OFFLOADS/node-tag-20261123/deploybuild/` build and slot scripts were copied to the lane and relocated there. The same slot admission, CPU mapping, program IDs, offline locked four-job release SBF recipe, `aspis` feature, cargo-build-sbf 3.1.13, platform-tools v1.52 and rustc 1.89.0 were used as in `evidence/node-tag-20261123/DEPLOYBUILD.md`. Time was expected in compilation. No build ran on the record machine.

Each build ran alone in a scope with MemoryHigh 6 GiB, MemoryMax 8 GiB, and MemorySwapMax 0; all scope memory event counts were zero. Free bytes before control, P, PD and F respectively: 76,385,222,656; 75,895,648,256; 75,513,778,176; 74,942,238,720 (each above 66 GiB). Wall time is the scoped command's elapsed time; peak is cgroup `memory.peak`.

| Variant | Exit | Wall | Peak bytes | Output | Size bytes | SHA-256 | Against control |
|---|---:|---:|---:|---|---:|---|---|
| Control | 0 | 44.52 s | 1,692,155,904 | `aspis_r1_cost_probe_program.so` | 956,536 | `97faf0cda9c7b798db862ba6226a677ab253c607e988f7f77d83fdc37ecc5678` | Matches recorded ELF hash |
| P: package | 0 | 48.34 s | 1,283,817,472 | `aspis_r1_cost_probe_program.so` | 956,536 | `de48ac14968888c341efc47766ca04975da2a91da023a9d177d52daad5c441cc` | Different; 79,601 differing bytes (`cmp -l` count) |
| PD: package and directory | 0 | 64.99 s | 1,218,654,208 | `aspis_r1_cost_probe_program.so` | 956,432 | `64e9fd3a9d084b2f7996fdb2ca611c4eefbb92281861fe2e79e990331b4dcd5f` | Different; 104 bytes smaller |
| F: full | 0 | 67.50 s | 1,305,362,432 | `aspis_r1_verifier.so` | 956,432 | `64e9fd3a9d084b2f7996fdb2ca611c4eefbb92281861fe2e79e990331b4dcd5f` | Different; 104 bytes smaller; same hash as PD |

P preserved all dependency keys and Rust source; the exact scratch manifest and lockfile diff is below. PD additionally renamed the crate directory and adjusted manifest paths. F additionally changed dependent keys and feature references, the program package name, and crate paths in Rust source under the program and crate `src` directories. These were mechanical edits. The scratch changes were not applied to repository source.

Section analysis used `readelf -SW` and aligned section-byte comparisons. P has the same section sizes as control; differing aligned bytes are `.text` 76,882, `.rodata` 2,162, `.data.rel.ro` 369, and `.rel.dyn` 188. PD and F have `.text` the same size (924,576 bytes), with 77,257 aligned bytes different; `.rodata` shrinks from 18,136 to 18,032 bytes, and subsequent section offsets move by 104 bytes. Other section sizes are unchanged. PD/F differ in aligned bytes in `.rodata` (15,625), `.data.rel.ro` (533), `.dynamic` (4), and `.rel.dyn` (416); alignment after changed strings can amplify these counts. `.dynsym` and `.dynstr` bytes are unchanged for all three. These observations show changed code layout/bytes and source strings; they do not establish semantic or performance equivalence or isolate the cause of each byte change.

For `strings`, counting output lines matching source paths of the form `crates/...*.rs` or `programs/...*.rs`, there are 14 in each ELF. Control and P each have nine lines containing `aspis-r1-cost-probe`; PD and F have zero old-name lines and nine containing `aspis-r1` in the corresponding shortened crate source paths (for example `crates/aspis-r1/src/verifier.rs`). P retains the old directory paths. These source paths are embedded strings; their precise runtime use was not established. The dynamic symbol/string sections are byte-identical, so their contents do not explain the differences.

No deployment, transaction, source rename in the worktree, runtime equivalence test, or formal proof was performed. The owner decision requires unchanged bytes; none of these measured variants meets that condition.

Exact P manifest and lockfile diff:

```diff
--- a/Cargo.lock
+++ b/Cargo.lock
@@ -231,7 +231,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -248,7 +248,7 @@
 version = "0.1.0"
 dependencies = [
  "aspis-core",
- "aspis-r1-cost-probe",
+ "aspis-r1",
  "aspis-statement",
  "solana-program",
 ]
--- a/crates/aspis-r1-cost-probe/Cargo.toml
+++ b/crates/aspis-r1-cost-probe/Cargo.toml
@@ -1,5 +1,5 @@
 [package]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 edition.workspace = true
 license.workspace = true
 version.workspace = true
--- a/crates/aspis-wallet/Cargo.lock
+++ b/crates/aspis-wallet/Cargo.lock
@@ -83,7 +83,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -123,7 +123,7 @@
  "aspis-core",
  "aspis-pool",
  "aspis-prover",
- "aspis-r1-cost-probe",
+ "aspis-r1",
  "aspis-registry",
  "aspis-statement",
  "base64 0.22.1",
--- a/crates/aspis-wallet/Cargo.toml
+++ b/crates/aspis-wallet/Cargo.toml
@@ -13,7 +13,7 @@
 aspis-core = { path = "../aspis-core", features = ["r0"] }
 aspis-statement = { path = "../aspis-statement", features = ["r0", "pool-v1-kernel"] }
 aspis-prover = { path = "../aspis-prover", features = ["r0"] }
-aspis-r1-cost-probe = { path = "../aspis-r1-cost-probe", features = ["r1p-check"] }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../aspis-r1-cost-probe", features = ["r1p-check"] }
 subtle = { version = "=2.6.1", default-features = false }
 zeroize = { version = "=1.8.1", features = ["derive"] }
 aspis-pool = { path = "../../programs/aspis-pool", default-features = false, features = ["no-entrypoint", "pair-forest-account-evidence"] }
--- a/programs/r1-cost-probe/Cargo.toml
+++ b/programs/r1-cost-probe/Cargo.toml
@@ -68,7 +68,7 @@
 # verifier crate now enables by default.
 private-leaf-salts = ["aspis-r1-cost-probe/private-leaf-salts"]
 [dependencies]
-aspis-r1-cost-probe = { path = "../../crates/aspis-r1-cost-probe", features = ["optimized-terminal", "program-build"] }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../../crates/aspis-r1-cost-probe", features = ["optimized-terminal", "program-build"] }
 aspis-statement = { path = "../../crates/aspis-statement", features = ["r0", "pool-v1-kernel"] }
 solana-program.workspace = true
 aspis-core = { path = "../../crates/aspis-core" }
--- a/tools/ckpt-bytes2-20261022/Cargo.lock
+++ b/tools/ckpt-bytes2-20261022/Cargo.lock
@@ -19,7 +19,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -41,5 +41,5 @@
 version = "0.1.0"
 dependencies = [
  "aspis-core",
- "aspis-r1-cost-probe",
+ "aspis-r1",
 ]
--- a/tools/ckpt-bytes2-20261022/Cargo.toml
+++ b/tools/ckpt-bytes2-20261022/Cargo.toml
@@ -5,7 +5,7 @@
 [workspace]
 [dependencies]
 aspis-core = { path = "../../crates/aspis-core", features = ["r0"] }
-aspis-r1-cost-probe = { path = "../../crates/aspis-r1-cost-probe" }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../../crates/aspis-r1-cost-probe" }
 [profile.release]
 opt-level = 3
 overflow-checks = true
--- a/tools/ckpt-bytes3-20261022/Cargo.lock
+++ b/tools/ckpt-bytes3-20261022/Cargo.lock
@@ -19,7 +19,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -41,5 +41,5 @@
 version = "0.1.0"
 dependencies = [
  "aspis-core",
- "aspis-r1-cost-probe",
+ "aspis-r1",
 ]
--- a/tools/ckpt-bytes3-20261022/Cargo.toml
+++ b/tools/ckpt-bytes3-20261022/Cargo.toml
@@ -5,7 +5,7 @@
 [workspace]
 [dependencies]
 aspis-core = { path = "../../crates/aspis-core", features = ["r0"] }
-aspis-r1-cost-probe = { path = "../../crates/aspis-r1-cost-probe" }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../../crates/aspis-r1-cost-probe" }
 [profile.release]
 opt-level = 3
 overflow-checks = true
--- a/tools/encoding-uniqueness/Cargo.lock
+++ b/tools/encoding-uniqueness/Cargo.lock
@@ -53,7 +53,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -431,7 +431,7 @@
 dependencies = [
  "aspis-core",
  "aspis-pool",
- "aspis-r1-cost-probe",
+ "aspis-r1",
  "aspis-statement",
  "solana-program",
 ]
--- a/tools/encoding-uniqueness/Cargo.toml
+++ b/tools/encoding-uniqueness/Cargo.toml
@@ -6,6 +6,6 @@
 [dependencies]
 aspis-core = { path = "../../crates/aspis-core", features = ["r0"] }
 aspis-statement = { path = "../../crates/aspis-statement", features = ["r0", "pool-v1-kernel"] }
-aspis-r1-cost-probe = { path = "../../crates/aspis-r1-cost-probe", features = ["optimized-terminal"] }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../../crates/aspis-r1-cost-probe", features = ["optimized-terminal"] }
 aspis-pool = { path = "../../programs/aspis-pool", features = ["no-entrypoint", "r1-split-checkpoint", "pair-forest-source-invariant-audit", "pair-forest-source-result-invariant-audit"] }
 solana-program = "2.3.0"
--- a/tools/fused-trace/Cargo.lock
+++ b/tools/fused-trace/Cargo.lock
@@ -421,7 +421,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -442,7 +442,7 @@
  "aspis-core",
  "aspis-pool",
  "aspis-prover",
- "aspis-r1-cost-probe",
+ "aspis-r1",
  "aspis-registry",
  "aspis-statement",
  "aspis-upload",
--- a/tools/oracle-port-ckpt-abi2/Cargo.lock
+++ b/tools/oracle-port-ckpt-abi2/Cargo.lock
@@ -19,7 +19,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -41,5 +41,5 @@
 version = "0.1.0"
 dependencies = [
  "aspis-core",
- "aspis-r1-cost-probe",
+ "aspis-r1",
 ]
--- a/tools/oracle-port-ckpt-abi2/Cargo.toml
+++ b/tools/oracle-port-ckpt-abi2/Cargo.toml
@@ -5,7 +5,7 @@
 [workspace]
 [dependencies]
 aspis-core = { path = "../../crates/aspis-core", features = ["r0"] }
-aspis-r1-cost-probe = { path = "../../crates/aspis-r1-cost-probe" }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../../crates/aspis-r1-cost-probe" }
 [profile.release]
 opt-level = 3
 overflow-checks = true
--- a/tools/oracle-port-ckpt-abi3/Cargo.lock
+++ b/tools/oracle-port-ckpt-abi3/Cargo.lock
@@ -19,7 +19,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -41,5 +41,5 @@
 version = "0.1.0"
 dependencies = [
  "aspis-core",
- "aspis-r1-cost-probe",
+ "aspis-r1",
 ]
--- a/tools/oracle-port-ckpt-abi3/Cargo.toml
+++ b/tools/oracle-port-ckpt-abi3/Cargo.toml
@@ -5,7 +5,7 @@
 [workspace]
 [dependencies]
 aspis-core = { path = "../../crates/aspis-core", features = ["r0"] }
-aspis-r1-cost-probe = { path = "../../crates/aspis-r1-cost-probe" }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../../crates/aspis-r1-cost-probe" }
 [profile.release]
 opt-level = 3
 overflow-checks = true
--- a/tools/r1-cost-probe/Cargo.lock
+++ b/tools/r1-cost-probe/Cargo.lock
@@ -421,7 +421,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -442,7 +442,7 @@
  "aspis-core",
  "aspis-pool",
  "aspis-prover",
- "aspis-r1-cost-probe",
+ "aspis-r1",
  "aspis-registry",
  "aspis-statement",
  "aspis-upload",
--- a/tools/r1-cost-probe/Cargo.toml
+++ b/tools/r1-cost-probe/Cargo.toml
@@ -25,7 +25,7 @@
 aspis-core = { path = "../../crates/aspis-core", features = ["r0"] }
 aspis-pool = { path = "../../programs/aspis-pool", features = ["no-entrypoint", "pair-forest-account-evidence", "pair-forest-verifier-lane-invariant-audit"] }
 aspis-prover = { path = "../../crates/aspis-prover", features = ["r0", "insecure-spend-fixture"] }
-aspis-r1-cost-probe = { path = "../../crates/aspis-r1-cost-probe", features = ["prover"] }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../../crates/aspis-r1-cost-probe", features = ["prover"] }
 aspis-registry = { path = "../../programs/aspis-registry", features = ["no-entrypoint"] }
 aspis-statement = { path = "../../crates/aspis-statement", features = ["r0", "pool-v1-kernel"] }
 aspis-upload = { path = "../../programs/aspis-upload", features = ["no-entrypoint"] }
--- a/tools/r1-hash-input-counter/Cargo.lock
+++ b/tools/r1-hash-input-counter/Cargo.lock
@@ -31,7 +31,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -162,7 +162,7 @@
 dependencies = [
  "aspis-core",
  "aspis-prover",
- "aspis-r1-cost-probe",
+ "aspis-r1",
  "aspis-statement",
  "serde_json",
  "sha2",
--- a/tools/r1-hash-input-counter/Cargo.toml
+++ b/tools/r1-hash-input-counter/Cargo.toml
@@ -13,7 +13,7 @@
 [dependencies]
 aspis-core = { path = "../../crates/aspis-core" }
 aspis-prover = { path = "../../crates/aspis-prover", features = ["r0", "insecure-spend-fixture"] }
-aspis-r1-cost-probe = { path = "../../crates/aspis-r1-cost-probe", features = ["private-leaf-salts"] }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../../crates/aspis-r1-cost-probe", features = ["private-leaf-salts"] }
 aspis-statement = { path = "../../crates/aspis-statement", features = ["r0", "pool-v1-kernel"] }
 serde_json = "1.0.145"
 sha2 = "0.10.8"
--- a/tools/stored-carrier-kit/Cargo.lock
+++ b/tools/stored-carrier-kit/Cargo.lock
@@ -19,7 +19,7 @@
 version = "0.0.0"
 
 [[package]]
-name = "aspis-r1-cost-probe"
+name = "aspis-r1"
 version = "0.1.0"
 dependencies = [
  "aspis-core",
@@ -40,6 +40,6 @@
 name = "stored-carrier-source-cuts"
 version = "0.1.0"
 dependencies = [
- "aspis-r1-cost-probe",
+ "aspis-r1",
  "aspis-statement",
 ]
--- a/tools/stored-carrier-kit/Cargo.toml
+++ b/tools/stored-carrier-kit/Cargo.toml
@@ -4,7 +4,7 @@
 edition = "2021"
 [workspace]
 [dependencies]
-aspis-r1-cost-probe = { path = "../../crates/aspis-r1-cost-probe" }
+aspis-r1-cost-probe = { package = "aspis-r1", path = "../../crates/aspis-r1-cost-probe" }
 aspis-statement = { path = "../../crates/aspis-statement" }
 [profile.release]
 opt-level = 3

```
