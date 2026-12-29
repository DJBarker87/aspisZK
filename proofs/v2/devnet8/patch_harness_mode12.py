#!/usr/bin/env python3
"""Add host-only mode 12 (viewing_key_only_wrong_sk) to the PIN-8 harness copy.

Never touches any SBF or Charon/Aeneas tree. Uses core::sync::atomic::AtomicU32
(compatible with #![no_std] in aspis-statement).
"""
from pathlib import Path
import sys

root = Path(sys.argv[1])
pool = root / "crates/aspis-statement/src/pool_v1"

trace = pool / "f5w24_trace.rs"
s = trace.read_text()
assert "pub static TEST:" in s, "harness_pin8 must be applied first"
if "pub static FVK_REAL_AK:" not in s:
    s = s.replace(
        "pub static TEST: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);",
        "pub static TEST: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);\n"
        "pub static FVK_REAL_AK: [core::sync::atomic::AtomicU32; 10] = [\n"
        "    core::sync::atomic::AtomicU32::new(0), core::sync::atomic::AtomicU32::new(0),\n"
        "    core::sync::atomic::AtomicU32::new(0), core::sync::atomic::AtomicU32::new(0),\n"
        "    core::sync::atomic::AtomicU32::new(0), core::sync::atomic::AtomicU32::new(0),\n"
        "    core::sync::atomic::AtomicU32::new(0), core::sync::atomic::AtomicU32::new(0),\n"
        "    core::sync::atomic::AtomicU32::new(0), core::sync::atomic::AtomicU32::new(0),\n"
        "];\n"
        "pub fn set_fvk_real_ak(ak: &Digest24) {\n"
        "    for i in 0..10 { FVK_REAL_AK[i].store(ak[i].0, core::sync::atomic::Ordering::SeqCst); }\n"
        "}",
        1,
    )
    old_ak = "    if mode() == 1 { ak[0] = ak[0].add(M31::ONE); }"
    new_ak = (
        "    if mode() == 1 { ak[0] = ak[0].add(M31::ONE); }\n"
        "    if mode() == 12 {\n"
        "        for i in 0..10 { ak[i] = M31(FVK_REAL_AK[i].load(core::sync::atomic::Ordering::SeqCst)); }\n"
        "    }"
    )
    assert old_ak in s, "missing mode 1 hook in f5w24_trace.rs"
    s = s.replace(old_ak, new_ak, 1)
    trace.write_text(s)

copy = pool / "f5w24_copy.rs"
cs = copy.read_text()
old_link = "1 => link.tag != 0x4400008a,"
new_link = "1 | 12 => link.tag != 0x4400008a,"
if new_link not in cs:
    assert old_link in cs, "missing mode 1 link hook in f5w24_copy.rs"
    cs = cs.replace(old_link, new_link)
    copy.write_text(cs)

print("patch_harness_mode12: applied no_std FVK_REAL_AK + mode 12")
