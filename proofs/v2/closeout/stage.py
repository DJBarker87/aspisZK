"""Stage individual PIN-6/R13 Lean sources without changing the historical packages."""
from pathlib import Path
import hashlib
import sys

here = Path(__file__).resolve().parent
base = here.parent
src = Path("src")
raw = Path(sys.argv[1])
for line in (here / "raw.sha256").read_text().splitlines():
    digest, name = line.split()
    if hashlib.sha256((raw / name).read_bytes()).hexdigest() != digest:
        raise ValueError(name)
(src / "AspisV2Wrap4").mkdir(parents=True, exist_ok=True)
for name in ("Types", "Funs"):
    rel = Path("AspisV2Wrap4") / (name + ".lean")
    (src / rel).write_bytes((raw / "raw" / rel).read_bytes())


def replace(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(old)
    return text.replace(old, new)


bounds = (base / "retry5/Bounds.lean").read_text()
(src / "Bounds.lean").write_text(replace(bounds, "import Priv3.Priv.P13.Publication",
                                         "import B12P13Publication"))

for path in (base / "wrap4").glob("**/*.lean"):
    rel = path.relative_to(base / "wrap4")
    if rel.parts[0] == "raw":
        continue
    text = path.read_text()
    if path.stem in ("FunsExternal", "Rel2RelBrowserV4", "Wrap4Witness"):
        for variant in ("t", "w"):
            text = replace(text, f"delivery_digest := {variant}.delivery_digest }}",
                           f"delivery_digest := {variant}.delivery_digest\n"
                           f"        expiry_slot := {variant}.expiry_slot }}")
    if path.stem == "Wrap4Witness":
        # Preserve the symbolic calculation for the last write. Only the fixture has expiry zero.
        text = replace(text, "w.delivery_digest.val ++\n        [0#u8, 0#u8, 0#u8, 0#u8]",
                       "w.delivery_digest.val ++\n        (core.num.U32.to_le_bytes w.expiry_slot).val")
        text = replace(text, "  refine ⟨o13, ?_, ?_⟩", """  obtain ⟨s13, b13, hs13, hc13, hv13⟩ := index_mut_copy_val o13 312#usize 316#usize
    (core.num.U32.to_le_bytes w.expiry_slot) (by decide) (by decide) (by decide)
  let o14 := b13 (Array.to_slice (core.num.U32.to_le_bytes w.expiry_slot))
  refine ⟨o14, ?_, ?_⟩""")
        text = replace(text, ", hc11, hs12, hc12,", ", hc11, hs12, hc12, hs13, hc13,")
        text = replace(text, "o11, o12, o13]", "o11, o12, o13, o14]")
        text = replace(text, "dsimp only [o13,", "dsimp only [o14, o13,")
        text = replace(text, "rw [hv12,", "rw [hv13, hv12,")
        last = "rw [hstep _ _ 280 32 (by simp) (by simp) (by decide)]"
        text = replace(text, last, last + "\n    rw [hstep _ _ 312 4 (by simp) (by simp) (by decide)]")
        text = replace(text, "List.append_assoc, ha2v, ha3v, ha5v]",
                       "List.append_assoc, ha2v, ha3v, ha5v, List.replicate_zero, List.append_nil]")
        text = replace(text, "V2.Refine.bytes [0#u8, 0#u8, 0#u8, 0#u8] = Run.payment",
                       "le32 (0#u32).val = Run.payment")
    if path.stem == "Wrap4Step4":
        text = replace(text, "(fee_payout delivery : Array Std.U8 32#usize) :",
                       "(fee_payout delivery : Array Std.U8 32#usize) (expiry : Std.U32) :", 2)
        text = replace(text, "fee fee_payout delivery =", "fee fee_payout delivery expiry =", 2)
        text = replace(text, "delivery_digest := delivery }",
                       "delivery_digest := delivery, expiry_slot := expiry }", 2)
        for values in ("in_val amount fee", "in_val fee"):
            text = replace(text, f"({values} : Std.U32) (fee_payout",
                           f"({values} expiry : Std.U32) (fee_payout")
            text = replace(text, f"output_lane {values} fee_payout ",
                           f"output_lane {values} fee_payout expiry ", 3)
    (src / rel).write_text(text)
for path in here.glob("*.lean"):
    (src / path.name).write_bytes(path.read_bytes())
