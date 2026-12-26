"""Emit the public statement and recovered logical rows for the linked withdrawal."""
from pathlib import Path
import argparse
from withdrawal import load, free


def arr(values, kind="u32"):
    return f"Array.make {len(values)}#usize [" + ", ".join(f"{v}#{kind}" for v in values) + "]"


def frontier(rows):
    return "Array.make 20#usize [\n    " + ",\n    ".join(map(arr, rows)) + "]"


def source():
    _, fixture, _, cols, _ = load()
    p = fixture["pub"]
    assert not p["transfer"] and p["fee"] > 0
    parts = ["""import Noise7
import CommitC1C2Refine

namespace V2.Prover7.Withdrawal
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def master : Block := Array.repeat 32#usize 1#u8
"""]
    for name in ["pool", "domain", "destination", "payout", "delivery"]:
        parts.append(f"def {name} := {arr(p[name], 'u8')}")
    for name in ["anchor", "nullifier", "change", "current", "next_root"]:
        parts.append(f"def {name} := {arr(p[name])}")
    parts.extend([f"def before := {frontier(p['frontier'])}", f"def after := {frontier(p['after'])}"])
    parts.append(f"""
def payment : WithdrawalPublic24 :=
  ⟨pool, domain, {p['anchor_seq']}#u64, anchor, nullifier, {p['asset']}#u32, {p['amount']}#u32,
   destination, change, {p['fee']}#u32, payout, delivery, 0#u32⟩

def stmt : PairForestTerminalStatement24 :=
  ⟨.Withdrawal payment,
   ⟨⟨pool, domain, {p['seq_num']}#u64, {p['append_idx']}#u64, current, before⟩,
    ⟨{p['next']}#u64, next_root, after⟩, {p['nullifier'][0] & 7}#u8, {p['anchor_seq']}#u64⟩⟩
""")
    parts.append("""def digestM (a : Array U32 10#usize) : Payment.Digest :=
  fun i => absM31 (a.val[i.val]'(by rw [a.property]; exact i.isLt))

def roots (a : Array (Array U32 10#usize) 20#usize) (j : ℕ) : Payment.Digest :=
  if h : j < 20 then digestM (a.val[j]'(by rw [a.property]; exact h)) else 0

def statement : Payment.Statement :=
  ⟨false, absM31 payment.asset_id, absM31 payment.fee_amount, absM31 payment.amount,
   digestM anchor, digestM nullifier, 0, digestM change, digestM next_root,
   stmt.transition.live_snapshot.next_pair_index.val, roots before, roots after⟩

theorem valid : PaymentPublic24Valid stmt.payment := by
  unfold PaymentPublic24Valid stmt payment aspis_core.field.P
  decide +kernel

theorem encoded : ∃ out : alloc.vec.Vec U8,
    stmt.encode_public_bytes = Result.ok (core.result.Result.Ok out) ∧ out.val.length = 2037 :=
  encode_public_bytes_ok stmt valid

theorem variant :
    rustVariantOf statement = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal ∧
    statement.appendIndex = stmt.transition.live_snapshot.next_pair_index.val := by
  constructor <;> rfl

theorem tables (rev : U32ReverseBitsExactSpec) :
    ∃ a b, f5w24_prover.SharedLoPoints.new 1024#usize = Result.ok (core.result.Result.Ok a) ∧
      f5w24_prover.SharedLoPoints.new 256#usize = Result.ok (core.result.Result.Ok b) ∧
      SharedLoPointsInv 1024 a ∧ SharedLoPointsInv 256 b := by
  obtain ⟨a,ha,ia⟩ := shared_lo_points_new_refines rev 1024#usize (.inr rfl)
  obtain ⟨b,hb,ib⟩ := shared_lo_points_new_refines rev 256#usize (.inl rfl)
  exact ⟨a,b,ha,hb,ia,ib⟩

#print axioms valid
#print axioms encoded
#print axioms variant
#print axioms tables
""")
    # Split data declarations so the kernel never needs a long chain of list projections.
    names = []
    for c, col in enumerate(cols):
        name = f"col{c}"
        names.append(name)
        values = [0 if free(r, c) else v for r, v in enumerate(col)]
        chunks = [str(values[r:r+32]) for r in range(0, 1024, 32)]
        parts.append(f"def {name} : List (List ℕ) := [\n  " + ",\n  ".join(chunks) + "]")
    parts.append("def data := [" + ", ".join(names) + "]")
    parts.append("""
def recovered : Rows := fun c r =>
  (((data[c.val]?.getD [])[r.val / 32]?.getD [])[r.val % 32]?.getD 0 : ℕ)

theorem input_wf : Trace24WF (trace recovered) := traceWF _
theorem balanced_wf : Trace24WF (trace (clean recovered)) := traceWF _

theorem pair_input :
    recovered 0 1017 = 1 ∧ recovered 1 1017 = 1 ∧
    recovered 22 64 = 1 ∧ recovered 22 528 = 0 ∧
    recovered 23 64 = 0x41531006 ∧ recovered 23 528 = 0x41531006 := by
  decide +kernel

#print axioms input_wf
#print axioms balanced_wf
#print axioms pair_input
end
end V2.Prover7.Withdrawal
""")
    return "\n".join(parts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = source()
    if args.check:
        assert args.output.read_text() == data
    else:
        args.output.write_text(data)
