"""Read the 64 decic coefficients from the last folding frame."""
from hashlib import sha256
from struct import iter_unpack
from recording import emit, prior


def source():
    proof = (prior.parent / "b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin").read_bytes()
    assert sha256(proof).hexdigest() == 'ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f'
    def q(a):
        assert max(a) < 2**31 - 1
        return "Array.make 5#usize ["+",".join(f"{i}#u32" for i in a)+"]"
    words = ["⟨"+q(a[:5])+","+q(a[5:])+"⟩" for a in iter_unpack("<10I",proof[10392:12952])]
    return """import Replay8

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO.Exchange V2.Prover8.Witness
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 aspis_core.field.decic
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def coefficients : List Decic := [
  """ + ",\n  ".join(words) + """]

theorem length64 : coefficients.length = 64 := rfl

def fm (j : Fin 64) := coefficients[j.val]'(by rw [length64]; exact j.isLt)

theorem canonical (j : Fin 64) : CanonG (fm j) := by
  have h : ∀ i : Fin 64, CanonG (fm i) := by
    unfold CanonG CanonF CanonM31
    decide +kernel
  exact h j

theorem frame : (coefficients.map decicBytes).flatten = foldsPart4 := by decide +kernel

private theorem extract (cs : List Decic) (j : ℕ) (hj : j < cs.length) :
    ((cs.map decicBytes).flatten.drop (40 * j)).take 40 = decicBytes cs[j] := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp only [List.map_cons,List.flatten_cons,Nat.mul_zero,List.drop_zero]
              rw [List.take_append_of_le_length (decicBytes_len _).ge,
                  List.take_of_length_le (decicBytes_len _).le]; rfl
    | succ j =>
      rw [List.map_cons,List.flatten_cons,Nat.mul_succ,Nat.add_comm,
          ← List.drop_drop, show List.drop 40 (decicBytes x ++ (xs.map decicBytes).flatten) =
            (xs.map decicBytes).flatten from by rw [← decicBytes_len x,List.drop_left],
          ih _ (by simpa using hj)]
      rfl

theorem last_frame : (body.drop 10392).take 2560 = foldsPart4 := by
  let pre := startBytes ++ sumcheck ++ foldsPart0 ++ foldsPart1 ++ foldsPart2 ++ foldsPart3
  have lp : pre.length = 10392 := by
    simp only [pre,List.length_append,startBytes_len,sumcheck_len,foldsPart0_len,
      foldsPart1_len,foldsPart2_len,foldsPart3_len]
  have eq : body = pre ++ foldsPart4 ++ (opens ++ area0 ++ area1 ++ area2) := by
    simp only [body,pre,folds,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  rw [eq,List.append_assoc,← lp,List.drop_left,List.take_append_of_le_length foldsPart4_len.ge,
      List.take_of_length_le foldsPart4_len.le]

theorem final_bytes {r : ReplayIn} (pre : bytes r.buf.val = body) (j : Fin 64) :
    bytes ((((alloc.vec.Vec.deref r.buf).val.drop 10392).take 2560).drop (40*j.val) |>.take 40) =
      decicBytes (fm j) := by
  rw [vec_deref_val_w]
  simp only [V2.ProverRefine2.bytes,List.map_take,List.map_drop]
  rw [← V2.ProverRefine2.bytes,pre,last_frame,← frame]
  exact extract coefficients j.val (by rw [length64]; exact j.isLt)

#print axioms canonical
#print axioms final_bytes
end
end V2.Prover9
"""


if __name__ == "__main__":
    emit([("Final9",source())])
