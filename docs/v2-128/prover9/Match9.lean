import Validate9
import Selectors9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal V2.Prover8.Term
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem digest (d : Array U32 10#usize)
    (h : ∀ i : Fin 10, (d.val[i.val]'(by rw [d.property]; exact i.isLt)).val < 2147483647) :
    DigestM31Match d (digestM d) := by
  intro i
  exact ⟨_,List.getElem?_eq_getElem (by rw [d.property]; exact i.isLt),h i,rfl⟩

private theorem frontier (f : Array (Array U32 10#usize) 20#usize)
    (h : ∀ j : Fin 20, ∀ i : Fin 10,
      ((f.val[j.val]'(by rw [f.property]; exact j.isLt)).val[i.val]'(by
        rw [Aeneas.Std.Array.property]; exact i.isLt)).val < 2147483647) :
    ∀ j : Fin 20, ∃ a, f.val[j.val]? = some a ∧ DigestM31Match a (roots f j.val) := by
  intro j
  unfold roots
  rw [dite_eq_left j.isLt]
  exact ⟨_,List.getElem?_eq_getElem (by rw [f.property]; exact j.isLt),digest _ (h j)⟩

theorem matched : StatementMatch stmt statement := by
  constructor
  · exact ⟨rfl,by unfold CanonM31; decide,rfl,by unfold CanonM31; decide,rfl,by unfold CanonM31; decide,rfl,
      digest anchor (by decide +kernel),digest nullifier (by decide +kernel),
      digest change (by decide +kernel)⟩
  · rfl
  · exact digest next_root (by decide +kernel)
  · exact frontier before (by decide +kernel)
  · exact frontier after (by decide +kernel)

#print axioms matched
end
end V2.Prover9
