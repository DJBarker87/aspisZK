import AspisFirstBaseFold

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Internal loop invariant: the prefix already folded, the suffix untouched. -/
def FirstBaseFoldPrefix (orig acc : Array U64 416#usize) (t : Nat) : Prop :=
  ∀ j (hj : j < 416), acc.val[j]'(by simp; omega) =
    if j < 8*t then firstBaseFoldValue (orig.val[j]'(by simp; omega))
    else orig.val[j]'(by simp; omega)

/-- The emitted 52-step loop; no recurrence on concrete U64 values is reduced. -/
theorem first_base_fold_loop (orig acc : Array U64 416#usize) (t : Usize)
    (ht : t.val ≤ 52) (pre : FirstBaseFoldPrefix orig acc t.val) :
    ∃ out,
      aspis_r1_cost_probe.verifier.candidate.one_tx.base_fold_loop acc t = Result.ok out ∧
      ∀ j (hj : j < 416), out.val[j]'(by simp; omega) =
        firstBaseFoldValue (orig.val[j]'(by simp; omega)) := by
  generalize he : 52-t.val = n
  induction n generalizing t acc with
  | zero =>
    have et : t.val = 52 := by omega
    refine ⟨acc,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_fold_loop
      rw [loop]
      have hguard : ¬t < 52#usize := by change ¬t.val < 52; omega
      simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_fold_loop.body,
        hguard,ite_false,bind_ok]
    · intro j hj
      simpa only [FirstBaseFoldPrefix,et,show j < 8*52 by omega,ite_true] using pre j hj
  | succ n ih =>
    have hlt : t.val < 52 := by omega
    obtain ⟨next,en,hstep,changes⟩ := first_base_fold_step acc t hlt
    have pre1 : FirstBaseFoldPrefix orig (firstBaseFoldBlock acc t) next.val := by
      intro j hj
      rw [changes j hj]
      by_cases hr : 8*t.val ≤ j ∧ j < 8*t.val+8
      · rw [if_pos hr,pre j hj,if_neg (by omega)]
        rw [if_pos (by omega)]
      · rw [if_neg hr,pre j hj]
        by_cases hb : j < 8*t.val
        · rw [if_pos hb,if_pos (by omega)]
        · rw [if_neg hb,if_neg (by omega)]
    obtain ⟨out,hloop,hout⟩ := ih (firstBaseFoldBlock acc t) next (by omega) pre1 (by omega)
    refine ⟨out,?_,hout⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_fold_loop at hloop ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using hloop

/-- Complete actual periodic fold: all 416 entries, all u64 inputs, bounded
and residue preserving. The constructor discharges the empty-prefix invariant. -/
theorem first_base_fold_refines (acc : Array U64 416#usize) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_fold acc = Result.ok out ∧
      ∀ j (hj : j < 416),
        (out.val[j]'(by simp; omega)).val = mersenneFold (acc.val[j]'(by simp; omega)).val ∧
        (out.val[j]'(by simp; omega)).val ≤ 10737418238 ∧
        ((out.val[j]'(by simp; omega)).val : M31Exact) =
          ((acc.val[j]'(by simp; omega)).val : M31Exact) := by
  obtain ⟨out,ho,he⟩ := first_base_fold_loop acc acc 0#usize (by decide) (by
    intro j hj
    simp only [UScalar.ofNatCore_val_eq,Nat.mul_zero,Nat.not_lt_zero,ite_false])
  refine ⟨out,ho,?_⟩
  intro j hj
  rw [he j hj]
  exact first_base_fold_value _

#print axioms first_base_fold_loop
#print axioms first_base_fold_refines
end AspisRefine
