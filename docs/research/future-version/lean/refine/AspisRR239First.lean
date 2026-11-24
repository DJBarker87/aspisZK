import AspisRR236Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round239
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.Operational AspisRR.VisitTrace AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- Extract the least read index and its aligned origin from a finite log. -/
theorem first_read_with_origin {A S O : Type} (log : List (A × S)) (orig : List O)
    (hlen : log.length = orig.length) (a : A) (hmem : a ∈ log.map Prod.fst) :
    ∃ (i : Nat) (u : S) (o : O),
      log[i]? = some (a, u) ∧ orig[i]? = some o ∧
      ∀ j, j < i → ∀ v, log[j]? ≠ some (a, v) := by
  have hex : ∃ (i : Nat), ∃ (u : S), log[i]? = some (a, u) := by
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    cases p with
    | mk b u =>
      simp only at heq
      subst b
      exact ⟨i, u, hi⟩
  let i := Nat.find hex
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hi : i < log.length := (List.getElem?_eq_some_iff.mp hu).1
  have ho : i < orig.length := by omega
  refine ⟨i, u, orig[i], hu, by simp, ?_⟩
  intro j hj v hv
  exact (Nat.find_min hex hj) ⟨v, hv⟩

#print axioms first_read_with_origin
end AspisRR.Round239
end
