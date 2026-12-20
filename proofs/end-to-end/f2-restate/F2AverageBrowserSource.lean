import F2AverageBrowserBind

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std
open IdealKeyRecovery ExtractorCost F2CountExt
open F2WitnessIdeal (run_bind qs_bind)
open R0P (poseidonPermutation)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] R0P.poseidonPermutation

open F2Fac (wordsOf)
open Checked (Job)
attribute [local irreducible] R0P.ownerKey R0P.nullifierHash R0P.noteCommitment wordsOf cm request

theorem request_fields (y : Choice) (b : Template) (k : Key) (q : Source.Request)
    (h : request y b k = some q) :
    (Checked.fields q).change = cm y.change ∧
    (Checked.fields q).recipient = y.recipient.map cm ∧ matchesInput k y.input q := by
  unfold request at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals
    rename_i _ _ _ _ hr
    cases Option.some.inj h
    rw [hr]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem source (y : Choice) (b : Template) (j : Job) (h : assemble y b = some j) :
    j.change = opening y.change ∧ j.recipient = y.recipient.map (fun r => (opening r,b.pk)) ∧
    (Checked.fields j.q.request).change = cm y.change ∧
    (Checked.fields j.q.request).recipient = y.recipient.map cm ∧
    j.q.snapshot = b.q.snapshot ∧ j.q.mode = .bind ∧
    ∃ k, y.input.key = some k ∧ R0P.ownerKey k = y.input.owner ∧ matchesInput k y.input j.q.request := by
  obtain ⟨k,hk,hr⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hr
  split at hr
  · rename_i ho
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨hc,hr,hi⟩ := request_fields _ _ _ _ hq
    exact ⟨rfl,rfl,hc,hr,rfl,rfl,k,hk,ho,hi⟩
  · contradiction

#print axioms request_fields
#print axioms source
end AspisE2E.F2Average.Browser
