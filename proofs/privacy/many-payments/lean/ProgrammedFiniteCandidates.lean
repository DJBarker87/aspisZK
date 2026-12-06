import ProgramFiniteSelection
import ProgramFiniteCampaign

/-! The candidate family is built from the actual all-real seek fold, before
choosing an oracle table or finite carrier. It retains the complete receipt.
Finiteness is a typing fact and is not used as a union bound. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.FiniteTree
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.CampaignSplice
open PTOP.PrivacyGame.Chain
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [Fintype A]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

def prefixProgram (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :=
  fold (seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty

abbrev PrefixCandidate (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :=
  Candidate (prefixProgram RP E k d C c)

/-- The finite selected receipt recovers the exact all-real cut. This includes
finished, disallowed and withheld-call paths; no reach conditioning is used. -/
theorem prefix_selected_exact (D : Finset Q) (outside : Q → A) (Q1 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (outsideAgree : ∀ q, q ∉ D → outside q = d.oracle q)
    (prefixBudget : readsFrom (entries ((seek RP E (fun _ => .real) k d C c
      RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty).journal)
        (fun _ => true) ≤ Q1) :
    candidateValue (prefixProgram RP E k d C c)
      (select (prefixProgram RP E k d C c) (real (prefixTree RP E D outside Q1 k d C c)
        (fun q => d.oracle q.val))) =
      some ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
        d.oracle OracleState.empty) := by
  rw [prefixTree_exact RP E D outside Q1 k d C c outsideAgree prefixBudget]
  have h := select_eval (prefixProgram RP E k d C c) d.oracle
  simpa only [prefixProgram,fold_run] using h

/-- For any finite family attached to a full prefix receipt, the actual
selected family is included in a finite union chosen before the table. -/
theorem prefix_family_subset (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (family : PRun Public Request Publication Q A Ctx
      (Cut Public Witness Request Publication Q A Ctx Store SimStore) → Finset Q)
    (H : Q → A) :
    family ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
        H OracleState.empty) ⊆ outputUnion (prefixProgram RP E k d C c) family := by
  have h := selected_subset H (prefixProgram RP E k d C c) family
  simpa only [prefixProgram,fold_run] using h

end ManySpend.FiniteTree
end
#print axioms ManySpend.FiniteTree.prefix_selected_exact
#print axioms ManySpend.FiniteTree.prefix_family_subset
