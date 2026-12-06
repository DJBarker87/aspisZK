import ProgramFoldBudget
import ProgrammedPrefixJoint

/-! Fixed finite-carrier encodings of the actual seek/resume folds.
Budget overrun is explicit; the whole receipt is exact within the named cap. -/
set_option autoImplicit false
namespace ManySpend.FiniteTree
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.CampaignSplice
open PTOP.PrivacyGame.Chain
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

def prefixTree (D : Finset Q) (outside : Q → A) (Q1 k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :=
  cappedTree D outside Q1 (fold (seek RP E (fun _ => .real) k d C c
    RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty)

theorem prefixTree_exact (D : Finset Q) (outside : Q → A) (Q1 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (outsideAgree : ∀ q, q ∉ D → outside q = d.oracle q)
    (prefixBudget : readsFrom (entries ((seek RP E (fun _ => .real) k d C c
      RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty).journal)
        (fun _ => true) ≤ Q1) :
    real (prefixTree RP E D outside Q1 k d C c) (fun q => d.oracle q.val) =
      some ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
        d.oracle OracleState.empty) :=
  capped_fold_exact D outside d.oracle outsideAgree Q1 _ _ prefixBudget

def resumeTree (D : Finset Q) (outside : Q → A) (Q2 : Nat) (mode : Nat → World)
    (d : Draw Secrets Q A Seed)
    (cut : Cut Public Witness Request Publication Q A Ctx Store SimStore) (s : OracleState Q A) :=
  cappedTree D outside Q2 (fold (resume RP E mode d cut) s)

theorem resumeTree_exact (D : Finset Q) (outside : Q → A) (Q2 : Nat) (mode : Nat → World)
    (d : Draw Secrets Q A Seed) (cut : Cut Public Witness Request Publication Q A Ctx Store SimStore)
    (s : OracleState Q A) (outsideAgree : ∀ q, q ∉ D → outside q = d.oracle q)
    (resumeBudget : readsFrom (entries ((resume RP E mode d cut).runFrom d.oracle s).journal)
      (fun _ => true) ≤ Q2) :
    real (resumeTree RP E D outside Q2 mode d cut s) (fun q => d.oracle q.val) =
      some ((resume RP E mode d cut).runFrom d.oracle s) :=
  capped_fold_exact D outside d.oracle outsideAgree Q2 _ _ resumeBudget

end ManySpend.FiniteTree
#print axioms ManySpend.FiniteTree.prefixTree_exact
#print axioms ManySpend.FiniteTree.resumeTree_exact
