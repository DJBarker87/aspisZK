import AspisPrefixCandidates

/-! Candidate starts for item 5. A candidate whose cut is finished, or whose
selected request is publicly DENIED, maps to the fixed fallback. Hence the
one-payment statement hypotheses are needed only at allowed reached starts
and at the fallback, never at a denied (possibly malformed) request. -/
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
namespace ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.FiniteTree ManySpend.CampaignSplice
open PTOP.PrivacyGame.Chain PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate57cP
open ManySpend.AdaptivePublic
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable {Secrets Publication Ctx Seed Sample SimSample : Type}
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable (RP : ProgProvider Secrets AspisRR.Public (ManySpend.Witness F) Request Publication Bytes State Ctx
    WalletStore WalletStore Seed Sample SimSample)
variable (env : Environment AspisRR.Public (ManySpend.Witness F) Publication Bytes State Ctx Seed)
variable (k : Nat) (d : Draw Secrets Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) Request Publication Bytes State Ctx) (c : Ctx)

set_option hygiene false in
local notation "p" => prefixProgram RP env k d C c

def startOfCutRA (family : Nat → ManySpend.Witness F) (fallback : Start F) :
    Cut AspisRR.Public (ManySpend.Witness F) Request Publication Bytes State Ctx WalletStore WalletStore → Start F
  | .finished _ => fallback
  | .selected c r _ _ st _ _ _ _ => if RP.base.allowed c r then ⟨family r.note,r.publicInput,st⟩ else fallback

def startRA (family : Nat → ManySpend.Witness F) (fallback : Start F) : Candidate p → Start F
  | none => fallback
  | some z => startOfCutRA RP family fallback z.val.result

/-- Every candidate start is either the fallback or an ALLOWED request's family
start; this is all the statement hypotheses will ever be asked at. -/
theorem startRA_cases (family : Nat → ManySpend.Witness F) (fallback : Start F) (idx : Candidate p) :
    startRA RP env k d C c family fallback idx = fallback ∨
      ∃ (ctx : Ctx) (r : Request) (st : WalletStore), RP.base.allowed ctx r ∧
        startRA RP env k d C c family fallback idx = ⟨family r.note,r.publicInput,st⟩ := by
  cases idx with
  | none => exact Or.inl rfl
  | some z =>
    show startOfCutRA RP family fallback z.val.result = fallback ∨ _
    cases hz : z.val.result with
    | finished b => exact Or.inl rfl
    | selected ctx r deliver next st ss i j o =>
      by_cases ha : RP.base.allowed ctx r
      · refine Or.inr ⟨ctx,r,st,ha,?_⟩
        show startOfCutRA RP family fallback z.val.result = _
        rw [hz]
        simp only [startOfCutRA,if_pos ha]
      · left
        simp only [startOfCutRA,if_neg ha]

/-- The selected candidate on an arbitrary complete oracle H within capacity. -/
theorem selected_startRA (family : Nat → ManySpend.Witness F) (fallback : Start F)
    (D : Finset Bytes) (outside : Bytes → State) (Q1 : Nat) (H : Bytes → State)
    (outsideAgree : ∀ q, q ∉ D → outside q = H q)
    (prefixBudget : readsFrom (entries ((seek RP env (fun _ => .real) k d C c
      RP.base.initial RP.base.simInitial 0 0 0).runFrom H OracleState.empty).journal)
        (fun _ => true) ≤ Q1)
    (ctx : Ctx) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign AspisRR.Public (ManySpend.Witness F) Request Publication Bytes State Ctx)
    (st ss : WalletStore) (i j o : Nat)
    (reached : ((seek RP env (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      H OracleState.empty).result = .selected ctx r deliver next st ss i j o)
    (allowed : RP.base.allowed ctx r) :
    startRA RP env k d C c family fallback
      (select p (real (prefixTree RP env D outside Q1 k d C c) (fun q => H q.val))) =
      ⟨family r.note,r.publicInput,st⟩ := by
  have exact := capped_fold_exact D outside H outsideAgree Q1
    (seek RP env (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty prefixBudget
  have hev : evalProgram H p = (seek RP env (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom H OracleState.empty := by
    unfold prefixProgram
    convert fold_run H (seek RP env (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
      0 0 0) OracleState.empty using 4 <;> first | rfl | exact Subsingleton.elim _ _
  have sel := select_eval p H
  have tree : real (prefixTree RP env D outside Q1 k d C c) (fun q => H q.val) = some (evalProgram H p) := by
    rw [hev]
    unfold prefixTree
    convert exact using 3 <;> first | rfl | exact Subsingleton.elim _ _
  rw [tree]
  cases hs : select p (some (evalProgram H p)) with
  | none =>
    rw [hs] at sel; simp [candidateValue] at sel
  | some z =>
    rw [hs] at sel
    simp only [candidateValue, Option.some.injEq] at sel
    show startOfCutRA RP family fallback z.val.result = _
    rw [sel, hev, reached]
    simp only [startOfCutRA, if_pos allowed]

end ManySpend.PrefixCandidates
end
#print axioms ManySpend.PrefixCandidates.startRA_cases
#print axioms ManySpend.PrefixCandidates.selected_startRA
