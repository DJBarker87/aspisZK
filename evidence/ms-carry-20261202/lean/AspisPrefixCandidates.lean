import AspisAdaptivePublicSimulator
import ProgrammedOracleParameter

/-! Concrete finite candidates for the native call chosen by the campaign.
The default for non-reach/overrun is explicit; no validity of that default or
query cap is inferred. The native request, family member and store are exact. -/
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

structure Start (F : Type) where
  witness : ManySpend.Witness F
  publicInput : AspisRR.Public
  wallet : WalletStore

def startOfCut (family : Nat → ManySpend.Witness F) (fallback : Start F) :
    Cut AspisRR.Public (ManySpend.Witness F) Request Publication
      AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State Ctx WalletStore WalletStore → Start F
  | .finished _ => fallback
  | .selected _ r _ _ st _ _ _ _ => ⟨family r.note,r.publicInput,st⟩

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
local instance bytesDecEq : DecidableEq Bytes := Classical.decEq _
variable (RP : ProgProvider Secrets AspisRR.Public (ManySpend.Witness F) Request Publication Bytes State Ctx
    WalletStore WalletStore Seed Sample SimSample)
variable (env : Environment AspisRR.Public (ManySpend.Witness F) Publication Bytes State Ctx Seed)
variable (k : Nat) (d : Draw Secrets Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) Request Publication Bytes State Ctx) (c : Ctx)

set_option hygiene false in
local notation "p" => prefixProgram RP env k d C c

def startOfCandidate (family : Nat → ManySpend.Witness F) (fallback : Start F) : Candidate p → Start F
  | none => fallback
  | some z => startOfCut family fallback z.val.result

/-- Pure selector projection, independent of any oracle interpretation. -/
theorem candidate_factor (family : Nat → ManySpend.Witness F) (fallback : Start F)
    (idx : Candidate p) : startOfCandidate RP env k d C c family fallback idx =
      match candidateValue p idx with
      | none => fallback
      | some z => startOfCut family fallback z.result := by
  cases idx <;> rfl

/-- A request-dependent native family is selected from the complete actual cut.
There is no Fintype assumption on Witness, Request, WalletStore or Campaign. -/
theorem selected_start (family : Nat → ManySpend.Witness F) (fallback : Start F)
    (D : Finset Bytes) (outside : Bytes → State) (Q1 : Nat)
    (outsideAgree : ∀ q, q ∉ D → outside q = d.oracle q)
    (prefixBudget : readsFrom (entries ((seek RP env (fun _ => .real) k d C c
      RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty).journal)
        (fun _ => true) ≤ Q1)
    (ctx : Ctx) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign AspisRR.Public (ManySpend.Witness F) Request Publication Bytes State Ctx)
    (st ss : WalletStore) (i j o : Nat)
    (reached : ((seek RP env (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty).result = .selected ctx r deliver next st ss i j o) :
    startOfCandidate RP env k d C c family fallback
      (select p (real (prefixTree RP env D outside Q1 k d C c) (fun q => d.oracle q.val))) =
      ⟨family r.note,r.publicInput,st⟩ := by
  have core := prefix_selected_exact RP env D outside Q1 k d C c outsideAgree prefixBudget
  rw [candidate_factor,core]
  dsimp only
  rw [reached]
  rfl

variable (P : V1Close.PublicProtocol pivot F E)
    (aw : PVSim.Causal.OpeningMaterial21 → PVSim.Causal.E5 → Bool)
    (ae : PVSim.Causal.Vector5 256 → Bool)

def dataFamily (family : Nat → ManySpend.Witness F) (fallback : Start F) (idx : Candidate p) :=
  let s := startOfCandidate RP env k d C c family fallback idx
  candidateData P aw ae s.witness s.publicInput s.wallet

/-- Address coverage is a typing inclusion and introduces no candidate-count
factor in the privacy bound. The selected start equality is supplied above. -/
theorem selected_addresses (family : Nat → ManySpend.Witness F) (fallback : Start F)
    (idx : Candidate p) (r : Request) (st : WalletStore)
    (selected : startOfCandidate RP env k d C c family fallback idx = ⟨family r.note,r.publicInput,st⟩) :
    AD57 (candidateData P aw ae (family r.note) r.publicInput st).s st.nonces ⊆
      addressUnion (dataFamily RP env k d C c P aw ae family fallback) := by
  have dataEq : dataFamily RP env k d C c P aw ae family fallback idx =
      candidateData P aw ae (family r.note) r.publicInput st := by
    simp only [dataFamily,selected]
  intro q hq
  have member : q ∈ AD57 (dataFamily RP env k d C c P aw ae family fallback idx).s
      (dataFamily RP env k d C c P aw ae family fallback idx).store := by
    rw [dataEq]
    exact hq
  exact (addressIn (dataFamily RP env k d C c P aw ae family fallback) idx ⟨q,member⟩).property

end ManySpend.PrefixCandidates
end
#print axioms ManySpend.PrefixCandidates.selected_start
#print axioms ManySpend.PrefixCandidates.selected_addresses
