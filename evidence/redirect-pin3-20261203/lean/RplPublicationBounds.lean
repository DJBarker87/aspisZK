import RplTreeOrder
import RplCanonicalBinding
import V1DecodedQueryBounds

noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.PublicProvider.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


theorem pubOf_positions_bounded (qs : List Nat) (tr : TreeReader)
    (D : Full F E 10 64 22) (bounded : ∀ i : Fin 22, qs.getD i.val 0 < 2^treeHeightX) :
    OpeningPositionsBounded (pubOf50 g (canonicalRep22 base words tower) ext qs tr D) := by
  intro q hq t
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  have hi := bounded i
  fin_cases t
  · exact hi
  · exact hi
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) hi

theorem attemptDraw_positions_bounded (v : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id k seed = .inr (some (pub,replay))) :
    OpeningPositionsBounded pub := by
  unfold attemptDraw at h
  obtain ⟨_, fields, he⟩ := SimFresh.render_published _ _ _ _ _ _ _ (pub,replay) h
  have hp := congrArg Prod.fst he
  dsimp only at hp
  rw [hp]
  apply pubOf_positions_bounded g base words tower ext
  intro i
  exact decoded_query_bounds _ i.val

theorem callDraw_positions_bounded (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j,pub,replay))) :
    OpeningPositionsBounded pub := by
  unfold callDraw callOutcome at h
  cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some r =>
    obtain ⟨i,out⟩ := r
    rw [ho] at h
    have hstep := SimFresh.runRetry_at _ _ _ _ _ i out ho
    rw [Nat.zero_add] at hstep
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr op =>
      cases op with
      | none => simp [modelOutput31] at h
      | some o =>
        obtain ⟨p,log⟩ := o
        simp only [modelOutput31, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hij,hpub,hlog⟩ := h
        subst j pub replay
        exact attemptDraw_positions_bounded pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig i.val (tape i) p log hstep

end Simulator
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.pubOf_positions_bounded
#print axioms ManySpend.Rpl.attemptDraw_positions_bounded
#print axioms ManySpend.Rpl.callDraw_positions_bounded
