import RplB2cTargets

noncomputable section
open Classical
namespace ManySpend.Rpl.B2c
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


theorem attemptDraw_positions (v : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id k seed = .inr (some (pub,replay))) (t : Fin 3) :
    positions pub t = queryPositions (decodePublic40 (publicTCReader seed.tc)).queries t := by
  unfold attemptDraw at h
  obtain ⟨_, fields, he⟩ := SimFresh.render_published _ _ _ _ _ _ _ (pub,replay) h
  have hp := congrArg Prod.fst he
  dsimp only at hp
  rw [hp]
  exact pub_positions g (canonicalRep22 base words tower) ext _ _ _ t

theorem callDraw_selected_attempt (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j,pub,replay))) :
    attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id j.val (tape j) = .inr (some (pub,replay)) := by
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
        exact hstep

/-- These lists use only the sampled tapes, before an anchor or oracle is supplied. -/
def fixedTreeTargets
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (t : Fin 3) : List State :=
  allTreeTargets
    (fun i => (decodePublic40 (publicTCReader (tape i).tc)).queries)
    (fun i => finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape i).tc)).queries) (tape i).tr) t

def fixedCallTargets
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) : List State :=
  (List.finRange 3).flatMap (fixedTreeTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape)

theorem fixedTreeTargets_length
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (t : Fin 3) :
    (fixedTreeTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape t).length = 3168 :=
  allTreeTargets_length _ _ t

theorem fixedCallTargets_length
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape).length = 9504 := by
  rw [fixedCallTargets, flatMap_length_const _ _ 3168 (fun t _ =>
    fixedTreeTargets_length pivot g base words layout tower ext terminal queryPoint foldPoint tape t)]
  simp only [List.length_finRange]

theorem callDraw_provider_frontier (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j,pub,replay)))
    (K : Bytes → State) (t : Fin 3) :
    let before := finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr
    let after := (execute K (treeTasks pub) before).1
    AspisRR.BlitzB2cW3.ProviderFrontier (subtree after pub t 0) (subtree after pub t 1)
      (fixedTreeTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape t) := by
  dsimp only
  have hs := callDraw_shape pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h
  have hp := attemptDraw_positions pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig j.val (tape j) pub replay
    (callDraw_selected_attempt pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape j pub replay h) t
  have nonempty : positions pub t ≠ [] := by
    intro eq
    have hl := congrArg List.length eq
    simp only [positions, List.length_map, List.length_nil, hs.1] at hl
    omega
  have bound : ∀ u k, k ∈ positions pub u → k < 2^treeHeightX := by
    intro u k hk
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    exact hs.2 q hq u
  intro d hd
  have hf := provider_frontier K _ pub t nonempty bound d hd
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_finRange j,?_⟩
  simpa only [initialTargets, hp, attemptTargets] using hf

end Simulator
end ManySpend.Rpl.B2c
end
#print axioms ManySpend.Rpl.B2c.attemptDraw_positions
#print axioms ManySpend.Rpl.B2c.callDraw_selected_attempt
#print axioms ManySpend.Rpl.B2c.fixedTreeTargets_length
#print axioms ManySpend.Rpl.B2c.fixedCallTargets_length
#print axioms ManySpend.Rpl.B2c.callDraw_provider_frontier
