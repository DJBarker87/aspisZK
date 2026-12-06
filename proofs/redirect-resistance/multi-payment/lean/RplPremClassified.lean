import RplPremStructural
import AspisRR121SaltLawDiagnostic

/-! The following definition texts are copied identically from soundness
2d69ef36574: RealReuse, RealReuseKS, BlitzB2dShapes and BlitzB2dGlue.
Only the containing namespace changes; no byte shape is broadened. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR AspisR1
namespace ManySpend.RplPrem
inductive PatchKind where
  | transcript
  | head
  | root
  deriving DecidableEq
abbrev Classification (Q : Type) := PatchKind → Q → Prop
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
def Classified (cls : Classification Q) (q : Q) : Prop := ∃ κ, cls κ q
def AllOut {O : Type} (φ : O → Prop) : Program Q A O → Prop
  | .done o => φ o
  | .ask _ next => ∀ a, AllOut φ (next a)
def ProviderClassified (cls : Classification Q)
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample) :
    Prop :=
  ∀ (i : Nat) (c : Ctx) (r : Request) (x : Public) (m : SimSample) (ss : SimStore) (cc : Seed),
    AllOut (fun w : (Reply Publication × Patch Q A) × SimStore => ∀ qa ∈ w.1.2, Classified cls qa.1)
      (RP.simulateP.code i c r x m ss cc)
def BindingShape (q : Bytes) : Prop := ∃ p dg n, q = Round121.bindingFrame p dg n
def AbsorbShape (q : Bytes) : Prop := ∃ s row payload, q = RawTranscriptFrameBytes.absorb s row payload
def TranscriptShape (q : Bytes) : Prop :=
  AbsorbShape q ∨
  (∃ x root, q = Fixed.semanticStartAddress x root) ∨
  (∃ s, q = Fixed.challengeInput s) ∨
  (∃ s, q = Fixed.advanceInput s) ∨
  (∃ tag s, q = AspisR1.RawTranscriptFrameBytes.reseed tag s)

def HeadShape (ab : Bytes → Prop) (q : Bytes) : Prop :=
  (∃ (x : AspisRR.Public) (v : Fin 256) (dg n : State), q = AspisRR.Fixed.precommitAddress x v dg n) ∨ ab q

def RootShape (q : Bytes) : Prop := ∃ l r : State, q = AspisRR.Fixed.nodeAddress l r

def clsL (isT ab : Bytes → Prop) : Classification Bytes
  | .transcript => isT
  | .head => HeadShape ab
  | .root => RootShape

theorem allOut_of_returns {R : Type} (p : Program Q A R) (P : R → Prop)
    (h : ∀ r, AspisRR.RealDelivered.returns p r → P r) : AllOut P p := by
  induction p with
  | done r => exact h r rfl
  | ask q next ih => exact fun a => ih a (fun r hr => h r ⟨a,hr⟩)

open PVSim.Causal PVSim.Prelude PTOP.ComposeReplayX

theorem row_classified (x : AspisRR.Public) (r : Row4) :
    ∀ qa ∈ r.reads x, TranscriptShape qa.1 := by
  intro qa h
  simp only [Row4.reads, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact Or.inl ⟨r.before,r.row,_,rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))

theorem opening_classified (r : OpeningFrame5) : TranscriptShape r.address := by
  cases r with
  | start tag s =>
    have hd : PVSim.Prelude.ascii "UNPROVED:R1:PRIVATE-SALTED:P3" = RawTranscriptFrameBytes.openingDomain := by decide +kernel
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨tag,s,?_⟩)))
    simp only [OpeningFrame5.address, RawTranscriptFrameBytes.reseed, hd]
  | absorb s row payload => exact Or.inl ⟨s,row,_,rfl⟩
  | squeeze s => exact Or.inr (Or.inr (Or.inl ⟨s,rfl⟩))
  | advance s => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s,rfl⟩)))

theorem block_classified (b : Block5) : ∀ qa ∈ b.reads, TranscriptShape qa.1 := by
  intro qa h
  simp only [Block5.reads, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact opening_classified (.absorb b.before b.row b.payload)
  · exact opening_classified (.squeeze b.absorbed)
  · exact opening_classified (.advance b.absorbed)

theorem pair_classified (b : Pair5) : ∀ qa ∈ b.reads, TranscriptShape qa.1 := by
  intro qa h
  simp only [Pair5.reads, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact opening_classified (.squeeze b.before)
  · exact opening_classified (.advance b.before)

theorem transcript_append (xs ys : List (Bytes × State))
    (hx : ∀ qa ∈ xs, TranscriptShape qa.1) (hy : ∀ qa ∈ ys, TranscriptShape qa.1) :
    ∀ qa ∈ xs ++ ys, TranscriptShape qa.1 := by
  intro qa h
  rcases List.mem_append.mp h with h | h
  · exact hx qa h
  · exact hy qa h

theorem transcript_classified (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : PTOP.ComposeChallenge40P.Reader40) :
    ∀ qa ∈ transcriptLogX x pub tc, TranscriptShape qa.1 := by
  let g : GamePublication := ⟨pub, transcriptAnswersX tc⟩
  have hs : ∀ qa ∈ [(AspisRR.Repaired.frameAddress x (.start pub.roots.1), g.answer10 0)], TranscriptShape qa.1 := by
    intro qa h
    simp only [List.mem_singleton] at h
    subst qa
    exact Or.inr (Or.inl ⟨x,_,rfl⟩)
  have hr : ∀ qa ∈ (List.range 27).flatMap (fun r => (semanticRow10 g r).reads x), TranscriptShape qa.1 := by
    intro qa h
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp h
    exact row_classified x _ qa hr
  have ht : ∀ qa ∈ [((OpeningFrame5.start 2 (g.answer10 81)).address,g.answer10 82)], TranscriptShape qa.1 := by
    intro qa h
    simp only [List.mem_singleton] at h
    subst qa
    exact opening_classified (.start 2 (g.answer10 81))
  have ho : ∀ qa ∈ (List.range' 27 4).flatMap (fun r => (openingRow10 g r).reads), TranscriptShape qa.1 := by
    intro qa h
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp h
    exact block_classified _ qa hr
  have hq : ∀ qa ∈ (scanner10 g).reads, TranscriptShape qa.1 := by
    intro qa h
    change qa ∈ _ :: _ at h
    rcases List.mem_cons.mp h with rfl | h
    · exact opening_classified (.absorb (scanner10 g).before 31 (scanner10 g).payload)
    · obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp h
      exact pair_classified _ qa hr
  exact transcript_append _ _
    (transcript_append _ _ (transcript_append _ _ (transcript_append _ _
      (transcript_append _ _ hs hr) ht) ho) hq) (block_classified _)

theorem head_classified (x : AspisRR.Public) (variant : Fin 256) (dig nonce : State)
    (tr : ManySpend.Rpl.TreeReader) :
    ∀ qa ∈ headReadsX x variant dig nonce tr, HeadShape BindingShape qa.1 := by
  intro qa h
  simp only [headReadsX, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · have hd : PVSim.Prelude.ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" =
        [85,78,80,82,79,86,69,68,58,82,49,58,80,51,58,80,82,73,86,65,84,69,45,65,84,84,69,77,80,84] := by decide +kernel
    refine Or.inl ⟨x,variant,dig,nonce,?_⟩
    simp only [ExtraFrame.address, Fixed.precommitAddress, hd, Prod.fst]
  · exact Or.inr ⟨_,dig,nonce,rfl⟩

theorem published_classified (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : PTOP.ComposeChallenge40P.Reader40) (tr : ManySpend.Rpl.TreeReader)
    (variant : Fin 256) (dig nonce : State) :
    ∀ qa ∈ transcriptLogX x pub tc ++ headReadsX x variant dig nonce tr ++ ManySpend.Rpl.topPatches tr,
      Classified (clsL TranscriptShape BindingShape) qa.1 := by
  intro qa h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact ⟨.transcript, transcript_classified x pub tc qa h⟩
    · exact ⟨.head, head_classified x variant dig nonce tr qa h⟩
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact ⟨.root, _, _, rfl⟩
end ManySpend.RplPrem
end

noncomputable section
open Classical
namespace ManySpend.RplPrem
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
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


open ManySpend.Rpl


theorem adapter_classified (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (result : (Reply Wire × Patch Bytes State) × WalletStore)
    (h : AspisRR.RealDelivered.returns
      (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) result) :
    ∀ qa ∈ result.1.2, Classified (clsL TranscriptShape BindingShape) qa.1 := by
  unfold adapterProgram at h
  dsimp only at h
  split at h
  · exact returns_readTasks_bind _ _ (fun z => ∀ qa ∈ z.1.2, Classified (clsL TranscriptShape BindingShape) qa.1) (by
      intro tr z hz
      cases hz
      exact published_classified _ _ _ _ _ _ _) _ result h
  · rename_i hobs
    cases h
    simp only [adapterResult]
    cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape with
    | inl tag => simp [outputReads62]
    | inr op =>
      cases op with
      | none => simp [outputReads62]
      | some z => exact False.elim (hobs z.1 z.2.1 z.2.2 ho)

theorem hClassified (exposed : Wire → List Bytes) :
    ProviderClassified (clsL TranscriptShape BindingShape) (RP exposed) := by
  intro i c r x m ss cc dig
  apply allOut_of_returns
  intro z hz
  exact adapter_classified pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 serialize variant available x ss m.1 m.2 dig z hz

end Simulator
end ManySpend.RplPrem
end
#print axioms ManySpend.RplPrem.transcript_classified
#print axioms ManySpend.RplPrem.head_classified
#print axioms ManySpend.RplPrem.published_classified
#print axioms ManySpend.RplPrem.hClassified
