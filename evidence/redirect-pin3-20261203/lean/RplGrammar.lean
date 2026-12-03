import RplProvider
import FiniteProgramCarrier
import R1MixedLeafEncoding
import R1FoldedLeafCodec
import AspisRRRealNativeDead

/-! Imports `AspisRR.RealNativeDead.NativeShape` directly from `AspisRRRealNativeDead`.
The actual provider also reads the public anchor. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.Rpl
open HonestCall ManySpend.FiniteTree ManySpend.FiniteLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealNativeDead AspisR1

def ReadsOnly {R : Type} (P : Bytes → Prop) : Program Bytes State R → Prop
  | .done _ => True
  | .ask q next => P q ∧ ∀ a, ReadsOnly P (next a)

def CanonicalPayload (payload : Bytes) : Prop :=
  (∃ c, payload = MixedLeafEncoding.encodeC1 c) ∨
  (∃ c, payload = MixedLeafEncoding.encodeC2 c) ∨
  (∃ c, payload = FoldedLeafCodec.encodeFolded c)

def CanonicalPublication (pub : PVSim.Causal.Publication) : Prop :=
  ∀ q ∈ pub.openings, ∀ t : Fin 3, CanonicalPayload (opening q t).leaf.payload

theorem canonical_leaf (tag : Fin 256) (payload : Bytes) (salt : State)
    (h : CanonicalPayload payload) : NativeShape (AspisRR.Fixed.saltedLeafAddress tag payload salt) := by
  rcases h with ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩
  · exact .c1 tag c salt
  · exact .c2 tag c salt
  · exact .folded tag c salt

theorem readsOnly_mono {R : Type} (P Q : Bytes → Prop) (pq : ∀ a, P a → Q a)
    (p : Program Bytes State R) (h : ReadsOnly P p) : ReadsOnly Q p := by
  induction p with
  | done r => trivial
  | ask a next ih => exact ⟨pq a h.1, fun x => ih x (h.2 x)⟩

theorem readsOnly_readTasks_bind {R : Type} (tasks : List Task) (P : Bytes → Prop)
    (good : ∀ task ∈ tasks, ∀ tr, P (task.address tr))
    (next : TreeReader → Program Bytes State R) (hn : ∀ tr, ReadsOnly P (next tr)) :
    ∀ tr, ReadsOnly P ((readTasks tasks tr).bind next) := by
  induction tasks with
  | nil => exact hn
  | cons task rest ih =>
    intro tr
    refine ⟨good task List.mem_cons_self tr, fun answer => ?_⟩
    exact ih (fun t ht => good t (List.mem_cons_of_mem _ ht)) (setLabel tr task.target answer)

theorem treeTasks_native (pub : PVSim.Causal.Publication) (h : CanonicalPublication pub) :
    ∀ task ∈ treeTasks pub, ∀ tr, NativeShape (task.address tr) := by
  intro task ht tr
  simp only [treeTasks, List.mem_append] at ht
  rcases ht with hl | hn
  · obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp hl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact canonical_leaf _ _ _ (h q hq t)
  · obtain ⟨l,_,ht⟩ := List.mem_flatMap.mp hn
    obtain ⟨q,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact .node _ _

/-- Carrier enlargement covers all answers on all branches, with no union
loss. In particular it contains every swapped address actually read. -/
def enlargedCarrier {R : Type} (D : Finset Bytes) (p : Program Bytes State R) : Finset Bytes :=
  D ∪ addresses p

theorem enlargedCarrier_old {R : Type} (D : Finset Bytes) (p : Program Bytes State R) :
    D ⊆ enlargedCarrier D p := Finset.subset_union_left

theorem enlargedCarrier_reads {R : Type} (D : Finset Bytes) (p : Program Bytes State R) :
    Supported (enlargedCarrier D p) p := by
  have mono : ∀ p : Program Bytes State R, ∀ D E : Finset Bytes,
      D ⊆ E → Supported D p → Supported E p := by
    intro p
    induction p with
    | done r => intros; trivial
    | ask a next ih => intro D E de hp; exact ⟨de hp.1, fun x => ih x D E de (hp.2 x)⟩
  exact mono p _ _ Finset.subset_union_right (supported_addresses p)

/-- The published patch has 115 transcript, two head and three top entries. -/
theorem published_patch_length (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : PTOP.ComposeChallenge40P.Reader40) (tr : TreeReader)
    (variant : Fin 256) (dig nonce : State) :
    (PTOP.ComposeReplayX.transcriptLogX x pub tc ++
      PTOP.ComposeReplayX.headReadsX x variant dig nonce tr ++ topPatches tr).length = 120 := by
  simp only [List.length_append, PTOP.ComposeReplayX.transcriptLogX_length,
    topPatches_length, PTOP.ComposeReplayX.headReadsX, List.length_cons, List.length_nil]

end ManySpend.Rpl
end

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


open AspisRR.RealNativeDead
/-- Canonical payload binding is explicit; no arbitrary payload is called
canonical. This is the exact remaining public-publisher obligation. -/
theorem adapterProgram_native (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (canonical_publication : ∀ i pub replay,
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape =
          .inr (some (i,pub,replay)) → CanonicalPublication pub) :
    ReadsOnly NativeShape
      (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) := by
  unfold adapterProgram
  dsimp only
  split
  · apply readsOnly_readTasks_bind
    · apply treeTasks_native
      exact canonical_publication _ _ _ (by assumption)
    · intro tr; trivial
  · trivial

/-- Full code grammar includes the retained public-anchor query. -/
theorem phases_read_shape (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public)
    (sample : SS pivot g base words layout tower ext terminal queryPoint foldPoint) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (canonical_publication : ∀ dig j pub replay,
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 (adapterView variant available x st) sample.1 dig id sample.2 =
          .inr (some (j,pub,replay)) → CanonicalPublication pub) :
    ReadsOnly (fun a => a = x.pubBytes ∨ NativeShape a)
      ((phases pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available).code i c r x sample st seed) := by
  refine ⟨Or.inl rfl, fun dig => ?_⟩
  apply readsOnly_mono NativeShape _ (fun _ h => Or.inr h)
  exact adapterProgram_native pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 serialize variant available x st sample.1 sample.2 dig (canonical_publication dig)

end Simulator
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.treeTasks_native
#print axioms ManySpend.Rpl.enlargedCarrier_reads
#print axioms ManySpend.Rpl.adapterProgram_native
#print axioms ManySpend.Rpl.phases_read_shape

#print axioms ManySpend.Rpl.published_patch_length
