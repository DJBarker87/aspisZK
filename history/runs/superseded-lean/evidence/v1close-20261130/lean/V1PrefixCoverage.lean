import V1SemanticPath
import V1HelperReachability
import V1PublicI52

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ComposeInstance44P PTOP.ComposePathW PTOP.ComposeChallenge40P
open PTOP.ComposeFactor33P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic22P
open PTOP.ComposeArithmetic18P PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LinkModel
open PTOP.ComposeFinal52P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode c2Code3 semanticCode Finset.univ

/-- Existing pin constants for the full C1, helper, C2, and semantic rows. -/
def prefixLength : Nat := A40 + (6 + PModel.offset 18 19 + 3*13)

/-- This intermediate property contains only helper/padding existence. The
installed instance below derives it from existing balance facts. -/
def HelperReachable {C D : Type} (s : CallInputs21 C D) : Prop :=
  ∀ ready : Ready21, ∃ (lambda chi : State) (raw hs : List Q4),
    s.helper (Semantic.sample lambda) (Semantic.sample chi) = .ok raw ∧
    Semantic.applyPadding (s.padding ready) raw = .ok hs ∧
    hs.length = 1024 ∧ Semantic.sum hs = Semantic.zero

/-- Entering calls cover the ENTIRE prefix block. No arithmetic or publication
success is assumed, and tree recursion is never evaluated. -/
theorem prefix_coverage_of_helper {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (hentry : EntersMaterial44 s store)
    (helper : HelperReachable s) :
    ∀ i, i < prefixLength → (.prefixTranscript,i) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨sec,hsec,hres⟩ := env_none44 _ _ _ hentry
  let d := attemptData7 (backbone21 s).data 0 store
  obtain ⟨L,result,hp,ready,hready⟩ := prelude_accept_pathW 0
    ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store sec hsec hres
  obtain ⟨trace,hrec⟩ := record_pathW hp
  obtain ⟨lambda,chi,raw,hs,hh,hpad,hlen,hsum⟩ := helper (restrictReady21 (restrictReady ready))
  let pad := selectPadding14m s.fallbackPadding (padding21 s) result
  have hpad' : Semantic.applyPadding pad raw = .ok hs := by
    simpa only [pad,selectPadding14m,hready,padding21] using hpad
  obtain ⟨out,hout⟩ := afterPrelude_full_path d s.publicInput s.history s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum (trace,result) ready hready
    lambda chi raw hs hh hpad' hlen hsum
  intro i hi
  have hm := mark_roles44 0 .prefixTranscript hout 0 i hi
  simp only [Nat.zero_add] at hm
  have ha : (0,Block33.prefixTranscript,i) ∈ roleSet33
      (afterPrelude33 0 d s.publicInput s.history s.helper pad
        (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5
        (trace,result)) := by
    unfold afterPrelude33
    exact roleSet_bind_left44 _ _ (roleSet_record44 _ hm)
  have ht : (0,Block33.prefixTranscript,i) ∈ roleSet33 (attempt33 s 0 store) := by
    unfold attempt33
    exact roleSet_bind_cont44 hrec _ (roleSet_bind_left44 _ _ (roleSet_record44 _ ha))
  apply index_mem33 _ (0,.prefixTranscript,i)
  rw [mem_roles33]
  unfold guarded33
  rw [if_pos hpre]
  change (0,Block33.prefixTranscript,i) ∈ roleSet33 (call33 s (7+1) 0 store)
  unfold call33
  exact roleSet_bind_left44 _ _ (roleSet_record44 _ ht)

section Installed
variable {F E : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (early : List Q4 → Bool) (trace guard : PublicChallenges7 → Bool)
    (weights : OpeningMaterial21 → E5 → Bool) (evaluation : Vector5 256 → Bool)

set_option hygiene false in
local notation "S" => I52 pivot g base layout words tower ext pre index variant terminal data
  publicInput history domain queryPoint foldPoint early trace guard weights evaluation

theorem installed_helperReachable (pc : PC50)
    (hpivot : pivot ∉ g.inactive)
    (balance : ∀ lambda chi, helperClear23 pre index variant lambda chi →
      ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0) :
    HelperReachable (withCoins50 S pc) := by
  intro ready
  exact installed_helper_reachable pivot g base layout words tower pre index variant hpivot balance ready

/-- Published helper balance and pivot shape suffice for the full prefix,
including every C1/C2 tree answer, on an entering call. -/
theorem installed_prefix_coverage (pc : PC50) (store : Store)
    (hpre : publicPrecheck21 (withCoins50 S pc) = true)
    (hentry : EntersMaterial44 (withCoins50 S pc) store)
    (hpivot : pivot ∉ g.inactive)
    (balance : ∀ lambda chi, helperClear23 pre index variant lambda chi →
      ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0) :
    ∀ i, i < prefixLength →
      (.prefixTranscript,i) ∈ indexCover33 (guarded33 (withCoins50 S pc) store) :=
  prefix_coverage_of_helper _ _ hpre hentry
    (installed_helperReachable pivot g base layout words tower ext pre index variant terminal data
      publicInput history domain queryPoint foldPoint early trace guard weights evaluation pc hpivot balance)
end Installed
#print axioms prefix_coverage_of_helper
#print axioms installed_helperReachable
#print axioms installed_prefix_coverage
end V1Close
