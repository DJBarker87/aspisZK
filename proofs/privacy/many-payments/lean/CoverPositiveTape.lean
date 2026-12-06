import PublicKernelBounds
import CoverSupportCore

/-! The concrete public tape law has positive weight at EVERY tape. Thus the
accepted positive-weight version of coverSim can discharge the existing
all-tapes premise once its native-address support is established. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
set_option autoImplicit false

 def PositiveSupport {X : Type} (L : Law X) (x : X) : Prop :=
  ∃ w, (x,w) ∈ L.weights ∧ 0 < w

 theorem positive_uniform {X : Type} [Fintype X] [Nonempty X] (x : X) :
    PositiveSupport (uniformLaw X) x := by
  refine ⟨uniform x, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩
  · unfold uniform
    exact div_pos zero_lt_one (by exact_mod_cast Fintype.card_pos (α := X))

 theorem positive_push {X Y : Type} (L : Law X) (f : X → Y) (x : X)
    (hx : PositiveSupport L x) : PositiveSupport (push L f) (f x) := by
  obtain ⟨w, hw, hp⟩ := hx
  exact ⟨w, List.mem_map.mpr ⟨(x,w), hw, rfl⟩, hp⟩

 theorem positive_bind {X Y : Type} (L : Law X) (f : X → Law Y) (x : X) (y : Y)
    (hx : PositiveSupport L x) (hy : PositiveSupport (f x) y) :
    PositiveSupport (bind L f) y := by
  obtain ⟨u, hu, hpu⟩ := hx
  obtain ⟨v, hv, hpv⟩ := hy
  refine ⟨u*v, ?_, mul_pos hpu hpv⟩
  exact List.mem_flatMap.mpr ⟨(x,u), hu, List.mem_map.mpr ⟨(y,v), hv, rfl⟩⟩

 theorem positive_dependent {T J : Type} {R F : T → Type}
    [Fintype T] [Fintype J] [∀ t, Fintype (R t)] [∀ t, Fintype (F t)]
    [Nonempty T] [Nonempty J] [∀ t, Nonempty (R t)] [∀ t, Nonempty (F t)]
    (seed : DependentSeed T J R F) : PositiveSupport dependentLaw seed := by
  rcases seed with ⟨t,r,j,f⟩
  apply positive_bind _ _ t _ (positive_uniform t)
  apply positive_bind _ _ r _ (positive_uniform r)
  apply positive_bind _ _ j _ (positive_uniform j)
  exact positive_push _ _ f (positive_uniform f)

 theorem positive_tape {X : Type} (L : Law X) (full : ∀ x, PositiveSupport L x) :
    ∀ n (t : Fin n → X), PositiveSupport (tapeLaw L n) t := by
  intro n
  induction n with
  | zero =>
    intro t
    have h : t = Fin.elim0 := by funext i; exact Fin.elim0 i
    subst t
    exact ⟨1, List.mem_singleton_self _, zero_lt_one⟩
  | succ n ih =>
    intro t
    rw [← Fin.cons_self_tail t]
    apply positive_bind _ _ (t 0) _ (full (t 0))
    exact positive_push _ _ (Fin.tail t) (ih (Fin.tail t))

end ManySpend.Cover
end

noncomputable section
open Classical
namespace ManySpend.Cover
open ManySpend.PublicSampler
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] Finset.univ Fintype.card supportT publicJoint publicTCReader publicIssued

attribute [local irreducible] tapeExpect simLaw callDraw callStore adapterResult

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)



open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler


theorem positive_publicSeed (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    PositiveSupport (publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint) seed := by
  letI (t : ReplayTC → State) : Nonempty (FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t) :=
    (PTOP.ComposeSupportW.supportT_nonemptyW pivot base terminal
      (fun _ : Unit => publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint
        (publicTCReader t)) ()).to_subtype
  exact positive_dependent seed

theorem positive_publicTape (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    PositiveSupport (publicTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint) tape :=
  positive_tape _ (positive_publicSeed pivot g base words layout tower ext terminal queryPoint foldPoint) _ tape

end Simulator
end ManySpend.Cover
end
#print axioms ManySpend.Cover.positive_dependent
#print axioms ManySpend.Cover.positive_tape
#print axioms ManySpend.Cover.positive_publicSeed
#print axioms ManySpend.Cover.positive_publicTape
