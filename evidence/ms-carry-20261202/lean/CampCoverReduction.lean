import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs
import PublicKernelBounds

-- PROVENANCE: port CoverSupportCore from codex/pv-ms-cover-20261202 ebdea26f14586de42d52a8e96ba28d646d22b9b9 evidence/ms-embed-20261130/lean/CoverSupportCore.lean sha256 b47a84401ad7d50623da6197c93cc6c75379d3e1a55b8b5222c2c6b3903890a7
-- PROVENANCE: port CoverPositiveTape from codex/pv-ms-cover-20261202 ebdea26f14586de42d52a8e96ba28d646d22b9b9 evidence/ms-embed-20261130/lean/CoverPositiveTape.lean sha256 942d0438c8d43868dcaf248944d505abb6cc8e8c8f57ac3eaffd5e3ba5d857db
-- PROVENANCE: port CoverSimReduction from codex/pv-ms-cover-20261202 ebdea26f14586de42d52a8e96ba28d646d22b9b9 evidence/ms-embed-20261130/lean/CoverSimReduction.lean sha256 34d4a19077a22bfd771e72118f323504a393c4891b7f1126371102f27a99dfdc

/-! Positive-weight support transport. A scalar law equality for every event
transfers a pointwise property only on positive-weight source entries. -/
namespace ManySpend.Camp.Cover
noncomputable section
open Classical

 def weightedMass {X Y : Type} (xs : List (X × ℚ)) (f : X → Y) (ev : Y → Prop) : ℚ :=
  (xs.map (fun z => if ev (f z.1) then z.2 else 0)).sum

 theorem weightedMass_nonneg {X Y : Type} (xs : List (X × ℚ)) (f : X → Y)
    (ev : Y → Prop) (nonneg : ∀ z ∈ xs, 0 ≤ z.2) : 0 ≤ weightedMass xs f ev := by
  apply List.sum_nonneg
  intro q hq
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
  split_ifs
  · exact nonneg z hz
  · exact le_rfl

 theorem weightedMass_pos {X Y : Type} (xs : List (X × ℚ)) (f : X → Y)
    (ev : Y → Prop) (nonneg : ∀ z ∈ xs, 0 ≤ z.2)
    (x : X) (w : ℚ) (mem : (x,w) ∈ xs) (pos : 0 < w) (holds : ev (f x)) :
    0 < weightedMass xs f ev := by
  induction xs with
  | nil => simp at mem
  | cons z zs ih =>
    simp only [List.mem_cons] at mem
    simp only [weightedMass, List.map_cons, List.sum_cons]
    have hn := weightedMass_nonneg zs f ev (fun t ht => nonneg t (List.mem_cons_of_mem _ ht))
    rcases mem with h | h
    · subst z
      rw [if_pos holds]
      exact add_pos_of_pos_of_nonneg pos hn
    · have hp := ih (fun t ht => nonneg t (List.mem_cons_of_mem _ ht)) h
      have hz : 0 ≤ (if ev (f z.1) then z.2 else 0) := by
        split_ifs
        · exact nonneg z (List.mem_cons_self)
        · exact le_rfl
      exact add_pos_of_nonneg_of_pos hz hp

 /-- No claim about zero-weight tapes is needed or obtained. -/
 theorem property_of_equal_laws {X Y Z : Type} (xs : List (X × ℚ)) (ys : List (Y × ℚ))
    (f : X → Z) (g : Y → Z) (good : Z → Prop)
    (nonneg : ∀ z ∈ xs, 0 ≤ z.2)
    (laws : ∀ ev, weightedMass xs f ev = weightedMass ys g ev)
    (native : ∀ y w, (y,w) ∈ ys → good (g y))
    (x : X) (w : ℚ) (mem : (x,w) ∈ xs) (pos : 0 < w) : good (f x) := by
  by_contra bad
  have positive := weightedMass_pos xs f (fun z => ¬ good z) nonneg x w mem pos bad
  rw [laws] at positive
  have zero : weightedMass ys g (fun z => ¬ good z) = 0 := by
    apply List.sum_eq_zero
    intro q hq
    obtain ⟨⟨y,v⟩, hy, rfl⟩ := List.mem_map.mp hq
    exact if_neg (not_not.mpr (native y v hy))
  rw [zero] at positive
  exact (lt_irrefl 0) positive

end
end ManySpend.Camp.Cover
#print axioms ManySpend.Camp.Cover.property_of_equal_laws

/-! The concrete public tape law has positive weight at EVERY tape. Thus the
accepted positive-weight version of coverSim can discharge the existing
all-tapes premise once its native-address support is established. -/
noncomputable section
open Classical
namespace ManySpend.Camp.Cover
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

end ManySpend.Camp.Cover
end

noncomputable section
open Classical
namespace ManySpend.Camp.Cover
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
end ManySpend.Camp.Cover
end
#print axioms ManySpend.Camp.Cover.positive_dependent
#print axioms ManySpend.Camp.Cover.positive_tape
#print axioms ManySpend.Camp.Cover.positive_publicSeed
#print axioms ManySpend.Camp.Cover.positive_publicTape

/-! Exact reduction of candidate-union coverage to zero mass of uncovered
replay addresses. The residual zero-mass premise is explicit. -/
noncomputable section
open Classical
namespace ManySpend.Camp.Cover
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open PVSim.Causal PVSim.Prelude PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
set_option synthInstance.maxSize 4096
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable (P : PublicProtocol pivot F E)


variable {I : Type} [Fintype I] [Nonempty I]
    (a : I → AspisData pivot F E)

/-- The positive-tape version suffices for the unchanged coverSim binder. -/
theorem coverSim_of_positive
    (i : I) (σ : PC50) (pv : State)
    (cover : ∀ tape : FullPublication.PublicTape P,
      PositiveSupport (publicTapeLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint) tape →
      ∀ e, e ∈ outputReads62 (FullPublication.draw P a i σ pv (FullPublication.encode P a) tape) →
        e.1 ∈ addressUnion a) :
    ∀ (tape : FullPublication.PublicTape P) e,
      e ∈ outputReads62 (FullPublication.draw P a i σ pv (FullPublication.encode P a) tape) →
        e.1 ∈ addressUnion a := by
  intro tape
  exact cover tape (positive_publicTape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
    P.terminal P.queryPoint P.foldPoint tape)

/-- Route B's exact remaining scalar obligation. This is a reduction, not a
discharge of native-address coverage: the zero-mass hypothesis remains. -/
theorem coverSim_of_kernel_zero
    (i : I) (σ : PC50) (pv : State)
    (zero : publicKernel P (FullPublication.encode P a) (pubView (a i).s (a i).store) σ pv
      (fun obs => ∃ e ∈ outputReads62 obs, e.1 ∉ addressUnion a) = 0) :
    ∀ (tape : FullPublication.PublicTape P) e,
      e ∈ outputReads62 (FullPublication.draw P a i σ pv (FullPublication.encode P a) tape) →
        e.1 ∈ addressUnion a := by
  apply coverSim_of_positive P a i σ pv
  intro tape ht e he
  by_contra outside
  obtain ⟨w, hw, hp⟩ := ht
  let L := publicTapeLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
    P.terminal P.queryPoint P.foldPoint
  let draw := FullPublication.draw P a i σ pv (FullPublication.encode P a)
  let bad := fun obs : RawObservation (FullPublication.Carrier P a) => ∃ e ∈ outputReads62 obs, e.1 ∉ addressUnion a
  have positive : 0 < weightedMass L.weights draw bad :=
    weightedMass_pos L.weights draw bad L.nonnegative tape w hw hp ⟨e, he, outside⟩
  rw [FullPublication.kernel_tape] at zero
  have masszero : weightedMass L.weights draw bad = 0 := by
    simpa only [weightedMass, expectation, listExpect, indicator, mul_ite, mul_one, mul_zero,
      L, draw, bad, FullPublication.draw] using zero
  rw [masszero] at positive
  exact (lt_irrefl 0) positive

end ManySpend.Camp.Cover
end
#print axioms ManySpend.Camp.Cover.coverSim_of_positive
#print axioms ManySpend.Camp.Cover.coverSim_of_kernel_zero
