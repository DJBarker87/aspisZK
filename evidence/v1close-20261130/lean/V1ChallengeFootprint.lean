import V1UniformCoordinates
import ComposeChallenge40P

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Fixed public footprint of the installed challenge decoder. -/
abbrev ChallengeFootprint := ↥reads40.toFinset

def footprintReader (t : ChallengeFootprint → State) : Reader40 := fun b i =>
  if h : (b,i) ∈ reads40.toFinset then t ⟨(b,i),h⟩ else 0

/-- This is an explicit unresolved reachability condition when applied to a
source call; it must not be placed in PublicView or hidden in baseline_public. -/
def CoversChallenge {O : Type} (p : Code33 O) : Prop :=
  ∀ q ∈ reads40, q ∈ indexCover33 p ∧ tcIndex33 q

def footprintIn {O : Type} (p : Code33 O) (hc : CoversChallenge p)
    (q : ChallengeFootprint) : TCIndex33 p :=
  ⟨⟨q.val,(hc q.val (List.mem_toFinset.mp q.property)).1⟩,
    (hc q.val (List.mem_toFinset.mp q.property)).2⟩

theorem footprintIn_injective {O : Type} (p : Code33 O) (hc : CoversChallenge p) :
    Function.Injective (footprintIn p hc) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun r : TCIndex33 p => r.val.val) h

theorem challenge_factors_footprint {O : Type} (p : Code33 O) (hc : CoversChallenge p)
    (t : TCIndex33 p → State) :
    decodeTC40 p t = decodeControl40 (footprintReader (t ∘ footprintIn p hc)) := by
  apply decode_reads40
  intro q hq
  have hmem : q ∈ reads40.toFinset := List.mem_toFinset.mpr hq
  rw [tcReader40_eq p t q.1 q.2 (hc q hq).1 (hc q hq).2]
  simp only [footprintReader, dif_pos hmem, Function.comp_apply, footprintIn]

attribute [local irreducible] footprintIn footprintReader decodeControl40 reads40 Finset.univ
attribute [-instance] Subtype.instDecidableEq

/-- Full challenge law on one fixed tape, provided all its coordinates are
covered. No equality of unused role coordinates or whole covers is needed. -/
theorem challenge_law_of_coverage {O : Type} (p : Code33 O) (hc : CoversChallenge p) :
    push uniform (decodeTC40 p) = push uniform (fun t => decodeControl40 (footprintReader t)) := by
  have hf : decodeTC40 p =
      (fun t => decodeControl40 (footprintReader (t ∘ footprintIn p hc))) :=
    funext (challenge_factors_footprint p hc)
  rw [hf]
  exact push_uniform_coordinates (footprintIn p hc) (footprintIn_injective p hc)
    (fun t => decodeControl40 (footprintReader t))

#print axioms footprintIn_injective
#print axioms challenge_factors_footprint
#print axioms challenge_law_of_coverage
end V1Close
