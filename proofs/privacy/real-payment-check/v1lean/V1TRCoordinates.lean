import V1UniformCoordinates
import ComposeReadback50bP

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.ComposeFactor33P PTOP.ComposeReadback50P
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A finite footprint supplied by the public publication algorithm. -/
def finiteReader (Q : Finset (Block33 × Nat)) (t : ↥Q → State) : Block33 → Nat → State :=
  fun b i => if h : (b,i) ∈ Q then t ⟨(b,i),h⟩ else 0

/-- Coordinate coverage and the TR partition, both explicit obligations. -/
def CoversTR {O : Type} (p : Code33 O) (Q : Finset (Block33 × Nat)) : Prop :=
  ∀ q ∈ Q, q ∈ indexCover33 p ∧ ¬tcIndex33 q ∧ ¬jIndex33 q

def trFootprintIn {O : Type} (p : Code33 O) (Q : Finset (Block33 × Nat)) (hc : CoversTR p Q)
    (q : ↥Q) : TRIndex33 p := ⟨⟨q.val,(hc q.val q.property).1⟩,(hc q.val q.property).2⟩

theorem trFootprintIn_injective {O : Type} (p : Code33 O) (Q : Finset (Block33 × Nat))
    (hc : CoversTR p Q) : Function.Injective (trFootprintIn p Q hc) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun r : TRIndex33 p => r.val.val) h

theorem trAt50_covered {C D : Type} (s : CallInputs21 C D) (st : Store)
    (t : TRIndex33 (guarded33 s st) → State) (q : Block33 × Nat)
    (hc : q ∈ indexCover33 (guarded33 s st)) (ht : ¬tcIndex33 q) (hj : ¬jIndex33 q) :
    trAt50 s st t q.1 q.2 = t ⟨⟨q,hc⟩,ht,hj⟩ := by
  unfold trAt50
  simp only [indexEncode33, dite_eq_left hc, dite_eq_left (And.intro ht hj)]

theorem tr_reader_agrees {C D : Type} (s : CallInputs21 C D) (st : Store)
    (Q : Finset (Block33 × Nat)) (hc : CoversTR (guarded33 s st) Q)
    (t : TRIndex33 (guarded33 s st) → State) (q : Block33 × Nat) (hq : q ∈ Q) :
    trAt50 s st t q.1 q.2 =
      finiteReader Q (t ∘ trFootprintIn (guarded33 s st) Q hc) q.1 q.2 := by
  rw [trAt50_covered s st t q (hc q hq).1 (hc q hq).2.1 (hc q hq).2.2]
  simp only [finiteReader, dite_eq_left hq, Function.comp_apply, trFootprintIn]

attribute [local irreducible] finiteReader trFootprintIn Finset.univ
attribute [-instance] Subtype.instDecidableEq

/-- Any algorithm reading only a covered public TR footprint has a common
law on a uniform tape over that footprint. Duplicate reads remain correlated. -/
theorem tr_algorithm_law {C D Z : Type} (s : CallInputs21 C D) (st : Store)
    (Q : Finset (Block33 × Nat)) (hc : CoversTR (guarded33 s st) Q)
    (f : (Block33 → Nat → State) → Z)
    (hf : ∀ r r', (∀ q ∈ Q, r q.1 q.2 = r' q.1 q.2) → f r = f r') :
    push uniform (fun t => f (trAt50 s st t)) =
      push uniform (fun t => f (finiteReader Q t)) := by
  have he : (fun t => f (trAt50 s st t)) =
      (fun t => f (finiteReader Q (t ∘ trFootprintIn (guarded33 s st) Q hc))) := by
    funext t
    exact hf _ _ (tr_reader_agrees s st Q hc t)
  rw [he]
  exact push_uniform_coordinates (trFootprintIn (guarded33 s st) Q hc)
    (trFootprintIn_injective (guarded33 s st) Q hc) (fun t => f (finiteReader Q t))

#print axioms trFootprintIn_injective
#print axioms trAt50_covered
#print axioms tr_reader_agrees
#print axioms tr_algorithm_law
end V1Close
