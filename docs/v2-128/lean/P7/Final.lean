import P7.Air

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial
open scoped Classical V2.Sound.Concrete

variable (D : Geometry M F G) (s : Statement)
local notation "m" => Record.excluded
local notation "A" => completeAir s D
variable (T : Messages M F G) (w : Coins D m)

def residualTests : Polys G 2 20 := fun i =>
  ⟨residual D m w (if i = 0 then left D m T w else right D m T w),
   Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 21) (by decide) _)⟩

def pairTest : Polys G 1 1 :=
  fun _ => ⟨lastError D A m T w, Cube.linear _ _⟩

def quadratics : Sequence F G 6 1 2 := fun i r _ =>
  let u := Cube.steps 5 T.final (lastWeight D A m w) (D.e ∘ r) i
  ⟨(T.certificate i).val - u.val,
    natDegree_sub_le _ _ |>.trans (max_le (T.certificate i).property u.property)⟩

attribute [local irreducible] lastWeight
theorem finalTests (p : Strategy (Game D m))
    (h₁ : msg D m w p .residual = residualTests D T w)
    (h₂ : msg D m w p .finalBatch = pairTest D s T w)
    (h₃ : msg D m w p .finalRounds = quadratics D s T w) :
    FinalTests D A m T w p := by
  refine ⟨fun v i => (basisDot _ _ _).symm,?_,?_,?_⟩
  · rw [h₁]
    exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  · rw [h₂]
    exact ⟨0,rfl⟩
  · rw [h₃]
    refine ⟨_,Cube.chain 5 T.final (lastWeight D A m w) (lastPoint D m w),fun i => ⟨0,?_⟩⟩
    apply congrArg (fun u : Short G 2 => (T.certificate i).val - u.val)
    apply Cube.causal
    intro j hj
    simp only [Function.comp_apply,prefixAt,earlier,dif_pos hj,lastPoint]
    rfl

#print axioms residualTests
#print axioms pairTest
#print axioms quadratics
#print axioms finalTests
end V2.Sound.IOP.Payment
