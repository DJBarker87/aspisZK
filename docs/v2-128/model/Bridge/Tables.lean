import model.Bridge.Total
import model.Bridge.Copy

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

section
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
    simp only [Function.comp_apply,prefixAt,earlier,dite_eq_left hj,lastPoint]
    rfl

end

section
variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

variable (bits : Bits ≃ Row) (layout : (Fin 27 → Row → E) → Links3 E)

/-- The remaining premises concern the bounded polynomial tables and
the equations for the public functionals, partial sums and copy helpers. -/
structure Tables3 : Prop where
  final : FinalTests D A m T w p
  parity : ∀ v, listed D T v → DirectionTest (msg D m w p .affineBatch) (γ D m w) (parityVec D v)
  values : ∀ v, listed D T v → InCode D v →
    DirectionTest (msg D m w p .affineBatch) (γ D m w) (discrepancy D A m T w v)
  kappa : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .kappa : Polys K 469 7) (claimPoly D m T w - truePoly D A m w v)
  first : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₀ : Fold Line₁ K).discrepancy (firstError D A m T w v)
  second : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₁ : Fold Line₂ K).discrepancy (secondError D A m T w v)
  endpoint : ∀ v, listed D T v → InCode D v → EndpointLaw D A m w v
  semantic : ∀ v, listed D T v → InCode D v → SemanticTests D A m T w p bits v
  copy : CopyTests3 D A m T w p layout

end

variable (D : Geometry M F G) (s : Statement) (C₀ : Codes D)
  (T : Messages M F G) (bits : Bits ≃ Row)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "A" => completeAir s D
local notation "f" => Classical.choose (candidates D C₀ T)

/-- Register a fixed transcript against all possible verifier coins. The
oracle components are overwritten by IOP.register. -/
def fixedStrategy (truth : Truth D) : Strategy S
  | .copy => fun _ => copies s D C₀ T.base
  | .theta => fun h j => singleTest (rowPoly D A m (extend D .theta h) (f j))
      (fun _ => Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 33) (by decide) _))
  | .equality => fun h i r j => singleTest
      (erasePoly r (table D A m (extend D .equality h) bits (f j)) i) (fun _ => Cube.linear _ _)
  | .mu => fun h j => ⟨helperPoly D A m (extend D .mu h) bits (f j),
      Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 5) (by decide) _)⟩
  | .eta => fun h j => ⟨totalError D A m T (extend D .eta h) bits (f j), Cube.linear _ _⟩
  | .masked => fun h => (⟨fun i _ => T.semantic i,truth h⟩ : Rounds F)
  | .ood => fun _ => (circle_candidates _ (D.b.injective.comp (distinctNodes D C₀)) (word D T)).choose
  | .affineBatch => fun h => tests D T A (extend D .affineBatch h) f
  | .kappa => fun h => kappaTests D T A (extend D .kappa h) f
  | .fold₀ => fun h => firstTests D T A (extend D .fold₀ h) f
  | .fold₁ => fun h => secondTests D T A (extend D .fold₁ h) f
  | .queries => fun h => support D m T (extend D .queries h)
  | .residual => fun h => residualTests D T (extend D .residual h)
  | .finalBatch => fun h => pairTest D s T (extend D .finalBatch h)
  | .finalRounds => fun h => quadratics D s T (extend D .finalRounds h)

variable (truth : Truth D) (w : Coins D m)
local notation "P" => fixedStrategy D s C₀ T bits truth

set_option maxRecDepth 4096 in
theorem firstTable (j : Fin 469) :
    ((msg D m w P .fold₀ : Fold Line₁ G).discrepancy j).val =
    firstError D A m T w (f j) := by
  change firstError D A m T (extend D .fold₀ (before S .fold₀ w)) (f j) = _
  unfold firstError
  apply congrArg (T.first.val - ·)
  congr 1

set_option maxRecDepth 2048 in
theorem tables
    (semanticChain : ∀ v, listed D T v → InCode D v → ∃ j,
      Chain (fun i => (truth (before S .masked w) i j (prefixAt i (w .masked))).val)
        (w .masked) (trueTotal D A m w bits v) (terminal D A m w (trueAnswers D A m w v))) :
    Tables3 D A m T w P bits (links s) := by
  refine ⟨finalTests D s T w P rfl rfl rfl,?_,?_,?_,?_,?_,fun _ _ => endpoint s D w,?_,
    copyTests s D A w C₀ T P rfl⟩
  · exact fun v h => (directions D C₀ T A w v h).1
  · exact fun v h _ => (directions D C₀ T A w v h).2
  · intro v h _
    obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v h
    exact ⟨j,rfl⟩
  · intro v h _
    obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v h
    exact ⟨j,firstTable D s C₀ T bits truth w j⟩
  · intro v h _
    obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v h
    exact ⟨j,rfl⟩
  · intro v hv code
    obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v hv
    refine ⟨selectedTest _ (fun _ => Nat.le_of_lt_succ
      (ofFn_natDegree_lt (n := 33) (by decide) _)) _ j rfl,?_,⟨j,rfl⟩,⟨j,rfl⟩,
      fun _ => rfl,semanticChain _ hv code⟩
    intro i
    rw [← erasePrefix _ (w .equality) i]
    exact selectedTest _ (fun _ => Cube.linear _ _) _ j rfl

#print axioms tables
end V2.Sound.IOP.Payment.Pin3
