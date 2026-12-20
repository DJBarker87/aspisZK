import P6.CopyList
import P7.Quadratic

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

variable {K I : Type} [Field K] [Nonempty I]
def selectRow (v : I → Col → K) :=
  if h : ∃ i, ∃ j, v i j ≠ 0 then h.choose else Classical.arbitrary I

def selectSlope (r : Col → K) :=
  if h : ∃ j : Fin 29, r j.succ ≠ 0 then h.choose else 0

def slice (r : Col → K) : Direction K :=
  let j := selectSlope r
  ⟨j,fun g _ =>
    ⟨C (direction (fun _ => r) j g 0 ((0,0),0)) + C (r j.succ) * X, Cube.linear _ _⟩⟩

theorem testDirection (a : Batch K) (g : Coeff K) (v : I → Col → K)
    (k : Fin 2 × Fin 469) (h : a.checks k = slice (v (selectRow v))) :
    DirectionTest a g v := by
  intro ne
  let r := v (selectRow v)
  let j := selectSlope r
  have slope : r j.succ ≠ 0 ∨ ∀ l : Fin 29, r l.succ = 0 := by
    unfold j selectSlope
    split
    · rename_i e
      exact .inl e.choose_spec
    · rename_i e
      push Not at e
      exact .inr e
  have line := congrFun (along (fun _ => r) j g) (((0,0),0) : Circle)
  rw [mix,Fin.sum_univ_two] at line
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul] at line
  have eq : direction (fun _ => r) j (rest j g) 0 ((0,0),0) =
      batch g r - g j * r j.succ := by
    apply eq_sub_of_add_eq
    simpa only [direction,if_true,one_ne_zero,if_false] using line
  refine ⟨selectRow v,by rw [selectRow,dif_pos ne]; exact ne.choose_spec,k,?_⟩
  rw [h]
  refine ⟨slope,0,?_⟩
  exact congrArg (fun x => C x + C (r j.succ) * X) eq

variable (D : Geometry M F G) (C₀ : Codes D) (T : Messages M F G)
include C₀ in
theorem candidates :
    ∃ f : Fin 469 → Tuple F, ∀ v, listed D T v → ∃ j, f j = v := by
  obtain ⟨l,eq,cap⟩ := caps Parameters.circle
    (by simp [Circle,Line₁,Line₂]) _ (D.b.injective.comp (distinctNodes D C₀)) (word D T)
  apply cover
  refine ⟨l,fun v => ?_,cap⟩
  change v ∈ (↑l : Set _) ↔ _
  rw [eq,matches_iff]
  rfl

variable (A : Air F G)
local notation "m" => Record.excluded
variable (w : Coins D m)

def tests (f : Fin 469 → Tuple F) : Batch G :=
  ⟨fun _ _ _ _ => 0,fun k =>
    if k.1 = 0 then slice (parityVec D (f k.2) (selectRow (parityVec D (f k.2))))
    else
      let v := discrepancy D A m T w (f k.2)
      slice (v (selectRow v))⟩

theorem directions (v : Tuple F) (hv : listed D T v) :
    let a := tests D T A w (candidates D C₀ T).choose
    DirectionTest a (γ D m w) (parityVec D v) ∧
    DirectionTest a (γ D m w) (discrepancy D A m T w v) := by
  obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v hv
  exact ⟨testDirection _ _ _ (0,j) rfl,testDirection _ _ _ (1,j) rfl⟩

theorem productBound {J : Type} [Fintype J] (u v : Block J K) :
    (productPoly u v).natDegree ≤ 6 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 7) (by decide) _)

def kappaTests (f : Fin 469 → Tuple F) : Polys G 469 7 :=
  fun j => ⟨claimPoly D m T w - truePoly D A m w (f j), natDegree_sub_le _ _ |>.trans
    (max_le (Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 8) (by decide) _))
      (Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 8) (by decide) _)))⟩

set_option maxRecDepth 2048 in
def firstTests (f : Fin 469 → Tuple F) : Fold Line₁ G :=
  ⟨U D m T w,fun j => ⟨firstError D A m T w (f j),
    natDegree_sub_le _ _ |>.trans (max_le T.first.property (productBound (J := Mid) (primal D m w (f j)) (weights D A m w)))⟩⟩

def secondTests (f : Fin 469 → Tuple F) : Fold Line₂ G :=
  ⟨Vchan D T,fun j => ⟨secondError D A m T w (f j),
    natDegree_sub_le _ _ |>.trans (max_le T.second.property (productBound (J := Tail) _ _))⟩⟩

set_option maxRecDepth 2048 in
theorem recordedErrors (v : Tuple F) (hv : listed D T v) :
    let f := (candidates D C₀ T).choose
    Recorded (kappaTests D T A w f) (claimPoly D m T w - truePoly D A m w v) ∧
    Recorded (firstTests D T A w f).discrepancy (firstError D A m T w v) ∧
    Recorded (secondTests D T A w f).discrepancy (secondError D A m T w v) := by
  obtain ⟨j,rfl⟩ := (candidates D C₀ T).choose_spec v hv
  exact ⟨⟨j,rfl⟩,⟨j,rfl⟩,⟨j,rfl⟩⟩

#print axioms testDirection
#print axioms candidates
#print axioms directions
#print axioms productBound
#print axioms recordedErrors
end V2.Sound.IOP.Payment
