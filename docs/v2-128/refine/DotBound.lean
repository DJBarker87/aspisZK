import DotPush
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


abbrev productCap := 4611686009837453316
def DotValue (s : ScalarDot) (n : ℕ) (v : F) :=
  s.count.val = n ∧ (∀ i < 5, (limb s.sums i).val ≤ n * productCap) ∧ evalW (limb s.sums) = v
def dotInitial : ScalarDot := ⟨Array.repeat 5#usize 0#u64,0#usize⟩
def baseWeight (y : U32) := algebraMap M F (absM31 y)

theorem dot_zero : DotValue dotInitial 0 0 := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    interval_cases i <;> decide
  change eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0
  simp [eval5]

theorem dot_bound {s : ScalarDot} {n : ℕ} {v : F} (h : DotValue s n v) (lt : n < 4)
    {x : Quintic} {y : U32} (cx : CanonF x) (cy : CanonM31 y) :
    DotValue (dotNext s x y) (n+1) (v + absF x * baseWeight y) := by
  have val (i : ℕ) (hi : i < 5) :
      Fits (limb (dotNext s x y).sums i) ((n+1)*productCap)
        ((limb s.sums i).val + absM31 (limb x i)*absM31 y) := by
    have c : CanonM31 (limb x i) := by
      obtain ⟨a,b,c,d,e⟩ := cx
      interval_cases i <;> assumption
    have fit := sum_fit (show Fits (limb s.sums i) (n*productCap) (limb s.sums i).val from
      ⟨h.2.1 i hi,rfl⟩) (product_fit c cy) (by unfold productCap; omega)
    rw [Nat.succ_mul]
    have get (w : W) : limb (assemble w) i = w i := by interval_cases i <;> rfl
    simp only [dotNext,get]
    split
    · have f := fold_fit fit
      exact ⟨le_trans f.1 (by unfold productCap; omega),f.2⟩
    exact fit
  refine ⟨(next_val s.count 4#usize (show s.count.val < 4 by rw [h.1]; exact lt)).trans
    (by rw [h.1]),fun i hi => (val i hi).1,?_⟩
  rw [← h.2.2,evalW,(val 0 (by decide)).2,(val 1 (by decide)).2,
    (val 2 (by decide)).2,(val 3 (by decide)).2,(val 4 (by decide)).2,eval5_add]
  simp only [evalW,absF,eval5,baseWeight,map_mul]
  ring

#print axioms dot_zero
#print axioms dot_bound
end
end V2.Refine
