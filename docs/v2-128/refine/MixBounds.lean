import PackGroups
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

namespace Mixing

abbrev W := ℕ → U64
def evalW (w : W) := eval5 (w 0).val (w 1).val (w 2).val (w 3).val (w 4).val
def Good (w : W) (n : ℕ) (v : F) := (∀ k < 5, (w k).val ≤ n*2147483647) ∧ evalW w = v
def liftW (q : Quintic) : W := fun k => UScalar.cast .U64 (limb q k)
def addW (x y : W) : W := fun k => U64.wrapping_add (x k) (y k)
def twice (x : W) : W := fun k => U64.wrapping_mul 2#u64 (x k)

theorem replace {w u : W} {n v} (h : Good w n v) (e : ∀ k < 5, u k = w k) : Good u n v := by
  refine ⟨fun k hk => by rw [e k hk]; exact h.1 k hk,?_⟩
  rw [← h.2,evalW,evalW,e 0 (by decide),e 1 (by decide),e 2 (by decide),
    e 3 (by decide),e 4 (by decide)]

theorem lifted {q : Quintic} (h : CanonF q) : Good (liftW q) 1 (absF q) := by
  refine ⟨?_,?_⟩
  · intro k hk
    have a : CanonM31 (limb q k) := by
      obtain ⟨a,b,c,d,e⟩ := h
      interval_cases k <;> assumption
    exact (addend a).1
  · have e (x : U32) : (UScalar.cast .U64 x).val = x.val := core.convert.num.FromU64U32.from_val_eq x
    simp only [evalW,liftW,absF,absM31,e]

theorem added {x y : W} {m n u v} (a : Good x m u) (b : Good y n v) (lt : m+n ≤ 64) :
    Good (addW x y) (m+n) (u+v) := by
  have e (k : ℕ) (hk : k < 5) : (addW x y k).val = (x k).val + (y k).val :=
    u64_add_no_wrap _ _ (by have := a.1 k hk; have := b.1 k hk; omega)
  refine ⟨fun k hk => by rw [e _ hk,Nat.add_mul]; exact Nat.add_le_add (a.1 k hk) (b.1 k hk),?_⟩
  rw [← a.2,← b.2,evalW,e 0 (by decide),e 1 (by decide),e 2 (by decide),
    e 3 (by decide),e 4 (by decide)]
  simp only [Nat.cast_add,eval5_add,evalW]

theorem doubled {x : W} {u} (a : Good x 1 u) : Good (twice x) 2 (u+u) := by
  apply replace (added a a (by decide))
  intro i hi
  apply UScalar.val_eq_imp
  simp only [twice,addW,U64.wrapping_mul_val_eq,U64.wrapping_add_val_eq,
    UScalar.ofNatCore_val_eq,two_mul]

#print axioms replace
#print axioms lifted
#print axioms added
#print axioms doubled
end Mixing
end
end V2.Refine
