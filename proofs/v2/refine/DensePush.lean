import QuadRound
import DenseFinish
import PrepMultiply
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


def DenseValue (s : DenseDot) (n : ℕ) (v : F) :=
  (∀ i < 5, (limb s.sums i).val ≤ n*cap) ∧ evalW (limb s.sums) = v

theorem dense_initial :
    ∃ s, DenseDot.new = Result.ok s ∧ DenseValue s 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64⟩,rfl,?_,?_⟩
  · intro i hi
    interval_cases i <;> decide
  change eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0
  simp [eval5]

theorem dense_push {s : DenseDot} {n : ℕ} {v : F} (hs : DenseValue s n v)
    (room : (n+1)*cap < 18446744073709551616)
    {x y : Quintic} (cx : CanonF x) (cy : CanonF y) :
    ∃ t, DenseDot.push s x y = Result.ok t ∧ DenseValue t (n+1) (v+absF x*absF y) := by
  obtain ⟨r,er,raw⟩ := raw_product x y cx cy
  let w := addW (limb s.sums) (limb r)
  refine ⟨⟨assemble w⟩,?_,?_⟩
  · simp only [DenseDot.push,er,bind_lift,bind_ok,idx0,idx1,idx2,idx3,idx4,
      write_w _ 0#usize (by decide),write_w _ 1#usize (by decide),write_w _ 2#usize (by decide),
      write_w _ 3#usize (by decide),write_w _ 4#usize (by decide)]
    simp only [sum_untouched _ 0#usize _ 1 (by decide),
      sum_untouched _ 0#usize _ 2 (by decide),
      sum_untouched _ 0#usize _ 3 (by decide),
      sum_untouched _ 0#usize _ 4 (by decide),
      sum_untouched _ 1#usize _ 2 (by decide),
      sum_untouched _ 1#usize _ 3 (by decide),
      sum_untouched _ 1#usize _ 4 (by decide),
      sum_untouched _ 2#usize _ 3 (by decide),
      sum_untouched _ 2#usize _ 4 (by decide),
      sum_untouched _ 3#usize _ 4 (by decide),sum_store]
    rfl
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,val⟩ := raw
  have fits {i : ℕ} {z : M} (hi : i < 5) (h : Fits (limb r i) cap z) :
      Fits (limb (assemble w) i) ((n+1)*cap) ((limb s.sums i).val+z) := by
    rw [Nat.succ_mul] at room ⊢
    rw [show limb (assemble w) i = w i by interval_cases i <;> rfl]
    exact sum_fit ⟨hs.1 i hi,rfl⟩ h room
  have e0 := fits (by decide) ha
  have e1 := fits (by decide) hb
  have e2 := fits (by decide) hc
  have e3 := fits (by decide) hd
  have e4 := fits (by decide) he
  refine ⟨?_,?_⟩
  · intro i hi
    interval_cases i <;> first | exact e0.1 | exact e1.1 | exact e2.1 | exact e3.1 | exact e4.1
  · change evalW (limb (assemble w)) = _
    rw [evalW,e0.2,e1.2,e2.2,e3.2,e4.2,eval5_add,val,← hs.2]
    rfl

#print axioms dense_initial
#print axioms dense_push
end
end V2.Refine
