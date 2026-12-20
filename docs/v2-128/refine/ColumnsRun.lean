import HornerReads
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

variable {data ood : Slice U8} {values : alloc.vec.Vec Quintic} {b : Multiplier}

theorem column_body (decoded : Decoded data 120 values) (good : wordsOK (bytes ood.val) 1800)
    (h : built b) (out : Columns) (j : Usize) (lt : j.val < 30)
    (pre : ColumnsOK (bytes data.val) (bytes ood.val) (absF b.value) out j.val) :
    ∃ u, batch_parts_and_horner_g_commuted_loop0.body (alloc.vec.Vec.deref values) ood b out j =
      Result.ok (.cont (u,inc j)) ∧
      ColumnsOK (bytes data.val) (bytes ood.val) (absF b.value) u (j.val+1) := by
  obtain ⟨a0,e0,c0,r0⟩ := endpoint_read good (Usize.wrapping_add 60#usize j)
    (by rw [col_offset _ _ (by decide) lt,UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨a1,e1,c1,r1⟩ := endpoint_read good (Usize.wrapping_add 30#usize j)
    (by rw [col_offset _ _ (by decide) lt,UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨a2,e2,c2,r2⟩ := endpoint_read good j (by omega)
  obtain ⟨a3,e3,c3,r3⟩ := vector_read decoded (Usize.wrapping_add 90#usize j)
    (by rw [col_offset _ _ (by decide) lt,UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨a4,e4,c4,r4⟩ := vector_read decoded (Usize.wrapping_add 60#usize j)
    (by rw [col_offset _ _ (by decide) lt,UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨a5,e5,c5,r5⟩ := vector_read decoded (Usize.wrapping_add 30#usize j)
    (by rw [col_offset _ _ (by decide) lt,UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨a6,e6,c6,r6⟩ := vector_read decoded j (by omega)
  obtain ⟨x1,v1,h1,f1⟩ := prepared_mul_add b _ _ h c0 c1
  obtain ⟨x2,v2,h2,f2⟩ := prepared_mul_add b _ _ h h1 c2
  obtain ⟨x3,v3,h3,f3⟩ := prepared_mul_add b _ _ h h2 c3
  obtain ⟨x4,v4,h4,f4⟩ := prepared_mul_add b _ _ h h3 c4
  obtain ⟨x5,v5,h5,f5⟩ := prepared_mul_add b _ _ h h4 c5
  obtain ⟨x6,v6,h6,f6⟩ := prepared_mul_add b _ _ h h5 c6
  have eq : absF x6 = columnValue (bytes data.val) (bytes ood.val) (absF b.value) j.val := by
    rw [f6,f5,f4,f3,f2,f1,r0,r1,r2,r3,r4,r5,r6,columnValue]
    simp only [col_offset 30#usize j (by decide) lt,col_offset 60#usize j (by decide) lt,
      col_offset 90#usize j (by decide) lt,UScalar.ofNatCore_val_eq]
  obtain ⟨u,eu,cu⟩ := column_next pre lt h6 eq
  refine ⟨u,?_,cu⟩
  simp only [batch_parts_and_horner_g_commuted_loop0.body,COLS,show j < 30#usize from lt,
    ↓reduceIte,wrapping_product 2#usize 30#usize 60#usize rfl,
    wrapping_product 3#usize 30#usize 90#usize rfl,bind_lift,bind_ok,
    e0,e1,e2,e3,e4,e5,e6,v1,v2,v3,v4,v5,v6,eu,inc]

theorem columns_run (decoded : Decoded data 120 values) (good : wordsOK (bytes ood.val) 1800)
    (h : built b) (out : Columns) (j : Usize) (le : j.val ≤ 30)
    (pre : ColumnsOK (bytes data.val) (bytes ood.val) (absF b.value) out j.val) :
    ∃ u, batch_parts_and_horner_g_commuted_loop0 (alloc.vec.Vec.deref values) ood b out j =
      Result.ok u ∧ ColumnsOK (bytes data.val) (bytes ood.val) (absF b.value) u 30 := by
  generalize e : 30-j.val = n
  induction n generalizing out j with
  | zero =>
    have stop : j.val = 30 := by omega
    refine ⟨out,?_,stop ▸ pre⟩
    rw [batch_parts_and_horner_g_commuted_loop0,loop]
    simp only [batch_parts_and_horner_g_commuted_loop0.body,COLS,
      show ¬j < 30#usize from Nat.not_lt.mpr stop.ge,↓reduceIte,bind_ok]
  | succ n ih =>
    have lt : j.val < 30 := by omega
    obtain ⟨u,eu,cu⟩ := column_body decoded good h out j lt pre
    have next : (inc j).val = j.val+1 := next_val j 30#usize lt
    obtain ⟨v,ev,cv⟩ := ih u (inc j) (by omega) (by rw [next]; exact cu) (by omega)
    refine ⟨v,?_,cv⟩
    rw [batch_parts_and_horner_g_commuted_loop0,loop]
    simp only [eu,bind_ok]
    exact ev

#print axioms column_body
#print axioms columns_run
end
end V2.Refine
