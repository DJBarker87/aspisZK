import I3DotWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem array_update_u64_value (before after : Array U64 4#usize) (idx : Usize) (v : U64)
    (hi : idx.val<4) (success : Array.update before idx v=ok after) (j : Nat) :
    after[j]!.val=if j=idx.val then v.val else before[j]!.val := by
  by_cases he : j=idx.val
  · rw [ite_eq_left he,he,I2.update_read_written before after idx v
      (by simpa only [Array.length,Array.property,show (4#usize).val=4 from rfl] using hi) success]
  · rw [ite_eq_right he,I2.update_read_frame before after idx v j (Ne.symm he) success]

theorem dot_raw4_updates (b b1 b2 b3 out : Array U64 4#usize)
    (q : aspis_core.field.QM31) (m : U32) (x0 x1 x2 x3 : U64) (n : Nat)
    (cq : CanonQM31 q) (cm : CanonM31 m) (hn : n≤3)
    (hb : ∀ l : Fin 4, b[l.val]!.val≤n*(P-1)^2)
    (r0 : Array.index_usize b 0#usize=ok x0)
    (u0 : Array.update b 0#usize (U64.wrapping_add x0 (U64.wrapping_mul (core.convert.num.FromU64U32.from q.c0.a) (core.convert.num.FromU64U32.from m)))=ok b1)
    (r1 : Array.index_usize b1 1#usize=ok x1)
    (u1 : Array.update b1 1#usize (U64.wrapping_add x1 (U64.wrapping_mul (core.convert.num.FromU64U32.from q.c0.b) (core.convert.num.FromU64U32.from m)))=ok b2)
    (r2 : Array.index_usize b2 2#usize=ok x2)
    (u2 : Array.update b2 2#usize (U64.wrapping_add x2 (U64.wrapping_mul (core.convert.num.FromU64U32.from q.c1.a) (core.convert.num.FromU64U32.from m)))=ok b3)
    (r3 : Array.index_usize b3 3#usize=ok x3)
    (u3 : Array.update b3 3#usize (U64.wrapping_add x3 (U64.wrapping_mul (core.convert.num.FromU64U32.from q.c1.b) (core.convert.num.FromU64U32.from m)))=ok out) :
    ∀ l : Fin 4, out[l.val]!.val=b[l.val]!.val+(limbWord q l.val).val*m.val := by
  have e0 : x0=b[0]! := by simpa using I2.index_read b 0#usize x0 r0
  have e1 : x1=b[1]! := by
    have ex : x1=b1[1]! := by simpa using I2.index_read b1 1#usize x1 r1
    rw [ex,I2.update_read_frame b b1 0#usize _ 1 (by decide) u0]
  have e2 : x2=b[2]! := by
    have ex : x2=b2[2]! := by simpa using I2.index_read b2 2#usize x2 r2
    rw [ex,I2.update_read_frame b1 b2 1#usize _ 2 (by decide) u1,
      I2.update_read_frame b b1 0#usize _ 2 (by decide) u0]
  have e3 : x3=b[3]! := by
    have ex : x3=b3[3]! := by simpa using I2.index_read b3 3#usize x3 r3
    rw [ex,I2.update_read_frame b2 b3 2#usize _ 3 (by decide) u2,
      I2.update_read_frame b1 b2 1#usize _ 3 (by decide) u1,
      I2.update_read_frame b b1 0#usize _ 3 (by decide) u0]
  have hs0 := (dot_word_accumulate x0 q.c0.a m n cq.1.1 cm hn (by rw [e0]; exact hb 0)).1
  have hs1 := (dot_word_accumulate x1 q.c0.b m n cq.1.2 cm hn (by rw [e1]; exact hb 1)).1
  have hs2 := (dot_word_accumulate x2 q.c1.a m n cq.2.1 cm hn (by rw [e2]; exact hb 2)).1
  have hs3 := (dot_word_accumulate x3 q.c1.b m n cq.2.2 cm hn (by rw [e3]; exact hb 3)).1
  intro l
  rw [array_update_u64_value b3 out 3#usize _ (by decide) u3,
    array_update_u64_value b2 b3 2#usize _ (by decide) u2,
    array_update_u64_value b1 b2 1#usize _ (by decide) u1,
    array_update_u64_value b b1 0#usize _ (by decide) u0]
  fin_cases l
  all_goals norm_num only [limbWord]
  · rw [hs0,e0]
    rfl
  · rw [hs1,e1]
    rfl
  · rw [hs2,e2]
    rfl
  · rw [hs3,e3]
    rfl

#print axioms dot_raw4_updates
end I3
