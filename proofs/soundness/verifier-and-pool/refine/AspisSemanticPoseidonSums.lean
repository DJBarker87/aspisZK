import AspisSemanticPoseidonBounds
import AspisSemanticHorner
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.state_only_poseidon
open scoped BigOperators

/-- Literal source limb order. -/
def stateLimbs (x : aspis_core.field.QM31) : Array U32 4#usize :=
  Array.make 4#usize [x.c0.a,x.c0.b,x.c1.a,x.c1.b]

theorem state_limbs_canonical (x : aspis_core.field.QM31) (hx : CanonQM31 x)
    (j : Fin (4#usize).val) : (arrayAt (stateLimbs x) j).val < 2147483647 := by
  have hj : j.val < 4 := by have := j.isLt; scalar_tac
  generalize hk : j.val = k at *
  interval_cases k <;> simp only [stateLimbs,arrayAt,Array.make,hk,List.getElem_cons_zero,
    List.getElem_cons_succ] <;> first | exact hx.1.1 | exact hx.1.2 | exact hx.2.1 | exact hx.2.2

/-- Every bounded source array update has its literal pointwise semantics. -/
theorem state_array_update {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (x : α) (hi : i.val < n.val) :
    ∃ b, Array.update a i x = .ok b ∧
      ∀ j, arrayAt b j = if j.val = i.val then x else arrayAt a j := by
  have hl : i.val < a.val.length := by have := a.property; omega
  refine ⟨a.set i x, ?_, ?_⟩
  · simp [Array.update,Array.getElem?_Usize_eq,List.getElem?_eq_getElem hl,Aeneas.Std.Array.set]
  · intro j; simp [arrayAt,List.getElem_set,eq_comm]

/-- The limb-loop increment is exact on either supported Usize width. -/
theorem state_small_increment (i : Usize) (hi : i.val < 16) :
    (Usize.wrapping_add i 1#usize).val = i.val+1 := by
  have hw : 16 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 16 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [Usize.wrapping_add_val_eq]
  simpa only [show (1#usize).val = 1 from by scalar_tac] using
    Nat.mod_eq_of_lt (by omega : i.val+1 < UScalar.size UScalarTy.Usize)

/-- The whole inner loop adds each not-yet-visited limb once, preserving exact
natural values rather than a modular sum. -/
theorem state_internal_limb_loop (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (i : Usize)
    (ha : ∀ j, (arrayAt a j).val +
      (if i.val ≤ j.val then (arrayAt xs j).val else 0) ≤ 16*2147483646) :
    ∃ b, internal_linear_lazy_loop0_loop0 a xs i = .ok b ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val +
        if i.val ≤ j.val then (arrayAt xs j).val else 0) := by
  by_cases hi : i.val < 4
  · let j : Fin (4#usize).val := ⟨i.val,by scalar_tac⟩
    let v := U64.wrapping_add (arrayAt a j) (core.convert.num.FromU64U32.from (arrayAt xs j))
    have hb := ha j
    simp only [show i.val ≤ j.val from by rfl,ite_true] at hb
    have ev : v.val = (arrayAt a j).val + (arrayAt xs j).val := by
      dsimp only [v]
      rw [U64.wrapping_add_val_eq,UScalar.size_def,core.convert.num.FromU64U32.from_val_eq]
      exact Nat.mod_eq_of_lt (by change _ < 18446744073709551616; omega)
    obtain ⟨a',hu,eu⟩ := state_array_update a i v (by scalar_tac)
    dsimp only [v,j] at hu
    have inc := state_small_increment i (by omega)
    have he (k : Fin (4#usize).val) :
        (arrayAt a' k).val + (if (Usize.wrapping_add i 1#usize).val ≤ k.val then
          (arrayAt xs k).val else 0) = (arrayAt a k).val +
          (if i.val ≤ k.val then (arrayAt xs k).val else 0) := by
      rw [eu,inc]
      split_ifs with h0 h1 h2 h3 h4 <;> try omega
      · have hkj : k=j := Fin.ext h0
        subst k; simpa only [Nat.add_zero] using ev
    obtain ⟨b,hb',eb⟩ := state_internal_limb_loop a' xs (Usize.wrapping_add i 1#usize)
      (fun k => by rw [he]; exact ha k)
    refine ⟨b,?_,fun k => (eb k).trans (he k)⟩
    unfold internal_linear_lazy_loop0_loop0
    rw [loop.eq_1]
    have hbody : internal_linear_lazy_loop0_loop0.body xs a i =
        .ok (.cont (a',Usize.wrapping_add i 1#usize)) := by
      simp only [internal_linear_lazy_loop0_loop0.body,
        show i < 4#usize from hi,if_true,array_index_at xs i (by scalar_tac),
        array_index_at a i (by scalar_tac),lift,bind_ok,hu]
    simp only [uncurry,hbody,bind_ok]
    exact hb'
  · refine ⟨a,?_,?_⟩
    · unfold internal_linear_lazy_loop0_loop0; rw [loop.eq_1]
      simp only [uncurry,internal_linear_lazy_loop0_loop0.body,
        show ¬i < 4#usize from hi,if_false,bind_ok]
    · intro j
      have hj : j.val < 4 := by have := j.isLt; scalar_tac
      simp only [if_neg (by omega : ¬i.val ≤ j.val),Nat.add_zero]
termination_by 4-i.val
decreasing_by have := state_small_increment i (by omega); omega

/-- Total natural-limb view; only the in-bounds branch is read by the loop. -/
def stateNat (a : Array aspis_core.field.QM31 16#usize) (k : Nat)
    (j : Fin (4#usize).val) : Nat :=
  if hk : k < 16 then
    (arrayAt (stateLimbs (arrayAt a ⟨k,by scalar_tac⟩)) j).val else 0

/-- Complete ordered nonzero-lane accumulation, with an arbitrary bounded
prefix accumulator. All source wrapping-add facts are proved internally. -/
theorem state_internal_sum_loop (state : Array aspis_core.field.QM31 16#usize)
    (a : Array U64 4#usize) (i : Usize) (hi : 1 ≤ i.val) (hb : i.val ≤ 16)
    (hc : ∀ k, CanonQM31 (arrayAt state k))
    (ha : ∀ j, (arrayAt a j).val ≤ (i.val-1)*2147483646) :
    ∃ b, internal_linear_lazy_loop0 state a i = .ok b ∧
      (∀ j, (arrayAt b j).val ≤ 15*2147483646) ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val +
        ∑ k ∈ Finset.Ico i.val 16, stateNat state k j) := by
  by_cases hlt : i.val < 16
  · let k : Fin (16#usize).val := ⟨i.val,by scalar_tac⟩
    obtain ⟨a',hs,es⟩ := state_internal_limb_loop a (stateLimbs (arrayAt state k)) 0#usize
      (by
        intro j
        have h0 := ha j
        have hx := state_limbs_canonical (arrayAt state k) (hc k) j
        simp only [show (0#usize).val=0 from by scalar_tac,Nat.zero_le,if_true]
        have hm : (i.val-1)*2147483646 ≤ 15*2147483646 := Nat.mul_le_mul_right _ (by omega)
        omega)
    have ei (j) : (arrayAt a' j).val = (arrayAt a j).val +
        stateNat state i.val j := by
      simpa only [show (0#usize).val=0 from by scalar_tac,Nat.zero_le,if_true,
        stateNat,dif_pos hlt] using es j
    dsimp only [stateLimbs,k] at hs
    have inc := state_small_increment i hlt
    obtain ⟨b,hloop,cb,eb⟩ := state_internal_sum_loop state a' (Usize.wrapping_add i 1#usize)
      (by omega) (by omega) hc (by
        intro j
        rw [inc,ei,stateNat,dif_pos hlt]
        have hx := state_limbs_canonical (arrayAt state k) (hc k) j
        have ha' := ha j
        dsimp only [k] at hx
        omega)
    refine ⟨b,?_,cb,?_⟩
    · unfold internal_linear_lazy_loop0
      rw [loop.eq_1]
      have hbody : internal_linear_lazy_loop0.body state a i =
          .ok (.cont (a',Usize.wrapping_add i 1#usize)) := by
        simp only [internal_linear_lazy_loop0.body,aspis_statement.poseidon2.POSEIDON2_WIDTH,
          show i < 16#usize from hlt,if_true,array_index_at state i (by scalar_tac),
          extension_limbs,hs,lift,bind_ok]
      simp only [uncurry,hbody,bind_ok]
      exact hloop
    · intro j
      rw [eb,ei,inc,Nat.add_assoc]
      congr 1
      exact (Finset.sum_eq_sum_Ico_succ_bot hlt (stateNat state · j)).symm
  · have he : i.val=16 := by omega
    refine ⟨a,?_,?_,?_⟩
    · unfold internal_linear_lazy_loop0; rw [loop.eq_1]
      simp only [uncurry,internal_linear_lazy_loop0.body,aspis_statement.poseidon2.POSEIDON2_WIDTH,
        show ¬i < 16#usize from hlt,if_false,bind_ok]
    · intro j; simpa only [he] using ha j
    · intro j; simp only [he,Finset.Ico_self,Finset.sum_empty,Nat.add_zero]
termination_by 16-i.val
decreasing_by have := state_small_increment i hlt; omega

#print axioms state_limbs_canonical
#print axioms state_array_update
#print axioms state_small_increment
#print axioms state_internal_limb_loop
#print axioms state_internal_sum_loop
end AspisRefine.Semantic
