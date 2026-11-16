import AspisSemanticPoseidonCoordinates
import AspisM31InverseRefine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Nonzero diagonal update, using the existing model shift table. -/
noncomputable def stateDiagonal (full : Array U64 4#usize)
    (x : aspis_core.field.QM31) (lane : Fin (16#usize).val) : QM31Exact :=
  if h : lane.val=0 then absQM31 x else
  stateTower (fun j => ((arrayAt full j).val : M31Exact)) +
    absQM31 x * ((2^(R0P.poseidonInternalShifts ⟨lane.val-1,by have := lane.isLt; scalar_tac⟩) : Nat) : QM31Exact)

/-- One complete emitted nonzero-lane update, with all raw bounds proved. -/
theorem state_internal_diagonal_step (full : Array U64 4#usize)
    (state : Array aspis_core.field.QM31 16#usize) (s e : Usize)
    (hl : 1 ≤ s.val) (hs : s.val < e.val) (he : e.val ≤ 16)
    (hf : ∀ j, (arrayAt full j).val ≤ 16*2147483646)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ t b, t.val=s.val+1 ∧
      internal_linear_lazy_loop1.body full {start:=s,«end»:=e} state =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=s.val then
        stateDiagonal full (arrayAt state j) j else absQM31 (arrayAt state j)) := by
  obtain ⟨t,et,ht⟩ := usize_range_next_lt s e hs
  let k : Fin (16#usize).val := ⟨s.val,by scalar_tac⟩
  obtain ⟨raw,hr,er,br⟩ := state_internal_diagonal_array full
    (stateLimbs (arrayAt state k)) s hl (by omega) hf
    (state_limbs_canonical _ (hc k))
  obtain ⟨q,hq,cq,eq⟩ := state_raw_tower raw
  have eq' : absQM31 q = stateDiagonal full (arrayAt state k) k := by
    rw [eq]
    have en : stateTower (fun j => ((arrayAt raw j).val : M31Exact)) =
        stateTower (fun j => ((arrayAt full j).val : M31Exact) +
          ((arrayAt (stateLimbs (arrayAt state k)) j).val : M31Exact) *
            ((2^R0P.poseidonInternalShifts ⟨s.val-1,by omega⟩ : Nat) : M31Exact)) := by
      congr 1; funext j; rw [er,Nat.cast_add,Nat.cast_mul]
    rw [en,stateTower_add,stateTower_scale,stateTower_limbs]
    simp only [stateDiagonal,k,show ¬s.val=0 from by omega,_root_.dite_false]
  obtain ⟨b,hb,eb⟩ := state_array_update state s q (by scalar_tac)
  dsimp only [stateLimbs,k] at hr
  refine ⟨t,b,et,?_,?_,?_⟩
  · simp only [internal_linear_lazy_loop1.body,ht,bind_ok,uncurry,
      array_index_at state s (by scalar_tac),extension_limbs,hr,hq,hb]
  · intro j; rw [eb]; split_ifs; exact cq; exact hc j
  · intro j; rw [eb]; split_ifs with hj
    · have ej : j=k := Fin.ext hj
      subst j; exact eq'
    · rfl

/-- The complete emitted diagonal suffix loop, including exhausted ranges. -/
theorem state_internal_diagonal_loop (full : Array U64 4#usize)
    (state : Array aspis_core.field.QM31 16#usize) (s e : Usize)
    (hl : 1 ≤ s.val) (he : e.val ≤ 16)
    (hf : ∀ j, (arrayAt full j).val ≤ 16*2147483646)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ b, internal_linear_lazy_loop1 {start:=s,«end»:=e} state full = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val ≤ j.val ∧ j.val < e.val then
        stateDiagonal full (arrayAt state j) j else absQM31 (arrayAt state j)) := by
  by_cases hs : s.val < e.val
  · obtain ⟨t,a,et,ha,ca,ea⟩ := state_internal_diagonal_step full state s e hl hs he hf hc
    obtain ⟨b,hb,cb,eb⟩ := state_internal_diagonal_loop full a t e (by omega) he hf ca
    refine ⟨b,?_,cb,?_⟩
    · unfold internal_linear_lazy_loop1; rw [loop.eq_1]
      simp only [uncurry,ha,bind_ok]
      exact hb
    · intro j
      rw [eb]
      by_cases hj : j.val=s.val
      · have hjt : ¬(t.val ≤ j.val ∧ j.val < e.val) := by omega
        simp only [hjt,ite_false,ea,if_pos hj,if_pos (by omega : s.val ≤ j.val ∧ j.val < e.val)]
      · have hsame : absQM31 (arrayAt a j) = absQM31 (arrayAt state j) := by
          simp only [ea,if_neg hj]
        simp only [stateDiagonal,hsame]
        have hh : (t.val ≤ j.val ∧ j.val < e.val) ↔ (s.val ≤ j.val ∧ j.val < e.val) := by omega
        simp only [hh]
  · refine ⟨state,?_,hc,?_⟩
    · have hn := usize_range_next_ge s e (by omega)
      unfold internal_linear_lazy_loop1; rw [loop.eq_1]
      simp only [uncurry,internal_linear_lazy_loop1.body,hn,bind_ok]
    · intro j; simp only [if_neg (by omega : ¬(s.val ≤ j.val ∧ j.val < e.val))]
termination_by e.val-s.val
decreasing_by omega

#print axioms state_internal_diagonal_step
#print axioms state_internal_diagonal_loop
end AspisRefine.Semantic
