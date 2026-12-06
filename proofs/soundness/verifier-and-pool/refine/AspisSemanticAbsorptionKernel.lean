import AspisSemanticPoseidonGroups
import AspisPreparedInvariantRefine
import R0P.Schedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- One actual optimized absorption closure, with arithmetic representation domains explicit. -/
theorem absorption_cell_refines (opened : Array aspis_core.field.QM31 16#usize)
    (x0 x1 x2 : aspis_core.field.QM31) (p0 p1 p2 : aspis_core.field.PreparedQm31Multiplier)
    (hp0 : PreparedInv p0 x0) (hp1 : PreparedInv p1 x1) (hp2 : PreparedInv p2 x2)
    (hc : ∀ j, CanonQM31 (arrayAt opened j)) (i : Usize) (hi : i.val<16) :
    ∃ out, absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (Array.make 3#usize [p0,p1,p2],opened) i = .ok (out,(Array.make 3#usize [p0,p1,p2],opened)) ∧
      CanonQM31 out ∧ absQM31 out =
        (if i.val<2 then absQM31 x0 else if i.val<8 then absQM31 x1 else absQM31 x2) *
          absQM31 (arrayAt opened ⟨i.val,by scalar_tac⟩) := by
  let j : Fin (16#usize).val := ⟨i.val,by scalar_tac⟩
  have third : Array.index_usize (Array.make 3#usize [p0,p1,p2]) 2#usize = .ok p2 := by
    simp [Array.index_usize]
  by_cases h2 : i.val<2
  · obtain ⟨out,ho,co,eo⟩ := prepared_mul_invariant_refines p0 x0 (arrayAt opened j) hp0 (hc j)
    dsimp only [j] at ho
    refine ⟨out,?_,co,?_⟩
    · simp only [absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
        aspis_statement.poseidon2.RATE,uncurry,
        show i<2#usize from h2,ite_true,
        array_three_first,array_three_second,third,array_index_at opened i (by scalar_tac),ho,bind_ok]
    · simpa only [if_pos h2] using eo
  · by_cases h8 : i.val<8
    · obtain ⟨out,ho,co,eo⟩ := prepared_mul_invariant_refines p1 x1 (arrayAt opened j) hp1 (hc j)
      dsimp only [j] at ho
      refine ⟨out,?_,co,?_⟩
      · simp only [absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
          aspis_statement.poseidon2.RATE,uncurry,
          show ¬i<2#usize from h2,ite_false,
          show i<8#usize from h8,ite_true,
          array_three_first,array_three_second,third,array_index_at opened i (by scalar_tac),ho,bind_ok]
      · simpa only [if_neg h2,if_pos h8] using eo
    · obtain ⟨out,ho,co,eo⟩ := prepared_mul_invariant_refines p2 x2 (arrayAt opened j) hp2 (hc j)
      dsimp only [j] at ho
      refine ⟨out,?_,co,?_⟩
      · simp only [absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
          aspis_statement.poseidon2.RATE,uncurry,
          show ¬i<2#usize from h2,ite_false,
          show ¬i<8#usize from h8,ite_false,
          array_three_first,array_three_second,third,array_index_at opened i (by scalar_tac),ho,bind_ok]
      · simpa only [if_neg h2,if_neg h8] using eo

private theorem absorption_result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The complete optimized absorption kernel equals the unchanged literal model. -/
theorem absorption_factored_refines (low fixed two eight nodes : aspis_core.field.QM31)
    (opened : Array aspis_core.field.QM31 16#usize)
    (hl : CanonQM31 low) (hf : CanonQM31 fixed) (ht : CanonQM31 two)
    (he : CanonQM31 eight) (hn : CanonQM31 nodes)
    (hc : ∀ j, CanonQM31 (arrayAt opened j)) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      absorption_lanes_factored low fixed two eight nodes opened = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.scheduleAbsorptionLiteral (absQM31 low) (absQM31 fixed) (absQM31 two)
          (absQM31 eight) (absQM31 nodes) (fun k => absQM31 (arrayAt opened k)) j) := by
  obtain ⟨x0,h0,c0,e0⟩ := qm31_mul_refines low fixed hl hf
  obtain ⟨p0,hp0,cp0⟩ := prepared_new_invariant x0 c0
  obtain ⟨a1,ha1,ca1,ea1⟩ := qm31_add_refines fixed two hf ht
  obtain ⟨x1,h1,c1,e1⟩ := qm31_mul_refines low a1 hl ca1
  obtain ⟨p1,hp1,cp1⟩ := prepared_new_invariant x1 c1
  obtain ⟨a3,ha3,ca3,ea3⟩ := qm31_add_refines a1 eight ca1 he
  obtain ⟨a4,ha4,ca4,ea4⟩ := qm31_add_refines a3 nodes ca3 hn
  obtain ⟨x2,h2,c2,e2⟩ := qm31_mul_refines low a4 hl ca4
  obtain ⟨p2,hp2,cp2⟩ := prepared_new_invariant x2 c2
  let c := (Array.make 3#usize [p0,p1,p2],opened)
  have hs := core.array.from_fn.spec 16#usize
    absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 c
    (fun _ d => d=c)
    (fun k (r : aspis_core.field.QM31) => ∃ hk : k<16, CanonQM31 r ∧
      absQM31 r=(if k<2 then absQM31 x0 else if k<8 then absQM31 x1 else absQM31 x2) *
        absQM31 (arrayAt opened ⟨k,by scalar_tac⟩)) rfl
    (by
      intro i d hid hd
      subst d
      obtain ⟨r,hr,cr,er⟩ := absorption_cell_refines opened x0 x1 x2 p0 p1 p2 cp0 cp1 cp2 hc i hid
      dsimp only [c]
      simp only [hr,WP.spec_ok,WP.uncurry']
      exact ⟨⟨hid,cr,er⟩,True.intro⟩)
  obtain ⟨out,hout,eout⟩ := absorption_result_of_spec _ _ hs
  refine ⟨out,?_,?_,?_⟩
  · simp only [absorption_lanes_factored,h0,hp0,ha1,h1,hp1,ha3,ha4,h2,hp2,bind_ok]
    exact hout
  · intro j
    obtain ⟨hj,cj,ej⟩ := eout j.val (by have hlen : out.val.length=16 := out.property; have hbound : j.val<16 := j.isLt; omega)
    exact cj
  · intro j
    obtain ⟨hj,cj,ej⟩ := eout j.val (by have hlen : out.val.length=16 := out.property; have := j.isLt; omega)
    calc
      absQM31 (arrayAt out j) =
          (if j.val<2 then absQM31 x0 else if j.val<8 then absQM31 x1 else absQM31 x2) *
            absQM31 (arrayAt opened j) := ej
      _ = _ := by
        simp only [R0P.scheduleAbsorptionLiteral,e0,e1,e2,ea1,ea3,ea4]
        split_ifs <;> rfl

#print axioms absorption_cell_refines
#print axioms absorption_factored_refines
end AspisRefine.Semantic
