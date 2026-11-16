import AspisSemanticOccupancyLoop
import R0P.Occupancy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The actual factored occupancy kernel agrees with the unchanged literal
model without assuming an inverse equation or Booleanity of any opening. -/
theorem occupancy_factored_refines (input output : aspis_core.field.QM31)
    (expected : aspis_core.field.M31) (opened : Array aspis_core.field.QM31 16#usize)
    (hi : CanonQM31 input) (ho : CanonQM31 output) (he : CanonM31 expected)
    (hc : ∀ j, CanonQM31 (arrayAt opened j)) :
    ∃ out : Array aspis_core.field.QM31 12#usize,
      occupancy_lanes_factored input output expected opened = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      List.ofFn (fun j : Fin 12 => absQM31 (arrayAt out j)) =
        R0P.occupancyLanesLiteral (absQM31 input) (absQM31 output)
          ((⟨⟨absM31 expected,0⟩,0⟩ : QM31Exact))
          (fun j => absQM31 (arrayAt opened j)) := by
  have v0 : (0#usize).val=0 := by scalar_tac
  have v1 : (1#usize).val=1 := by scalar_tac
  have v2 : (2#usize).val=2 := by scalar_tac
  have v3 : (3#usize).val=3 := by scalar_tac
  have v8 : (8#usize).val=8 := by scalar_tac
  have v9 : (9#usize).val=9 := by scalar_tac
  have v10 : (10#usize).val=10 := by scalar_tac
  have v11 : (11#usize).val=11 := by scalar_tac
  have v12 : (12#usize).val=12 := by scalar_tac
  have v16 : (16#usize).val=16 := by scalar_tac
  have ix0 := array_index_at opened 0#usize (by scalar_tac)
  simp only [v0] at ix0
  have ix1 := array_index_at opened 1#usize (by scalar_tac)
  simp only [v1] at ix1
  have ix9 := array_index_at opened 9#usize (by scalar_tac)
  simp only [v9] at ix9
  have ix10 := array_index_at opened 10#usize (by scalar_tac)
  simp only [v10] at ix10
  let occupied := arrayAt opened ⟨0,by scalar_tac⟩
  let inverse := arrayAt opened ⟨1,by scalar_tac⟩
  have co : CanonQM31 occupied := hc _
  have ci : CanonQM31 inverse := hc _
  obtain ⟨one_minus,hm,cm,em⟩ := qm31_sub_refines aspis_core.field.QM31.ONE occupied qm31_one_canon co
  obtain ⟨both,hb,cb,eb⟩ := qm31_add_refines input output hi ho
  obtain ⟨selected,hs,cs,es⟩ := qm31_mul_refines both occupied cb co
  obtain ⟨empty,hempty,cempty,eempty⟩ := qm31_sub_refines both selected cb cs
  obtain ⟨p,hp,cp⟩ := prepared_new_invariant empty cempty
  let a0 : Array aspis_core.field.QM31 12#usize := Array.repeat 12#usize aspis_core.field.QM31.ZERO
  have ca0 : ∀ j, CanonQM31 (arrayAt a0 j) := by
    intro j
    simpa only [a0,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
  obtain ⟨minus,hm1,cm1,em1⟩ := qm31_sub_refines occupied aspis_core.field.QM31.ONE co qm31_one_canon
  obtain ⟨r0,h0,c0,e0⟩ := qm31_mul_refines selected minus cs cm1
  obtain ⟨a1,ha1,ea1⟩ := state_array_update a0 0#usize r0 (by scalar_tac)
  have ca1 : ∀ j, CanonQM31 (arrayAt a1 j) := by
    intro j; rw [ea1]; split_ifs; exact c0; exact ca0 j
  obtain ⟨prod,hprod,cprod,eprod⟩ := qm31_mul_refines (arrayAt opened ⟨9,by scalar_tac⟩) inverse (hc _) ci
  obtain ⟨diff,hdiff,cdiff,ediff⟩ := qm31_sub_refines prod occupied cprod co
  obtain ⟨r1,h1,c1,e1⟩ := qm31_mul_refines both diff cb cdiff
  obtain ⟨a2,ha2,ea2⟩ := state_array_update a1 1#usize r1 (by scalar_tac)
  have ca2 : ∀ j, CanonQM31 (arrayAt a2 j) := by
    intro j; rw [ea2]; split_ifs; exact c1; exact ca1 j
  obtain ⟨r2,h2,c2,e2⟩ := prepared_mul_invariant_refines p empty inverse cp ci
  obtain ⟨a3,ha3,ea3⟩ := state_array_update a2 2#usize r2 (by scalar_tac)
  have ca3 : ∀ j, CanonQM31 (arrayAt a3 j) := by
    intro j; rw [ea3]; split_ifs; exact c2; exact ca2 j
  obtain ⟨a4,ha4,ca4,ea4⟩ := occupancy_loop_refines opened p empty a3 0#usize 8#usize cp hc ca3 (by scalar_tac)
  obtain ⟨b10,h10,c10,e10⟩ := qm31_mul_refines (arrayAt opened ⟨10,by scalar_tac⟩) one_minus (hc _) cm
  obtain ⟨inlast,hil,cil,eil⟩ := qm31_mul_refines input b10 hi c10
  let lifted : aspis_core.field.QM31 := ⟨⟨expected,aspis_core.field.M31.ZERO⟩,aspis_core.field.CM31.ZERO⟩
  have clifted : CanonQM31 lifted := ⟨⟨he,m31_zero_canon⟩,cm31_zero_canon⟩
  have hlifted : lift_m31 expected = .ok lifted := by
    simp only [lift_m31,aspis_core.field.CM31.from_m31,aspis_core.field.QM31.from_cm31,lifted,bind_ok]
  have elifted : absQM31 lifted = (⟨⟨absM31 expected,0⟩,0⟩ : QM31Exact) := by
    ext <;> simp [lifted,absQM31,absCM31,absM31,aspis_core.field.CM31.ZERO,aspis_core.field.M31.ZERO]
  obtain ⟨dlast,hdl,cdl,edl⟩ := qm31_sub_refines occupied lifted co clifted
  obtain ⟨outlast,hol,col,eol⟩ := qm31_mul_refines output dlast ho cdl
  obtain ⟨last,hlast,clast,elast⟩ := qm31_add_refines inlast outlast cil col
  obtain ⟨out,hout,eout⟩ := state_array_update a4 11#usize last (by scalar_tac)
  refine ⟨out,?_,?_,?_⟩
  · simp only [occupancy_lanes_factored,ix0,ix1,ix9,ix10,occupied,inverse,
      hm,hb,hs,hempty,hp,hm1,h0,ha1,hprod,hdiff,h1,ha2,h2,ha3,
      aspis_statement.poseidon2.DIGEST_ELEMS,ha4,h10,hil,hlifted,hdl,hol,hlast,hout,a0,bind_ok]
  · intro j; rw [eout]; split_ifs; exact clast; exact ca4 j
  · simp only [R0P.occupancyLanesLiteral,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,List.append_nil]
    simp only [eout,ea4,ea3,ea2,ea1,Fin.val_zero,Fin.val_succ,v0,v1,v2,v3,v8,v11,Nat.reduceEqDiff,Nat.reduceLT,Nat.reduceLeDiff,Nat.reduceAdd,Nat.reduceSub,↓reduceIte,ite_true,ite_false]
    simp only [e0,e1,e2,elast,eil,eol,edl,e10,eprod,ediff,es,eempty,eb,em,em1,elifted,absQM31_one,occupied,inverse]
    simp only [List.cons.injEq,and_true,true_and]
    simp only [Fin.zero_eta,Fin.val_zero,Fin.val_succ,Nat.reduceAdd]
    simp only [true_and,and_true,false_and,and_false,ite_true,ite_false,Fin.mk_one]
    and_intros <;> first | exact True.intro | rfl | ring

#print axioms occupancy_factored_refines
end AspisRefine.Semantic
