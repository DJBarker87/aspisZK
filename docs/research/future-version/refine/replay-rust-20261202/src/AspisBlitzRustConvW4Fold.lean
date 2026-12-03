import AspisBlitzRustConvW4Base
import AspisFirstBatchPhysical
import AspisSecondFoldModel

set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe

/-- Whole fold producer on the forward byte/geometry representation domain.
Allocation success is the explicitly named proposed row, not an inferred bound.
Neither fold_sums success nor either comparison is a premise. -/
theorem fold_sums_success (N : Nat) (success : TryReserveExactSucceedsUpTo N)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact) (bound : 3328 ≤ N)
    (openings : Slice U8) (hlen : openings.val.length = 22*832)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (ca : ∀ j : Fin 2, CanonE (alpha.val[j.val]'(by simp; omega)))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (cg : ∀ j : Fin 29, CanonE (g.val[j.val]'(by simp)))
    (geometry : verifier.QueryGeometry)
    (hg : verifier.QueryGeometry.for_range queries 0#usize 22#usize = .ok (.Ok geometry))
    (sb : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j
      (first_base_window_bound openings (by omega) j)))
    (se : ∀ w : Fin 3, ∀ j : Fin 22, FirstExtensionScan (firstQuery608 openings j
      (first_extension_window_bound openings (by omega) j)) w.val)
    (sr : ∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val*832) 832))
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (gm : ∀ (i : Usize) (hi : i.val < 22), ∃ a : Array aspis_core.field.M31 5#usize,
      verifier.QueryGeometry.for_query geometry i = .ok a ∧ ∀ k : Fin 5,
        CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) = (modelGeometry (q ⟨i.val,hi⟩) k)⁻¹)
    (hf : ∀ i : Fin 22, ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings i.val)) k.val)) =
        some (d.V (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q i)) k)))
    (ea : absE (alpha.val[1]'(by simp)) = d.alpha1) :
    ∃ sums, verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry .NONE = .ok (.Ok sums) := by
  have dom := (geometry_for_range_success_iff queries 0#usize 22#usize).mp ⟨geometry,hg⟩
  obtain ⟨geo,hgeo,gs,lg,lz,eg,ez⟩ := geometry_for_range_refines queries 0#usize 22#usize
    (by decide) (by decide) dom.2.2
  have same : geo = geometry := by simpa only [hg,Result.ok.injEq,core.result.Result.Ok.injEq] using hgeo.symm
  subst geo
  obtain ⟨coeff,hcoeff⟩ := coefficients_success N success reserve (by omega) rho cr geometry
    (by rw [gs]; rfl) (by simpa using lg)
    (by intro j hj k; simpa only [List.slice,List.take_of_length_le (show queries.val.length ≤ 22 by simp)] using (eg j hj k).1)
  obtain ⟨lc,lp,cdata⟩ := first_physical_coefficients reserve queries rho cr geometry coeff hg hcoeff
  have ls : 22 ≤ (alloc.vec.Vec.deref coeff.circle).val.length := by simpa only [first_vec_deref_val] using lc.ge
  have cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31
      (((alloc.vec.Vec.deref coeff.circle).val[j.val]'(Nat.lt_of_lt_of_le j.isLt ls)).val[k.val]'(by simp)) := by
    intro j k; simpa only [first_vec_deref_val] using ((cdata j).2.2 k).1
  obtain ⟨base,hbase⟩ := base_lanes_success N success reserve bound openings _ (by omega) ls sb cc
  have hl : 18304 ≤ openings.val.length := by omega
  obtain ⟨lb,bdata⟩ := first_physical_base_rows reserve openings hl queries rho cr geometry coeff base hg hcoeff sb hbase
  have lbs : 26 ≤ (alloc.vec.Vec.deref base).val.length := by simpa only [first_vec_deref_val] using lb.ge
  have bc : ∀ j : Fin 26, ∀ k : Fin 4, CanonQM31
      (((alloc.vec.Vec.deref base).val[j.val]'(Nat.lt_of_lt_of_le j.isLt lbs)).val[k.val]'(by simp)) := by
    intro j k
    have h := (bdata j k).1
    rw [first_base_output_get base lb j k] at h
    simpa only [first_vec_deref_val] using h
  obtain ⟨zero,hzero,nzero,bzero,vzero⟩ := first_e_new
  let dots := Array.make 4#usize [zero,zero,zero,zero]
  have seed : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val = 0 ∧ FirstEBound (dots.val[k.val]'(by simp)) := by
    intro k; fin_cases k <;> exact ⟨nzero,bzero⟩
  obtain ⟨fb,hfb,vb⟩ := first_base_contraction_refines dots g (alloc.vec.Vec.deref base) lbs 0 (by decide)
    (fun j => cg ⟨j.val,by omega⟩) bc (fun k => (seed k).1) (fun k => (seed k).2)
  have ext (w : Fin 3) := first_extension_lane_refines openings (alloc.vec.Vec.deref coeff.circle)
    (Usize.ofNatCore w.val (by have := w.isLt; scalar_tac)) (by simpa using w.isLt) (by omega) ls (se w) cc
  obtain ⟨ex0,he0,ce0⟩ := ext ⟨0,by decide⟩
  obtain ⟨ex1,he1,ce1⟩ := ext ⟨1,by decide⟩
  obtain ⟨ex2,he2,ce2⟩ := ext ⟨2,by decide⟩
  change verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) 0#usize = .ok (.Ok ex0) at he0
  change verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) 1#usize = .ok (.Ok ex1) at he1
  change verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) 2#usize = .ok (.Ok ex2) at he2
  let ex := Array.make 3#usize [ex0,ex1,ex2]
  have cex : ∀ w : Fin 3, ∀ k : Fin 4, CanonQM31 ((ex.val[w.val]'(by simp)).val[k.val]'(by simp)) := by
    intro w k; fin_cases w
    · exact (ce0 k).1
    · exact (ce1 k).1
    · exact (ce2 k).1
  obtain ⟨fx,hfx,vx⟩ := first_extension_contraction_refines fb g ex 26 (by decide)
    (fun w => cg ⟨26+w.val,by omega⟩) cex (fun k => by simpa using (vb k).1) (fun k => (vb k).2.1)
  obtain ⟨values,hvalues,cv⟩ := first_finish_e4 fx
  obtain ⟨lhs,hlhs,_,_⟩ := first_cubic_refines (alpha.val[0]'(by simp)) values (ca ⟨0,by decide⟩)
    (by intro x hx; obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx; exact (cv ⟨j,by simpa using hj⟩).1)
  obtain ⟨fresh,second,right,values2,rhs2,hfresh,hsecond,hvalues2,hrhs2,_,_⟩ := second_fold_model
    openings queries rho cr geometry q d hlen gm hf coeff hcoeff _ (ca ⟨1,by decide⟩) ea
  have fresh_eq : fresh = zero := Result.ok_injective (hfresh.symm.trans hzero)
  subst fresh
  obtain ⟨rhs1,hrhs1,_,_⟩ := first_rhs1_refines openings queries coeff geometry dots second right hl lp.ge sr
    (fun j => (cdata j).1) (by simpa only [hzero,bind_tc_eq,bind_ok,dots] using hsecond)
  have len : Slice.len openings = 18304#usize := by apply UScalar.val_eq_imp; simpa only [Slice.len_val,UScalar.ofNatCore_val_eq] using hlen
  have mul : Usize.wrapping_mul compact.QUERIES 832#usize = 18304#usize := by
    apply UScalar.val_eq_imp
    rw [geometry_small_mul]
    · simp only [compact.QUERIES,UScalar.ofNatCore_val_eq]
    · simpa only [compact.QUERIES,UScalar.ofNatCore_val_eq] using (by decide : 22*832 < 4294967296)
  have ar (i : Usize) (hi : i.val < 2) : Array.index_usize alpha i = .ok (alpha.val[i.val]'(by simp; omega)) := by simp [Array.index_usize,hi]
  change verifier.candidate.one_tx.first_fold_base (Array.make 4#usize [zero,zero,zero,zero]) g
    (alloc.vec.Vec.deref base) = .ok (.Ok (),fb) at hfb
  change verifier.candidate.one_tx.first_fold_extension fb g (Array.make 3#usize [ex0,ex1,ex2]) = .ok (.Ok (),fx) at hfx
  refine ⟨⟨lhs,rhs1,rhs2⟩,?_⟩
  unfold verifier.candidate.one_tx.fold_sums
  simp! only [Parser.opening_bytes,bind_lift,bind_tc_eq,bind_ok,mul,len,bne_self_eq_false,
    Bool.false_eq_true,ite_false,hcoeff,hzero,hbase,hfb,he0,he1,he2,hfx,hvalues,hlhs,
    hsecond,hvalues2,hrhs2,hrhs1,ar 0#usize (by decide),ar 1#usize (by decide),
    verifier.candidate.one_tx.Hook.note,core.result.Result.Insts.CoreOpsTry.branch,UScalar.ofNatCore_val_eq]

#check fold_sums_success
#print axioms fold_sums_success
end AspisBlitzRustConvW4
end
