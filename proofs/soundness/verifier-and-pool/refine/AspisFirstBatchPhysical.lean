import AspisFirstPhysicalRows
import AspisFirstBaseContraction
import AspisFirstExtensionContraction
import AspisFirstBatchCalls
import AspisFirstRightLoop
import AspisFirstCubic

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Exact physical lhs1/rhs1 of the unchanged emitted fold_sums. This does not
identify inconsistent physical parent openings with one global model V word. -/
theorem first_batch_physical
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (ca : CanonE (alpha.val[0]'(by simp)))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (cg : ∀ j : Fin 29, CanonE (g.val[j.val]'(by simp)))
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry)
    (hg : aspis_r1_cost_probe.verifier.QueryGeometry.for_range queries 0#usize 22#usize = Result.ok (.Ok geometry))
    (sb : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j
      (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)))
    (se : ∀ w : Fin 3, ∀ j : Fin 22, FirstExtensionScan (firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)) w.val)
    (sr : ∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val*832) 832))
    (sums : aspis_r1_cost_probe.verifier.candidate.one_tx.FoldSums)
    (accepted : aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry .NONE = Result.ok (.Ok sums)) :
    CanonE sums.lhs1 ∧ CanonE sums.rhs1 ∧
      absE sums.lhs1 = firstCubic (absE (alpha.val[0]'(by simp)))
        (firstPhysicalChannel openings hlen queries rho g 0) (firstPhysicalChannel openings hlen queries rho g 1)
        (firstPhysicalChannel openings hlen queries rho g 2) (firstPhysicalChannel openings hlen queries rho g 3) ∧
      absE sums.rhs1 = firstPhysicalRhs openings queries rho := by
  obtain ⟨_,coeff,zero,base,firstB,ex0,ex1,ex2,firstX,a,lhs,second,right,rhs,
    hc,hnew,hbase,hfirstB,hex0,hex1,hex2,hfirstX,ha,hlhs,hsecond,hrhs,sl,srr⟩ :=
    first_batch_calls openings queries rho alpha g geometry sums accepted
  obtain ⟨lc,lp,cdata⟩ := first_physical_coefficients reserve queries rho cr geometry coeff hg hc
  obtain ⟨lb,bdata⟩ := first_physical_base_rows reserve openings hlen queries rho cr geometry coeff base hg hc sb hbase
  have lbs : 26 ≤ (alloc.vec.Vec.deref base).val.length := by simpa only [first_vec_deref_val] using lb.ge
  have bc (j : Fin 26) (k : Fin 4) :
      CanonQM31 (((alloc.vec.Vec.deref base).val[j.val]'(Nat.lt_of_lt_of_le j.isLt lbs)).val[k.val]'(by simp)) := by
    have h := (bdata j k).1
    rw [first_base_output_get base lb j k] at h
    simpa only [first_vec_deref_val] using h
  have bv (j : Fin 26) (k : Fin 4) :
      absQM31 (((alloc.vec.Vec.deref base).val[j.val]'(Nat.lt_of_lt_of_le j.isLt lbs)).val[k.val]'(by simp)) =
        ∑ i : Fin 22, firstPhysicalCircle queries rho i k * firstPhysicalBaseSigned openings hlen i j k := by
    have h := (bdata j k).2
    rw [first_base_output_get base lb j k] at h
    simpa only [first_vec_deref_val] using h
  obtain ⟨z,hz,nz,bz,vz⟩ := first_e_new
  have ez : z = zero := Result.ok_injective (hz.symm.trans hnew)
  subst z
  let dots0 := Array.make 4#usize [zero,zero,zero,zero]
  have seed (k : Fin 4) : (dots0.val[k.val]'(by simp)).count.val = 0 ∧
      FirstEBound (dots0.val[k.val]'(by simp)) ∧ firstEValue (dots0.val[k.val]'(by simp)) = 0 := by
    fin_cases k <;> simpa [dots0] using And.intro nz (And.intro bz vz)
  obtain ⟨fb,hfb,valsBase⟩ := first_base_contraction_refines dots0 g (alloc.vec.Vec.deref base) lbs 0 (by decide)
    (by intro j; exact cg ⟨j.val,Nat.lt_trans j.isLt (by decide)⟩) bc
    (by intro k; exact (seed k).1) (by intro k; exact (seed k).2.1)
  dsimp only [dots0] at hfb
  have eb : fb = firstB := congrArg Prod.snd (Result.ok_injective (hfb.symm.trans hfirstB))
  subst fb
  have vb (k : Fin 4) : firstEValue (firstB.val[k.val]'(by simp)) =
      ∑ j : Fin 26, absE (g.val[j.val]'(by simpa using Nat.lt_trans j.isLt (by decide : 26 < 29))) *
        algebraMap QM31Exact AspisWideTower.WideExact
          (∑ i : Fin 22, firstPhysicalCircle queries rho i k * firstPhysicalBaseSigned openings hlen i j k) := by
    rw [(valsBase k).2.2,(seed k).2.2,zero_add,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [firstBaseContractionTerm,j.isLt,_root_.dite_true]
    rw [bv j k]
  have e0 := first_physical_extension_rows reserve openings hlen queries rho cr geometry coeff 0#usize (by decide) ex0 hg hc (se ⟨0,by decide⟩) hex0
  have e1 := first_physical_extension_rows reserve openings hlen queries rho cr geometry coeff 1#usize (by decide) ex1 hg hc (se ⟨1,by decide⟩) hex1
  have e2 := first_physical_extension_rows reserve openings hlen queries rho cr geometry coeff 2#usize (by decide) ex2 hg hc (se ⟨2,by decide⟩) hex2
  let ext := Array.make 3#usize [ex0,ex1,ex2]
  have ev (w : Fin 3) (k : Fin 4) : CanonQM31 ((ext.val[w.val]'(by simp)).val[k.val]'(by simp)) ∧
      absQM31 ((ext.val[w.val]'(by simp)).val[k.val]'(by simp)) =
        ∑ i : Fin 22, firstPhysicalCircle queries rho i k * firstPhysicalExtensionSigned openings hlen i w k := by
    fin_cases w
    · simpa [ext,UScalar.ofNatCore_val_eq] using e0 k
    · simpa [ext,UScalar.ofNatCore_val_eq] using e1 k
    · simpa [ext,UScalar.ofNatCore_val_eq] using e2 k
  obtain ⟨fx,hfx,valsExt⟩ := first_extension_contraction_refines firstB g ext 26 (by decide)
    (by intro w; exact cg ⟨26+w.val,by have := w.isLt; omega⟩)
    (by intro w k; exact (ev w k).1)
    (by intro k; simpa using (valsBase k).1) (by intro k; exact (valsBase k).2.1)
  dsimp only [ext] at hfx
  have ex : fx = firstX := congrArg Prod.snd (Result.ok_injective (hfx.symm.trans hfirstX))
  subst fx
  have vx (k : Fin 4) : firstEValue (firstX.val[k.val]'(by simp)) = firstPhysicalChannel openings hlen queries rho g k := by
    rw [(valsExt k).2.2,vb k]
    unfold firstPhysicalChannel
    apply congrArg (fun t : AspisWideTower.WideExact => _ + t)
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro w _
    simp only [firstExtensionContractionTerm,w.isLt,_root_.dite_true]
    rw [(ev w k).2]
  obtain ⟨aa,hfinish,av⟩ := first_finish_e4 firstX
  have ea : aa = a := Result.ok_injective (hfinish.symm.trans ha)
  subst aa
  have ac : ∀ x ∈ a.val, CanonE x := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := List.getElem_of_mem hx
    have cj := (av ⟨j,by simpa using hj⟩).1
    simpa only [hx] using cj
  obtain ⟨ll,hl,cl,vl⟩ := first_cubic_refines (alpha.val[0]'(by simp)) a ca ac
  have el : ll = lhs := Result.ok_injective (hl.symm.trans hlhs)
  subst ll
  have avalue (k : Fin 4) : absE (a.val[k.val]'(by simp)) = firstPhysicalChannel openings hlen queries rho g k :=
    (av k).2.trans (vx k)
  obtain ⟨rr,hfinishRight,crhs,vr⟩ := first_rhs1_refines openings queries coeff geometry dots0 second right hlen lp.ge sr
    (by intro j; exact (cdata j).1) (by simpa only [dots0,hnew,bind_ok,bind_tc_eq,pure_tc_eq] using hsecond)
  have er : rr = rhs := Result.ok_injective (hfinishRight.symm.trans hrhs)
  subst rr
  rw [sl,srr]
  refine ⟨cl,crhs,?_,?_⟩
  · rw [vl,avalue ⟨0,by decide⟩,avalue ⟨1,by decide⟩,avalue ⟨2,by decide⟩,avalue ⟨3,by decide⟩]
    rw [show (⟨0,by decide⟩ : Fin 4) = 0 from by decide,
      show (⟨1,by decide⟩ : Fin 4) = 1 from by decide,
      show (⟨2,by decide⟩ : Fin 4) = 2 from by decide,
      show (⟨3,by decide⟩ : Fin 4) = 3 from by decide]
  · rw [vr,← Fin.sum_univ_eq_sum_range]
    unfold firstPhysicalRhs
    apply Finset.sum_congr rfl
    intro j _
    simp only [firstRightTerm,j.isLt,_root_.dite_true]
    rw [(cdata j).2.1]

#print axioms first_batch_physical
end AspisRefine
