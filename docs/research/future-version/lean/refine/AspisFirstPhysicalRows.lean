import AspisFirstPhysicalDefinitions
import AspisFirstCoefficients

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem first_physical_coefficients
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry)
    (coeff : aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (hg : aspis_r1_cost_probe.verifier.QueryGeometry.for_range queries 0#usize 22#usize = Result.ok (.Ok geometry))
    (hc : aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients rho geometry = Result.ok (.Ok coeff)) :
    ∃ (lc : coeff.circle.val.length = 22) (lp : coeff.rho.val.length = 22),
      ∀ j : Fin 22, CanonQM31 (coeff.rho.val[j.val]'(by omega)) ∧
        absQM31 (coeff.rho.val[j.val]'(by omega)) = absQM31 rho ^ j.val ∧
        ∀ k : Fin 4, CanonQM31 ((coeff.circle.val[j.val]'(by omega)).val[k.val]'(by simp)) ∧
          absQM31 ((coeff.circle.val[j.val]'(by omega)).val[k.val]'(by simp)) = firstPhysicalCircle queries rho j k := by
  obtain ⟨lc,lp,spec⟩ := first_coefficients_refines reserve queries rho cr geometry coeff hg hc
  exact ⟨lc,lp,fun j => spec j.val j.isLt⟩

theorem first_vec_deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp only [alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val]

theorem first_base_output_get (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (hlen : out.val.length = 26) (a : Fin 26) (b : Fin 4) :
    firstBaseOutputAt out a b = (out.val[a.val]'(by omega)).val[b.val]'(by simp) := by
  simp [firstBaseOutputAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hlen]

/-- Actual tight-base rows joined to the actual coefficient/geometry producer.
Only physical byte scans and the named field/allocator domains remain inputs. -/
theorem first_physical_base_rows
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry)
    (coeff : aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (hg : aspis_r1_cost_probe.verifier.QueryGeometry.for_range queries 0#usize 22#usize = Result.ok (.Ok geometry))
    (hc : aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients rho geometry = Result.ok (.Ok coeff))
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j
      (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)))
    (ho : aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight openings (alloc.vec.Vec.deref coeff.circle) = Result.ok (.Ok out)) :
    out.val.length = 26 ∧ ∀ a : Fin 26, ∀ k : Fin 4, CanonQM31 (firstBaseOutputAt out a k) ∧
      absQM31 (firstBaseOutputAt out a k) =
        ∑ j : Fin 22, firstPhysicalCircle queries rho j k * firstPhysicalBaseSigned openings hlen j a k := by
  obtain ⟨lc,lp,spec⟩ := first_physical_coefficients reserve queries rho cr geometry coeff hg hc
  have ls : 22 ≤ (alloc.vec.Vec.deref coeff.circle).val.length := by
    simpa only [first_vec_deref_val] using lc.ge
  have cc : ∀ j : Fin 22, ∀ k : Fin 4,
      CanonQM31 (((alloc.vec.Vec.deref coeff.circle).val[j.val]'(Nat.lt_of_lt_of_le j.isLt ls)).val[k.val]'(by simp)) := by
    intro j k
    simpa only [first_vec_deref_val] using ((spec j).2.2 k).1
  have ec (j : Fin 22) (k : Fin 4) :
      absQM31 (((alloc.vec.Vec.deref coeff.circle).val[j.val]'(Nat.lt_of_lt_of_le j.isLt ls)).val[k.val]'(by simp)) =
        firstPhysicalCircle queries rho j k := by
    simpa only [first_vec_deref_val] using ((spec j).2.2 k).2
  obtain ⟨lo,vals⟩ := first_base_sum_refines reserve openings (alloc.vec.Vec.deref coeff.circle) out
    (Nat.le_trans (by decide) hlen) ls scan cc ho
  refine ⟨lo,?_⟩
  intro a k
  exact ⟨(vals a k).1,by simpa only [ec,firstPhysicalBaseSigned] using (vals a k).2⟩

/-- Complete extension rows joined to the actual coefficient producer. -/
theorem first_physical_extension_rows
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry)
    (coeff : aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (which : Usize) (hw : which.val < 3) (out : Array aspis_core.field.QM31 4#usize)
    (hg : aspis_r1_cost_probe.verifier.QueryGeometry.for_range queries 0#usize 22#usize = Result.ok (.Ok geometry))
    (hc : aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients rho geometry = Result.ok (.Ok coeff))
    (scan : ∀ j : Fin 22, FirstExtensionScan (firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)) which.val)
    (ho : aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) which = Result.ok (.Ok out)) :
    ∀ k : Fin 4, CanonQM31 (out.val[k.val]'(by simp)) ∧ absQM31 (out.val[k.val]'(by simp)) =
      ∑ j : Fin 22, firstPhysicalCircle queries rho j k * firstPhysicalExtensionSigned openings hlen j ⟨which.val,hw⟩ k := by
  obtain ⟨lc,lp,spec⟩ := first_physical_coefficients reserve queries rho cr geometry coeff hg hc
  have ls : 22 ≤ (alloc.vec.Vec.deref coeff.circle).val.length := by
    simpa only [first_vec_deref_val] using lc.ge
  have cc : ∀ j : Fin 22, ∀ k : Fin 4,
      CanonQM31 (((alloc.vec.Vec.deref coeff.circle).val[j.val]'(Nat.lt_of_lt_of_le j.isLt ls)).val[k.val]'(by simp)) := by
    intro j k
    simpa only [first_vec_deref_val] using ((spec j).2.2 k).1
  obtain ⟨result,hr,values⟩ := first_extension_lane_refines openings (alloc.vec.Vec.deref coeff.circle) which hw
    (Nat.le_trans (by decide) hlen) ls scan cc
  have eq : result = out := by simpa only [ho,Result.ok.injEq,core.result.Result.Ok.injEq] using hr.symm
  subst result
  intro k
  refine ⟨(values k).1,?_⟩
  rw [(values k).2,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [firstExtensionTerm,j.isLt,_root_.dite_true]
  simp only [first_vec_deref_val]
  rw [((spec j).2.2 k).2]
  rfl

#print axioms first_physical_coefficients
#print axioms first_vec_deref_val
#print axioms first_base_output_get
#print axioms first_physical_base_rows
#print axioms first_physical_extension_rows
end AspisRefine
