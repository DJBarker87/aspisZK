import SourceConstructorValue

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def ValuePointCanonical (point : Array K 10#usize) : Prop :=
  ∀ i, i < 10 → ValueCanonical point.val[i]!

theorem value_sub_canonical (word64 : PlatformWord64) (a b : K)
    (ha : ValueCanonical a) (hb : ValueCanonical b) :
    ∃ out, aspis_core.field.QM31.sub a b = ok out ∧ ValueCanonical out := by
  obtain ⟨out,he,hc,_⟩ := (PVSourcePort.spec_iff_ok _ _).mp
    (PVSourcePort.Extension.qsub_spec word64 a b ha hb)
  exact ⟨out,he,hc⟩

theorem value_point_set (point : Array K 10#usize) (idx : Usize) (value : K)
    (hp : ValuePointCanonical point) (hi : idx.val < 10) (hv : ValueCanonical value) :
    ValuePointCanonical (point.set idx value) := by
  intro i hib
  by_cases he : i = idx.val
  · subst i
    rw [set_at point idx value (by simpa using hi)]
    exact hv
  · rw [set_ne point idx i value he]
    exact hp i hib

/-- Validity only: the successor loop's field formulas are not postulated. -/
theorem statement_successor_canonical {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (addRef : QM31AddRefinement ValueCanonical D)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (alpha : Array K 10#usize) (hp : ValuePointCanonical alpha) :
    ∃ out, aspis_core.state_only_prefix.state_only_statement_points_loop alpha alpha
        aspis_core.field.QM31.ONE 10#usize = ok out ∧ ValuePointCanonical out := by
  let Inv : (Array K 10#usize) × K × Usize → Prop := fun s =>
    s.2.2.val ≤ 10 ∧ ValuePointCanonical s.1 ∧ ValueCanonical s.2.1
  have step : ∀ s, Inv s → ∃ cf,
      aspis_core.state_only_prefix.state_only_statement_points_loop.body alpha s.1 s.2.1 s.2.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ t.2.2.val < s.2.2.val
      | .done out => ValuePointCanonical out := by
    rintro ⟨successor,carry,c⟩ ⟨hc,hs,hcarry⟩
    dsimp only at hc hs hcarry
    by_cases hit : 0 < c.val
    · have hgt : c > 0#usize := by scalar_tac
      let idx := Usize.wrapping_sub c 1#usize
      have hiv : idx.val = c.val-1 := by
        simpa only [idx,show (1#usize).val = 1 by scalar_tac] using
          usize_sub_value word64 c 1#usize (by scalar_tac)
      let bit := alpha.val[idx.val]!
      have hi : idx.val < 10 := by omega
      have hindex : Array.index_usize alpha idx = ok bit := index_bang alpha idx (by simpa using hi)
      obtain ⟨prod,hprod,hvprod,_⟩ := mulRef bit carry (hp idx.val hi) hcarry
      obtain ⟨sum,hsum,hvsum,_⟩ := addRef bit carry (hp idx.val hi) hcarry
      obtain ⟨double,hdouble,hvdouble,_⟩ := addRef prod prod hvprod hvprod
      obtain ⟨value,hvalue,hvvalue⟩ := value_sub_canonical word64 sum double hvsum hvdouble
      have hupdate := array_update successor idx value (by simpa using hi)
      dsimp only [idx] at hindex hupdate
      refine ⟨.cont (successor.set idx value,prod,idx),?_,?_,by dsimp only; omega⟩
      · simp only [aspis_core.state_only_prefix.state_only_statement_points_loop.body,
          hgt,ite_true,lift,bind_ok,hindex,hprod,hsum,hdouble,hvalue,hupdate]
        rfl
      · exact ⟨by dsimp only; omega,value_point_set successor idx value hs hi hvvalue,hvprod⟩
    · have hnot : ¬ c > 0#usize := by scalar_tac
      exact ⟨.done successor,by simp only [aspis_core.state_only_prefix.state_only_statement_points_loop.body,hnot,ite_false],hs⟩
  apply loop_total
    (fun s : (Array K 10#usize) × K × Usize =>
      aspis_core.state_only_prefix.state_only_statement_points_loop.body alpha s.1 s.2.1 s.2.2)
    Inv (fun s => s.2.2.val) ValuePointCanonical (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv) (alpha,aspis_core.field.QM31.ONE,10#usize)
  exact ⟨by change (10#usize).val ≤ 10; scalar_tac,hp,value_one_canonical⟩

/-- Canonical native alpha gives canonical points in all three actual calls. -/
theorem statement_points_canonical {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (addRef : QM31AddRefinement ValueCanonical D)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (alpha : Array K 10#usize) (hp : ValuePointCanonical alpha) :
    ∃ points, aspis_core.state_only_prefix.r0.statement_points alpha = ok points ∧
      ∀ k i, k < 3 → i < 10 → ValueCanonical points.val[k]!.val[i]! := by
  obtain ⟨successor,hsucc,hcSucc⟩ := statement_successor_canonical word64 D addRef mulRef alpha hp
  have h7 := index_bang alpha 7#usize (by simp)
  obtain ⟨hcomp7,hv7⟩ := native_complement_canonical word64 alpha.val[7]! (hp 7 (by omega))
  let absorption := alpha.set 7#usize (nativeComplement alpha.val[7]!)
  have hu7 := array_update alpha 7#usize (nativeComplement alpha.val[7]!) (by simp)
  have hcAbs : ValuePointCanonical absorption := value_point_set alpha 7#usize _ hp (by scalar_tac) hv7
  have h6 := index_bang absorption 6#usize (by simp)
  have h7val : (7#usize).val = 7 := by scalar_tac
  have h6val : (6#usize).val = 6 := by scalar_tac
  simp only [h7val] at h7
  simp only [h6val] at h6
  obtain ⟨hcomp6,hv6⟩ := native_complement_canonical word64 absorption.val[6]! (hcAbs 6 (by omega))
  let final := absorption.set 6#usize (nativeComplement absorption.val[6]!)
  have hu6 := array_update absorption 6#usize (nativeComplement absorption.val[6]!) (by simp)
  have hcFinal : ValuePointCanonical final := value_point_set absorption 6#usize _ hcAbs (by scalar_tac) hv6
  let points : Array (Array K 10#usize) 3#usize := Array.make 3#usize [alpha,successor,final]
  have hsize : Slice.len (Array.to_slice alpha) = 10#usize := by apply UScalar.eq_of_val_eq; simp
  dsimp only [absorption] at h6 hcomp6 hu6
  refine ⟨points,?_,?_⟩
  · simp only [aspis_core.state_only_prefix.r0.statement_points,
      aspis_core.state_only_prefix.state_only_statement_points,lift,bind_ok,hsize,
      hsucc,h7,hcomp7,hu7,h6,hcomp6,hu6]
    rfl
  · intro k i hk hi
    have hkc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hkc with he | he | he <;> subst k
    · simpa [points] using hp i hi
    · simpa [points] using hcSucc i hi
    · simpa [points] using hcFinal i hi

#print axioms value_sub_canonical
#print axioms value_point_set
#print axioms statement_successor_canonical
#print axioms statement_points_canonical
end PVSim.SourceGuard
