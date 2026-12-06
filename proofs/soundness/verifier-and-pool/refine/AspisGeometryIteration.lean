import AspisGeometryRangeStep
import AspisGeometryFinish

set_option maxHeartbeats 600000

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Total notation only; the refinement's query precondition selects the first branch. -/
noncomputable def geometryQueryModel (q : U32) (k : Fin 5) : M31Exact :=
  if h : q.val < 262144 then modelGeometry ⟨q.val,h⟩ k else 0

theorem geometry_query_model_valid (q : U32) (h : q.val < 262144) (k : Fin 5) :
    geometryQueryModel q k = modelGeometry ⟨q.val,h⟩ k := by
  simp [geometryQueryModel,h]

/-- Successful iterator execution. Its accumulator invariants are proved below at the constructor. -/
theorem geometry_iteration_refines (qs : Slice U32) (start : Usize)
    (hq : ∀ q ∈ qs.val, q.val < 262144) (hlen : qs.val.length ≤ 22)
    (i : Nat) (zs flat : alloc.vec.Vec aspis_core.field.M31)
    (hi : i ≤ qs.val.length) (hz : zs.val.length = i) (hf : flat.val.length = 5*i)
    (cf : ∀ x ∈ flat.val, CanonM31 x) (nf : ∀ x ∈ flat.val, absM31 x ≠ 0)
    (cz : ∀ x ∈ zs.val, CanonM31 x)
    (ef : ∀ j, j < i → ∀ k : Fin 5,
      absM31 (flat.val.getD (5*j+k.val) aspis_core.field.M31.ZERO) =
        geometryQueryModel (qs.val.getD j 0#u32) k)
    (ez : ∀ j, j < i → absM31 (zs.val.getD j aspis_core.field.M31.ZERO) =
      geometryQueryModel (qs.val.getD j 0#u32) ⟨4,by decide⟩) :
    ∃ g, aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop ⟨qs,i⟩ start zs flat =
        Result.ok (core.result.Result.Ok g) ∧ g.start = start ∧
      ∃ (lg : g.inverses.val.length = qs.val.length) (lz : g.line_z.val.length = qs.val.length),
      (∀ j (hj : j < qs.val.length) (k : Fin 5),
        let v := (g.inverses.val[j]'(by omega)).val[k.val]'(by simp)
        CanonM31 v ∧ absM31 v = (geometryQueryModel (qs.val.getD j 0#u32) k)⁻¹) ∧
      (∀ j (hj : j < qs.val.length),
        CanonM31 (g.line_z.val[j]'(by omega)) ∧
        absM31 (g.line_z.val[j]'(by omega)) = geometryQueryModel (qs.val.getD j 0#u32) ⟨4,by decide⟩) := by
  generalize hn : qs.val.length-i = n
  induction n generalizing i zs flat with
  | zero =>
    have he : i = qs.val.length := by omega
    obtain ⟨g,hg,gs,gz,lg,eg⟩ := geometry_range_finish start ⟨qs,i⟩ zs flat (by simp; omega)
      (by omega) (by omega) cf nf
    refine ⟨g,?_,gs,by omega,by simpa [gz] using hz.trans he,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop
      rw [loop]
      simp only [hg,bind_ok]
    · intro j hj k
      obtain ⟨cv,ev⟩ := eg j (by omega) k
      exact ⟨cv,by rw [ev,ef j (by omega) k]⟩
    · intro j hj
      have hv : CanonM31 (zs.val[j]'(by omega)) ∧
          absM31 (zs.val[j]'(by omega)) = geometryQueryModel (qs.val.getD j 0#u32) ⟨4,by decide⟩ := by
        refine ⟨cz _ (List.getElem_mem (by omega)),?_⟩
        simpa [List.getD, List.getElem?_eq_getElem (show j < zs.val.length by omega)] using ez j (by omega)
      simpa only [gz] using hv
  | succ n ih =>
    have hil : i < qs.val.length := by omega
    have hquery := hq qs.val[i] (List.getElem_mem hil)
    obtain ⟨a,zs1,flat1,hstep,ezs,eflat,ea⟩ := geometry_range_step start ⟨qs,i⟩ zs flat
      (by simpa using hil) (by simpa using hquery) (by omega) (by omega)
    have la : a.val.length = 5 := by simp
    have hz1 : zs1.val.length = i+1 := by simp [ezs,hz]
    have hf1 : flat1.val.length = 5*(i+1) := by simp [eflat,hf]; omega
    have ca : ∀ x ∈ a.val, CanonM31 x ∧ absM31 x ≠ 0 := by
      intro x hx
      obtain ⟨k,hk,hx⟩ := List.getElem_of_mem hx
      subst x
      exact ⟨(ea ⟨k,by omega⟩).1,(ea ⟨k,by omega⟩).2.2⟩
    have cf1 : ∀ x ∈ flat1.val, CanonM31 x := by
      intro x hx
      rw [eflat,List.mem_append] at hx
      exact hx.elim (cf x) (fun ha => (ca x ha).1)
    have nf1 : ∀ x ∈ flat1.val, absM31 x ≠ 0 := by
      intro x hx
      rw [eflat,List.mem_append] at hx
      exact hx.elim (nf x) (fun ha => (ca x ha).2)
    have cz1 : ∀ x ∈ zs1.val, CanonM31 x := by
      intro x hx
      rw [ezs,List.mem_append,List.mem_singleton] at hx
      exact hx.elim (cz x) (fun he => he ▸ (ea ⟨4,by decide⟩).1)
    have ef1 : ∀ j, j < i+1 → ∀ k : Fin 5,
        absM31 (flat1.val.getD (5*j+k.val) aspis_core.field.M31.ZERO) =
          geometryQueryModel (qs.val.getD j 0#u32) k := by
      intro j hj k
      by_cases hji : j < i
      · rw [eflat]
        have hb : 5*j+k.val < flat.val.length := by have := k.isLt; omega
        simpa [List.getD, List.getElem?_append, hb] using ef j hji k
      · have he : j = i := by omega
        subst j
        rw [eflat]
        have ek : 5*i+k.val-flat.val.length = k.val := by omega
        have hb : ¬5*i+k.val < flat.val.length := by omega
        simpa [List.getD,List.getElem?_append,hb,ek,geometryQueryModel,hquery,
          List.getElem?_eq_getElem hil] using (ea k).2.1
    have ez1 : ∀ j, j < i+1 → absM31 (zs1.val.getD j aspis_core.field.M31.ZERO) =
        geometryQueryModel (qs.val.getD j 0#u32) ⟨4,by decide⟩ := by
      intro j hj
      by_cases hji : j < i
      · rw [ezs]
        simpa [List.getD,List.getElem?_append,show j < zs.val.length by omega] using ez j hji
      · have he : j = i := by omega
        subst j
        rw [ezs]
        simpa [List.getD,List.getElem?_append,hz,geometryQueryModel,hquery,
          List.getElem?_eq_getElem hil] using (ea ⟨4,by decide⟩).2.1
    obtain ⟨g,hg,gs,lg,lz,eg,egz⟩ := ih (i+1) zs1 flat1 (by omega) hz1 hf1 cf1 nf1 cz1 ef1 ez1 (by omega)
    refine ⟨g,?_,gs,lg,lz,eg,egz⟩
    unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop at hg ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using hg

#print axioms geometry_query_model_valid
#print axioms geometry_iteration_refines
end AspisRefine
