import AspisSemanticMaskScatter
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_core.state_only_hiding

noncomputable def coefficientView (a : MaskCoefficients) : Fin 27 → QM31Exact :=
  fun j => absQM31 (arrayAt a ⟨j.val,by have := j.isLt; scalar_tac⟩)

/-- Mathematical sequential overwrites; no emitted arithmetic is evaluated. -/
noncomputable def scatterApply (terms : List (Fin 27 × QM31Exact))
    (f : Fin 27 → QM31Exact) : Fin 27 → QM31Exact :=
  terms.foldl (fun f t j => if j = t.1 then t.2 else f j) f

noncomputable def c1ScatterTerms (a : Array aspis_core.field.QM31 16#usize) :
    List (Fin 27 × QM31Exact) := List.ofFn (fun c : Fin 16 =>
      (R0P.Mask.factorExponent c,
        exactMaskBasis ⟨c.val%4, Nat.mod_lt _ (by decide)⟩ *
          absQM31 (arrayAt a ⟨c.val,by have := c.isLt; scalar_tac⟩)))

/-- Complete bounded source scatter, with an arbitrary initial coefficient array. -/
theorem mask_scatter_c1_loop (a : Array aspis_core.field.QM31 16#usize)
    (coeff : MaskCoefficients) (s e : Usize) (he : e.val ≤ 16)
    (ha : ∀ j, CanonQM31 (arrayAt a j))
    (hc : ∀ j, CanonQM31 (arrayAt coeff j)) :
    ∃ b, state_only_selected_mask_value_loop0 {start:=s, «end»:=e} a coeff = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      coefficientView b = scatterApply
        ((c1ScatterTerms a).drop s.val |>.take (e.val-s.val)) (coefficientView coeff) := by
  have hlen : (c1ScatterTerms a).length = 16 := by simp only [c1ScatterTerms, List.length_ofFn]
  by_cases hs : s.val < e.val
  · obtain ⟨t,b,ht,hbody,eb,cb⟩ := mask_scatter_c1_step a coeff s e hs he ha
    obtain ⟨out,hout,cout,eout⟩ := mask_scatter_c1_loop a b t e he ha (cb hc)
    refine ⟨out,?_,cout,?_⟩
    · unfold state_only_selected_mask_value_loop0
      rw [loop.eq_1]
      simp only [Aeneas.Std.uncurry,hbody,bind_ok]
      exact hout
    · rw [eout]
      have hdrop := List.drop_eq_getElem_cons (l := c1ScatterTerms a) (i := s.val)
        (by omega)
      have hcount : e.val-s.val = (e.val-t.val)+1 := by omega
      have hsucc : s.val+1 = t.val := by omega
      rw [hdrop,hcount,List.take_succ_cons]
      simp only [scatterApply,List.foldl_cons]
      rw [hsucc]
      congr 1
      funext j
      change absQM31 (arrayAt b _) = _
      rw [eb]
      simp only [c1ScatterTerms,List.getElem_ofFn]
      have hj : (j = R0P.Mask.factorExponent ⟨s.val,by omega⟩) ↔
          j.val = (R0P.Mask.factorExponent ⟨s.val,by omega⟩).val := Fin.ext_iff
      simp only [hj]
      rfl
  · refine ⟨coeff,?_,hc,?_⟩
    · have hn := usize_range_next_ge s e (by omega)
      unfold state_only_selected_mask_value_loop0
      rw [loop.eq_1]
      simp only [Aeneas.Std.uncurry,state_only_selected_mask_value_loop0.body,
        hn,bind_ok]
    · simp [show e.val-s.val = 0 from by omega,scatterApply]
termination_by e.val-s.val
decreasing_by omega

noncomputable def onlyScatterTerms (a : Array aspis_core.field.QM31 10#usize) :
    List (Fin 27 × QM31Exact) := List.ofFn (fun c : Fin 10 =>
      (R0P.Mask.maskOnlyFactorExponent c,
        exactMaskBasis ⟨c.val%4, Nat.mod_lt _ (by decide)⟩ *
          absQM31 (arrayAt a ⟨c.val,by have := c.isLt; scalar_tac⟩)))

/-- Complete bounded source scatter, with an arbitrary initial coefficient array. -/
theorem mask_scatter_only_loop (a : Array aspis_core.field.QM31 10#usize)
    (coeff : MaskCoefficients) (s e : Usize) (he : e.val ≤ 10)
    (ha : ∀ j, CanonQM31 (arrayAt a j))
    (hc : ∀ j, CanonQM31 (arrayAt coeff j)) :
    ∃ b, state_only_selected_mask_value_loop1 {start:=s, «end»:=e} a coeff = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      coefficientView b = scatterApply
        ((onlyScatterTerms a).drop s.val |>.take (e.val-s.val)) (coefficientView coeff) := by
  have hlen : (onlyScatterTerms a).length = 10 := by simp only [onlyScatterTerms, List.length_ofFn]
  by_cases hs : s.val < e.val
  · obtain ⟨t,b,ht,hbody,eb,cb⟩ := mask_scatter_only_step a coeff s e hs he ha
    obtain ⟨out,hout,cout,eout⟩ := mask_scatter_only_loop a b t e he ha (cb hc)
    refine ⟨out,?_,cout,?_⟩
    · unfold state_only_selected_mask_value_loop1
      rw [loop.eq_1]
      simp only [Aeneas.Std.uncurry,hbody,bind_ok]
      exact hout
    · rw [eout]
      have hdrop := List.drop_eq_getElem_cons (l := onlyScatterTerms a) (i := s.val)
        (by omega)
      have hcount : e.val-s.val = (e.val-t.val)+1 := by omega
      have hsucc : s.val+1 = t.val := by omega
      rw [hdrop,hcount,List.take_succ_cons]
      simp only [scatterApply,List.foldl_cons]
      rw [hsucc]
      congr 1
      funext j
      change absQM31 (arrayAt b _) = _
      rw [eb]
      simp only [onlyScatterTerms,List.getElem_ofFn]
      have hj : (j = R0P.Mask.maskOnlyFactorExponent ⟨s.val,by omega⟩) ↔
          j.val = (R0P.Mask.maskOnlyFactorExponent ⟨s.val,by omega⟩).val := Fin.ext_iff
      simp only [hj]
      rfl
  · refine ⟨coeff,?_,hc,?_⟩
    · have hn := usize_range_next_ge s e (by omega)
      unfold state_only_selected_mask_value_loop1
      rw [loop.eq_1]
      simp only [Aeneas.Std.uncurry,state_only_selected_mask_value_loop1.body,
        hn,bind_ok]
    · simp [show e.val-s.val = 0 from by omega,scatterApply]
termination_by e.val-s.val
decreasing_by omega

#print axioms mask_scatter_c1_loop
#print axioms mask_scatter_only_loop
end AspisRefine.Semantic
