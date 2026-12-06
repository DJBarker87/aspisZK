import AspisFinalDotViews

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

theorem final_dot_max_terms : MAX_TERMS = 4096#usize := by unfold MAX_TERMS; rfl

theorem final_eby_push_refines : P0ABSFact_EbyKDot_push := by
  intro d x k bd hn hx hk
  obtain ⟨d0,h0,b0,e0⟩ := final_dot_push_refines d.c0 x.c0 k d.count.val hn bd.2.1 hx.1 hk
  obtain ⟨d1,h1,b1,e1⟩ := final_dot_push_refines d.c1 x.c1 k d.count.val hn bd.2.2 hx.2 hk
  let inc := Usize.wrapping_add d.count 1#usize
  have ei : inc.val = d.count.val+1 := by
    simpa only [UScalar.ofNatCore_val_eq] using geometry_small_add d.count 1#usize (by
      change d.count.val+1 < 4294967296; omega)
  have hg : ¬d.count ≥ MAX_TERMS := by rw [final_dot_max_terms]; change ¬4096 ≤ d.count.val; omega
  refine ⟨⟨d0,d1,inc⟩,?_,ei,?_,?_⟩
  · simp [EbyKDot.push,hg,final_dot_from_wide,Array.index_usize,final_dot_checked k hk,
      core.result.Result.Insts.CoreOpsTry.branch,h0,h1,inc,bind_lift]
  · refine ⟨by simp only [ei]; omega,?_,?_⟩
    · simpa only [ei] using b0
    · simpa only [ei] using b1
  · change (⟨finalAbsDot d0,finalAbsDot d1⟩ : AspisWideTower.WideExact) = _
    rw [e0,e1]
    ext <;> simp [finalAbsEDot,absE]

theorem final_kby_push_refines : P0ABSFact_KbyKDot_push := by
  intro d x y bd hn hx hy
  obtain ⟨dot,hd,bb,ed⟩ := final_dot_push_refines d.dot x y d.count.val hn bd.2 hx hy
  let inc := Usize.wrapping_add d.count 1#usize
  have ei : inc.val = d.count.val+1 := by
    simpa only [UScalar.ofNatCore_val_eq] using geometry_small_add d.count 1#usize (by
      change d.count.val+1 < 4294967296; omega)
  have hg : ¬d.count ≥ MAX_TERMS := by rw [final_dot_max_terms]; change ¬4096 ≤ d.count.val; omega
  refine ⟨⟨dot,inc⟩,?_,ei,?_,ed⟩
  · simp [KbyKDot.push,hg,final_dot_checked x hx,final_dot_checked y hy,
      core.result.Result.Insts.CoreOpsTry.branch,hd,inc,bind_lift]
  · exact ⟨by simp only [ei]; omega,by simpa only [ei] using bb⟩

theorem final_eby_finish_refines : P0ABSFact_EbyKDot_finish := by
  intro d _
  obtain ⟨x,hx,cx,ex⟩ := final_dot_finish d.c0
  obtain ⟨y,hy,cy,ey⟩ := final_dot_finish d.c1
  obtain ⟨z,hz,cz,ez⟩ := wide_from_limbs_refines (⟨x,y⟩ : aspis_core.field.wide_exact.WideExact) ⟨cx,cy⟩
  refine ⟨z,?_,cz,?_⟩
  · simp [EbyKDot.finish,hx,hy,canonical.Q.limbs,finalQ,Array.index_usize,hz,core.option.Option.unwrap]
  · rw [ez,ex,ey]
    rfl

theorem final_kby_finish_refines : P0ABSFact_KbyKDot_finish := by
  intro d _
  obtain ⟨x,hx,cx,ex⟩ := final_dot_finish d.dot
  exact ⟨x,by simp [KbyKDot.finish,hx,final_dot_qm31_of],cx,ex⟩

theorem final_eby_new :
    ∃ d, EbyKDot.new = Result.ok d ∧ finalEDotBound d ∧ d.count.val = 0 ∧ finalAbsEDot d = 0 := by
  obtain ⟨d,hd,bd,ed⟩ := final_dot_new
  refine ⟨⟨d,d,0#usize⟩,?_,?_,rfl,?_⟩
  · simp [EbyKDot.new,hd]
  · exact ⟨by change (0:Nat) ≤ 4096; omega,bd,bd⟩
  · simp [finalAbsEDot,ed]

theorem final_kby_new :
    ∃ d, KbyKDot.new = Result.ok d ∧ finalKDotBound d ∧ d.count.val = 0 ∧ finalAbsDot d.dot = 0 := by
  obtain ⟨d,hd,bd,ed⟩ := final_dot_new
  exact ⟨⟨d,0#usize⟩,by simp [KbyKDot.new,hd],⟨by change (0:Nat) ≤ 4096; omega,bd⟩,rfl,ed⟩

/-- Exact complementary capacity branch, even for manually constructed states. -/
theorem final_eby_full_reject (d : EbyKDot) (x : aspis_core.field.wide_exact.WideExact)
    (k : aspis_core.field.QM31) (h : 4096 ≤ d.count.val) :
    EbyKDot.push d x k = Result.ok (.Err (),d) := by
  have hg : d.count ≥ MAX_TERMS := by rw [final_dot_max_terms]; exact h
  simp [EbyKDot.push,hg]

theorem final_kby_full_reject (d : KbyKDot) (x y : aspis_core.field.QM31)
    (h : 4096 ≤ d.count.val) : KbyKDot.push d x y = Result.ok (.Err (),d) := by
  have hg : d.count ≥ MAX_TERMS := by rw [final_dot_max_terms]; exact h
  simp [KbyKDot.push,hg]

#print axioms final_dot_max_terms
#print axioms final_eby_push_refines
#print axioms final_kby_push_refines
#print axioms final_eby_finish_refines
#print axioms final_kby_finish_refines
#print axioms final_eby_new
#print axioms final_kby_new
#print axioms final_eby_full_reject
#print axioms final_kby_full_reject
end AspisRefine
