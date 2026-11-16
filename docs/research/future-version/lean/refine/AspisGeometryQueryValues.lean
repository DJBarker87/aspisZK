import AspisGeometryFastDomainCases
import AspisGeometryNoWrap

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder AspisV7ExactOneFoldDomains
open AspisWide.FinalEncoder AspisR1.SecondFoldRestoration

theorem geometry_model_line_z (u : Fin 65536) :
    2 * (storedFirstLineX18 (AspisR1.childIndex u 0))^2-1 = (x2 (K := M31Exact) u) := by
  simpa only [x2, geometry_base_map, AspisCircleTensorBinding.doubledFactor,
    pow_one, AspisR1.childIndex, AspisV5ComponentCConcreteFoldLinearity.childIndex] using
    AspisR1.storedLine18_t2_slot0 u

/-- Values in the precise source order. The indices are checked numerical
representatives of the two emitted floor-to-four addresses. -/
theorem geometry_query_values_refines (u : Usize) (hu : u.val < 262144) :
    let parent : Fin 65536 := ⟨u.val/4, by omega⟩
    let lo := Usize.ofNatCore (4*(u.val/4)) (by
      have := geometry_word_size_lower; omega)
    let hi := Usize.ofNatCore (4*(u.val/4)+3) (by
      have := geometry_word_size_lower; omega)
    ∃ p lx ly lz,
      aspis_r1_cost_probe.fast_domain.fibre_point u = Result.ok p ∧
      aspis_r1_cost_probe.fast_domain.line_node lo = Result.ok lx ∧
      aspis_r1_cost_probe.fast_domain.line_node hi = Result.ok ly ∧
      (do
        let s ← aspis_core.field.M31.mul lx lx
        let d ← aspis_core.field.M31.double s
        aspis_core.field.M31.sub d aspis_core.field.M31.ONE) = Result.ok lz ∧
      ∀ j : Fin 5,
        let v := match j.val with
          | 0 => p.x | 1 => p.y | 2 => lx | 3 => ly | _ => lz
        CanonM31 v ∧ absM31 v = modelGeometry ⟨u.val,hu⟩ j ∧ absM31 v ≠ 0 := by
  dsimp only
  let parent : Fin 65536 := ⟨u.val/4, by omega⟩
  let lo := Usize.ofNatCore (4*(u.val/4)) (by have := geometry_word_size_lower; omega)
  let hi := Usize.ofNatCore (4*(u.val/4)+3) (by have := geometry_word_size_lower; omega)
  have hlo : lo.val < 262144 := by simp only [lo, Usize.ofNatCore_val_eq]; omega
  have hhi : hi.val < 262144 := by simp only [hi, Usize.ofNatCore_val_eq]; omega
  obtain ⟨p,hp,cx,cy,ex,ey⟩ := geometry_fibre_point_refines u hu
  obtain ⟨lx,hx,clx,elx⟩ := geometry_line_node_refines lo hlo
  obtain ⟨ly,hy,cly,ely⟩ := geometry_line_node_refines hi hhi
  obtain ⟨lz,hz,clz,elz⟩ := geometry_line_arithmetic lx clx
  have fx : absM31 lx = x0 (K := M31Exact) parent := by
    rw [elx]
    simp only [x0, geometry_base_map]
    apply congrArg storedFirstLineX18
    apply Fin.ext
    simp only [lo, Usize.ofNatCore_val_eq, AspisR1.childIndex,
      AspisV5ComponentCConcreteFoldLinearity.childIndex, parent, Fin.val_zero, add_zero]
  have fy : absM31 ly = -x1 (K := M31Exact) parent := by
    rw [ely, ← model_geometry_line_y parent]
    apply congrArg storedFirstLineX18
    apply Fin.ext
    simp only [hi, Usize.ofNatCore_val_eq, AspisR1.childIndex,
      AspisV5ComponentCConcreteFoldLinearity.childIndex, parent, Fin.val_ofNat]
    rfl
  have fz : absM31 lz = x2 (K := M31Exact) parent := by
    rw [elz, fx]
    simpa only [x0, geometry_base_map] using geometry_model_line_z parent
  refine ⟨p,lx,ly,lz,hp,hx,hy,hz,?_⟩
  intro j
  have hn := model_geometry_nonzero (⟨u.val,hu⟩ : Fin 262144) j
  rcases j with ⟨j,hj⟩
  interval_cases j <;> simp only [modelGeometry] at hn ⊢
  · exact ⟨cx,ex,by rw [ex]; exact hn⟩
  · exact ⟨cy,ey,by rw [ey]; exact hn⟩
  · exact ⟨clx,fx,by rw [fx]; exact hn⟩
  · exact ⟨cly,fy,by rw [fy]; exact hn⟩
  · exact ⟨clz,fz,by rw [fz]; exact hn⟩

#print axioms geometry_model_line_z
#print axioms geometry_query_values_refines
end AspisRefine
