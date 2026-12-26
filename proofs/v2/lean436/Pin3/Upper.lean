import Priv.P11.Publication

noncomputable section
namespace V2.ZK.Concrete.DOnly
open Sound LinearMap Module Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

/-- The two fold challenges for D differ from the helper test. To bound the
rank at that point we only need the front 91-minor. -/
theorem upperFromFront (p : Points) (d : 91 ≤ (maskW p).rank) :
    (allMask p).rank ≤ 320 := by
  let a := front.domRestrict (ambient p)
  have ontoA : Function.Surjective a := by
    intro b
    obtain ⟨x,hx,h⟩ := (show b ∈ (ambient p).map front by rw [frontOnto p d]; trivial)
    exact ⟨⟨x,hx⟩,h⟩
  obtain ⟨s,hs⟩ := a.exists_rightInverse_of_surjective (range_eq_top.mpr ontoA)
  let f : space p →ₗ[F] ambient p :=
    (assemble.domRestrict (space p)).codRestrict _ fun x => inside p ⟨_,x.property,rfl⟩
  let mix := f.coprod s
  let pr := (project p).restrictScalars F
  let re := (LinearMap.fst F F F).comp pairEquiv.symm.toLinearMap
  let early : Fin 203 → Fin 209 := fun i =>
    ⟨if i.val < 198 then i.val else i.val + 6, by split <;> omega⟩
  let keepEarly : ambient p →ₗ[F] V G 203 :=
    LinearMap.pi fun i => (LinearMap.proj (early i)).comp pr
  let keepReal : ambient p →ₗ[F] V F 6 :=
    LinearMap.pi fun i => re.comp ((LinearMap.proj (ix i)).comp pr)
  let packed := (keepEarly.prod keepReal).comp mix
  have inj : Function.Injective packed := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x,b⟩ hz
    let y := mix (x,b)
    have low : keepEarly y = 0 := congrArg Prod.fst hz
    have high : keepReal y = 0 := congrArg Prod.snd hz
    have zero (k : Fin 209) (h : k.val < 198) : project p y k = 0 := by
      have e : early ⟨k.val,by omega⟩ = k := Fin.ext (ite_eq_left h)
      rw [← e]
      exact congrFun low _
    have fy : a y = 0 := by
      funext i
      change im (read i.val y.val) = 0
      rw [lowZero zero, map_zero]
    have obs : (front.prod (tail p)) (assemble x.val) = 0 :=
      real p ⟨_,x.property,rfl⟩
    have fx : a (f x) = 0 := congrArg Prod.fst obs
    have sb : a (s b) = b := LinearMap.congr_fun hs b
    change a (f x + s b) = 0 at fy
    rw [map_add,fx,sb,zero_add] at fy
    have ye : y = f x := by
      change f x + s b = _
      rw [fy,map_zero,add_zero]
    have ty : tail p y.val = 0 := by
      rw [ye]
      exact congrArg Prod.snd obs
    have yz : y = 0 := by
      apply injective p
      refine Eq.trans ?_ (map_zero (project p)).symm
      funext k
      by_cases h : k.val < 198
      · exact zero k h
      by_cases h' : k.val < 204
      · let i : Fin 6 := ⟨k.val-198,by omega⟩
        have e : ix i = k := Fin.ext (by simp only [ix,i]; omega)
        rw [← e]
        apply pairEquiv.symm.injective
        refine Eq.trans ?_ (map_zero pairEquiv.symm).symm
        exact Prod.ext (congrFun high i) (congrFun ty i)
      · let i : Fin 203 := ⟨k.val-6,by omega⟩
        have e : early i = k := Fin.ext (by simp only [early,i]; split <;> omega)
        rw [← e]
        exact congrFun low i
    have eq : assemble x.val = 0 := congrArg Subtype.val (ye.symm.trans yz)
    exact Prod.ext (Subtype.ext (inject (eq.trans (map_zero assemble).symm))) fy
  have dim := Submodule.finrank_le (range packed)
  rw [finrank_range_of_inj inj, Module.finrank_prod, Module.finrank_prod] at dim
  have dg : finrank F (V G 203) = 406 := by
    rw [← finrank_mul_finrank F G, extension, finrank_pi, Fintype.card_fin]
  rw [dg,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at dim
  change finrank F (space p) ≤ 320
  omega

#print axioms upperFromFront
end V2.ZK.Concrete.DOnly
