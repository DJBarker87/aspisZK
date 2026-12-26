import Priv.P11.Transfer

noncomputable section
namespace V2.ZK.Concrete.DOnly
open Sound Sound.RO LinearMap Module Dependence Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (p : Points)
local notation "O" => blocks p
local notation "S₀" => StrictRank.spareD O
local notation "R₀" => StrictRank.allD O

theorem dimensions (h : 209 ≤ (helperMatrix p).rank) (d : 91 ≤ (maskW p).rank)
    (m : Minor (maskMatrix p) 319) :
    (maskMatrix p).rank = 319 ∧ (allMask p).rank = 320 ∧
      space p ⊓ ker T = range (maskMatrix p).mulVecLin := by
  have lo := lower _ m
  have hi := upper p h d
  have rise : (maskMatrix p).rank < (allMask p).rank := mask_strict p
  exact ⟨by omega,by omega,cancel _ _ T (mask_sub p) (mask_zero p) (mask_unit p)
    (show (allMask p).rank ≤ (maskMatrix p).rank + 1 by omega)⟩

theorem enough (onto : Function.Surjective (basisPair p))
    (h : 209 ≤ (helperMatrix p).rank) (d : 91 ≤ (maskW p).rank)
    (m : Minor (maskMatrix p) 319) :
    StrictRank.four O := by
  refine ⟨?_,(interval p onto h d).2.2.2⟩
  have zero : S₀ ≤ ker terminal := (StrictRank.sub _).trans (spare_zero p)
  have eq : R₀ ⊓ ker terminal = S₀ := by
    apply le_antisymm _ (le_inf le_sup_left zero)
    rintro x ⟨hx,tx⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    have tv : terminal v = 0 := by
      change terminal (u+v) = 0 at tx
      rwa [map_add,show terminal u = 0 from zero hu,zero_add] at tx
    obtain ⟨b,hb,eb⟩ := selectImage p (show record p v ∈ (range (O).selected).map (record p)
      from ⟨v,hv,rfl⟩)
    have tb : T b = 0 := (show T b = terminal v from congrArg Prod.snd eb).trans tv
    have mem : b ∈ range (maskMatrix p).mulVecLin := by
      rw [← (dimensions p h d m).2.2]
      exact ⟨hb,tb⟩
    obtain ⟨w,hw,ew⟩ := spareImage p
      (show record p v ∈ (range (maskMatrix p).mulVecLin).map (convertMask p) from ⟨b,mem,eb⟩)
    have vw : w = v := faithful p onto (congrArg Prod.fst ew)
    exact (S₀).add_mem hu (vw ▸ hw)
  let t := terminal.domRestrict R₀
  obtain ⟨z,_,one⟩ := constant_unit p
  have sur : Function.Surjective t := by
    intro a
    let x : R₀ := ⟨_,Submodule.mem_sup_right (mem_range_self (O).selected z)⟩
    exact ⟨a • x,by rw [map_smul,show t x = 1 from one,smul_eq_mul,mul_one]⟩
  have dim := finrank_range_add_finrank_ker t
  rw [range_eq_top.mpr sur,finrank_top,finrank_self] at dim
  have idim := finrank_range_of_inj (f := (R₀).subtype.domRestrict (ker t))
    (fun _ _ e => Subtype.ext (Subtype.ext e))
  have image : range ((R₀).subtype.domRestrict (ker t)) = S₀ := by
    rw [← eq]
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y.val.property,y.property⟩,
      fun hx => ⟨⟨⟨x,hx.1⟩,hx.2⟩,rfl⟩⟩
  rw [image] at idim
  exact dim.symm.trans (by rw [idim,add_comm])

variable (e : Fin orderF ≃ F) (node : Line₁ → M) (i : Trial.Pool)
local notation "a" => Trial.model e node i
local notation "pt" => Trial.pointsOf e node (Trial.remaining i)
theorem publication (hc : (a).circle ≠ none) (hs : (a).scan ≠ none)
    (ok : StrictRank.basis e i) (tr : Minor (traceMatrix pt) 119)
    (h : Minor (helperMatrix pt) 209) (d : Minor (maskW pt) 91)
    (m : Minor (maskMatrix pt) 319) :
    StrictRank.check e node i = .inr (some i) := by
  have b := helperPairOnto e node i ok
  obtain ⟨lo,hi,_⟩ := interval pt b (lower _ h) (lower _ d)
  exact (StrictRank.publishes _ _ _ _).mpr
    ⟨publish pt hc hs (exactRanks pt tr h d).1 lo hi,ok,
      enough pt b (lower _ h) (lower _ d) m,rfl⟩

#print axioms dimensions
#print axioms enough
#print axioms publication
end V2.ZK.Concrete.DOnly
