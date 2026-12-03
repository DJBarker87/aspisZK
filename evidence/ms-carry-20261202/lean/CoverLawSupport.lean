import CoverPositiveTape
import FiniteRestOracle

/-! Support transport includes zero-weight entries, matching the existing
budget hypotheses. Oracle-table coordinates all belong to uniformLaw support. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open HonestCall ManySpend.FiniteLaw
set_option autoImplicit false

 theorem mem_support_iff {X : Type} (L : Law X) (x : X) :
    x ∈ support L ↔ ∃ w, (x,w) ∈ L.weights := by
  simp only [support, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨y,w⟩, hm, he⟩
    subst x
    exact ⟨w,hm⟩
  · rintro ⟨w,hm⟩
    exact ⟨(x,w),hm,rfl⟩

 theorem mem_support_uniform {X : Type} [Fintype X] [Nonempty X] (x : X) :
    x ∈ support (uniformLaw X) := by
  obtain ⟨w,hw,_⟩ := positive_uniform x
  exact (mem_support_iff _ _).mpr ⟨w,hw⟩

 theorem mem_support_push {X Y : Type} (L : Law X) (f : X → Y) (y : Y) :
    y ∈ support (push L f) ↔ ∃ x ∈ support L, f x = y := by
  rw [mem_support_iff]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨⟨x,v⟩,hx,he⟩ := List.mem_map.mp hw
    exact ⟨x,(mem_support_iff _ _).mpr ⟨v,hx⟩,congrArg Prod.fst he⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,hw⟩ := (mem_support_iff _ _).mp hx
    exact ⟨w,List.mem_map.mpr ⟨(x,w),hw,rfl⟩⟩

 theorem mem_support_bind {X Y : Type} (L : Law X) (f : X → Law Y) (y : Y) :
    y ∈ support (bind L f) ↔ ∃ x ∈ support L, y ∈ support (f x) := by
  rw [mem_support_iff]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨⟨x,u⟩,hx,hy⟩ := List.mem_flatMap.mp hw
    obtain ⟨⟨z,v⟩,hz,he⟩ := List.mem_map.mp hy
    have zy : z = y := congrArg Prod.fst he
    subst y
    exact ⟨x,(mem_support_iff _ _).mpr ⟨u,hx⟩,(mem_support_iff _ _).mpr ⟨v,hz⟩⟩
  · rintro ⟨x,hx,hy⟩
    obtain ⟨u,hu⟩ := (mem_support_iff _ _).mp hx
    obtain ⟨v,hv⟩ := (mem_support_iff _ _).mp hy
    exact ⟨u*v,List.mem_flatMap.mpr ⟨(x,u),hu,List.mem_map.mpr ⟨(y,v),hv,rfl⟩⟩⟩

end ManySpend.Cover
end
#print axioms ManySpend.Cover.mem_support_uniform
#print axioms ManySpend.Cover.mem_support_push
#print axioms ManySpend.Cover.mem_support_bind
