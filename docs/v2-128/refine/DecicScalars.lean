import Norm
import Sums
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

theorem add_f (x : Decic) (y : Quintic) (hx : CanonG x) (hy : CanonF y) :
    ∃ z, Decic.add_f x y = Result.ok z ∧ CanonG z ∧
      absG z = absG x + algebraMap F G (absF y) := by
  obtain ⟨a,ea,ca,ra⟩ := f_add _ _ hx.1 hy
  refine ⟨⟨a,x.hi⟩,by simp only [Decic.add_f,ea,bind_ok],⟨ca,hx.2⟩,?_⟩
  simp only [absG,ra,map_add]
  ring

theorem sub_f (x : Decic) (y : Quintic) (hx : CanonG x) (hy : CanonF y) :
    ∃ z, Decic.sub_f x y = Result.ok z ∧ CanonG z ∧
      absG z = absG x - algebraMap F G (absF y) := by
  obtain ⟨a,ea,ca,ra⟩ := f_sub _ _ hx.1 hy
  refine ⟨⟨a,x.hi⟩,by simp only [Decic.sub_f,ea,bind_ok],⟨ca,hx.2⟩,?_⟩
  simp only [absG,ra,map_sub]
  ring

theorem scale_base_g (x : Decic) (y : U32) (hx : CanonG x) (hy : CanonM31 y) :
    ∃ z, Decic.mul_m31 x y = Result.ok z ∧ CanonG z ∧
      absG z = absG x * algebraMap F G (algebraMap M F (absM31 y)) := by
  obtain ⟨a,ea,ca,ra⟩ := scale _ _ hx.1 hy
  obtain ⟨b,eb,cb,rb⟩ := scale _ _ hx.2 hy
  refine ⟨⟨a,b⟩,by simp only [Decic.mul_m31,ea,eb,bind_ok],⟨ca,cb⟩,?_⟩
  simp only [absG,ra,rb,map_mul]
  ring

#print axioms add_f
#print axioms sub_f
#print axioms scale_base_g
end
end V2.Refine
