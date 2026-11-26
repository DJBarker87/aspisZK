import AspisPrivacyCertificate62t23
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PrivacyGame PrivacyGame.Chain PTOP.AspisPrivacyCertificate51P
set_option autoImplicit false
/-- The weighted game mass is independent of the chosen finite enumerations.
All instance equalities are symbolic, including the full experiment carrier. -/
theorem weightK_mass_enum62 {A B C : Type} {N : Nat}
    (ia ja : Fintype A) (ib jb : Fintype B)
    (ix jx : Fintype (Space A B C N)) (mu : C → ℚ) (e : Space A B C N → Prop) :
    @mass (Space A B C N) ix (@weightK51 A B C ia ib N mu) e =
      @mass (Space A B C N) jx (@weightK51 A B C ja jb N mu) e := by
  have ea : ia = ja := Subsingleton.elim _ _
  have eb : ib = jb := Subsingleton.elim _ _
  have ex : ix = jx := Subsingleton.elim _ _
  cases ea
  cases eb
  cases ex
  rfl
#print axioms weightK_mass_enum62
end PTOP.AspisPrivacyCertificate62
