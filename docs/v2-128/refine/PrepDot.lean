import PrepBuild
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

def dotRaw (x : Quintic) (a b c d e : U32) :=
  U64.wrapping_add
    (fold64 (U64.wrapping_add (U64.wrapping_add (wide (limb x 0) a)
      (wide (limb x 1) b)) (wide (limb x 2) c)))
    (fold64 (U64.wrapping_add (wide (limb x 3) d) (wide (limb x 4) e)))

def dotValue (x : Quintic) (a b c d e : M) :=
  absM31 (limb x 0)*a + absM31 (limb x 1)*b + absM31 (limb x 2)*c +
    (absM31 (limb x 3)*d + absM31 (limb x 4)*e)

theorem dot_fit {x : Quintic} (hx : CanonF x) {a b c d e : U32}
    (ha : CanonM31 a) (hb : CanonM31 b) (hc : CanonM31 c) (hd : CanonM31 d) (he : CanonM31 e) :
    Fits (dotRaw x a b c d e) cap
      (dotValue x (absM31 a) (absM31 b) (absM31 c) (absM31 d) (absM31 e)) := by
  obtain ⟨x0,x1,x2,x3,x4⟩ := hx
  have left := fold_fit (sum_fit (sum_fit (product_fit x0 ha) (product_fit x1 hb)
    (by decide)) (product_fit x2 hc) (by decide))
  have right := fold_fit (sum_fit (product_fit x3 hd) (product_fit x4 he) (by decide))
  exact widen (sum_fit left right (by decide)) (by decide)

theorem prepared_dot_product (x : Quintic) (a b c d e : M) :
    eval5 (dotValue x a (6*e) (6*d) (6*c) (6*b))
      (dotValue x b (a+e) (d+6*e) (c+6*d) (b+6*c))
      (dotValue x c b (a+e) (d+6*e) (c+6*d))
      (dotValue x d c b (a+e) (d+6*e))
      (dotValue x e d c b (a+e)) =
        absF x * eval5 a b c d e := by
  rw [absF,← eval5_mul]
  unfold dotValue
  congr 1 <;> ring

theorem scale_g (x : Decic) (y : Quintic) (hx : CanonG x) (hy : CanonF y) :
    ∃ z, Decic.mul_f x y = Result.ok z ∧ CanonG z ∧
      absG z = absG x * algebraMap F G (absF y) := by
  obtain ⟨a,ea,ca,ra⟩ := f_mul _ _ hx.1 hy
  obtain ⟨b,eb,cb,rb⟩ := f_mul _ _ hx.2 hy
  refine ⟨⟨a,b⟩,by simp only [Decic.mul_f,ea,eb,bind_ok],⟨ca,cb⟩,?_⟩
  simp only [absG,ra,rb,map_mul]
  ring

#print axioms dot_fit
#print axioms prepared_dot_product
#print axioms scale_g
end
end V2.Refine
