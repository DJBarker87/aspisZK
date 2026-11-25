import FieldInstance54a
import ComposeArithmetic22P

/-! Pass 37 (FieldInstanceVb): the pivot-chain copy of FieldInstance54b (CanonicalWords18 / canonicalRep22 of ComposeArithmetic18P / 22P, which are distinct constants from the old chain's).  Field pass 54 original text: (FieldInstance54b).  NEW file.  Instances over the literal QM31 / wide field of FieldInstance54a of the
structures compose_final52 takes as instance data: the prime subfield base (the image of M31, card p), CanonicalWords18,
TowerBasis, the bijection ext : E5 = Fin 8 -> Fin p ≃ WideE, and the representation canonicalRep22 they determine. -/
noncomputable section
open scoped BigOperators
namespace FieldInstanceVb
open FieldInstance54
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.LinkModel
set_option autoImplicit false
set_option maxHeartbeats 800000
local infix:25 " ≃ₑ " => _root_.Equiv

/-- The embedding M31 -> QM31 (a, 0, 0, 0). -/
def embed : M31 →+* QM31 := (algebraMap CM31 QM31).comp (algebraMap M31 CM31)

@[simp] theorem embed_rere (t : M31) : (embed t).re.re = t := by simp [embed]
@[simp] theorem embed_reim (t : M31) : (embed t).re.im = 0 := by simp [embed]
@[simp] theorem embed_im (t : M31) : (embed t).im = 0 := by simp [embed]

theorem embed_injective : Function.Injective embed := fun a b h => by
  have := congrArg (fun z : QM31 => z.re.re) h
  simpa using this

/-- The prime subfield of QM31: the image of M31. -/
def baseF : Subfield QM31 := embed.fieldRange

theorem mem_baseF (x : QM31) : x ∈ baseF ↔ ∃ t, embed t = x := by
  simp [baseF, RingHom.mem_fieldRange]

def toBase (t : M31) : baseF := ⟨embed t, (mem_baseF _).2 ⟨t, rfl⟩⟩

def baseEquiv : _root_.Equiv M31 baseF :=
  Equiv.ofBijective toBase ⟨fun a b h => embed_injective (congrArg Subtype.val h),
    fun y => by obtain ⟨t, ht⟩ := (mem_baseF _).1 y.2; exact ⟨t, Subtype.ext ht⟩⟩

theorem baseEquiv_val (t : M31) : ((baseEquiv t : baseF) : QM31) = embed t := rfl

/-- |base| = p. -/
theorem base_card : Nat.card baseF = P := by
  rw [← Nat.card_congr baseEquiv]; exact Nat.card_zmod P

/-! CanonicalWords18 -/

theorem m31Res_cast (w : Fin P) : (m31Res w : M31) = ((w.val : ℕ) : M31) := by
  have h : (m31Res w).val = w.val := rfl
  rw [← h]; exact (ZMod.natCast_zmod_val (m31Res w)).symm

def words54 : CanonicalWords18 baseF where
  decode := m31Res.toEquiv.trans baseEquiv
  value w := by
    change embed (m31Res w) = ((w.val : ℕ) : QM31)
    exact (congrArg embed (m31Res_cast w)).trans (by simp)

/-! TowerBasis -/

def limb (x : QM31) : Fin 4 → M31 := ![x.re.re, x.re.im, x.im.re, x.im.im]

def limbEquiv : QM31 ≃+ (Fin 4 → M31) where
  toFun := limb
  invFun v := ⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩⟩
  left_inv x := by apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp [limb]
  right_inv v := by funext i; fin_cases i <;> simp [limb]
  map_add' x y := by funext i; fin_cases i <;> simp [limb]

def baseAdd : M31 ≃+ baseF :=
  { baseEquiv with
    map_add' := fun a b => Subtype.ext (by
      change embed (a + b) = embed a + embed b
      exact map_add embed a b) }

def coords54 : QM31 ≃+ (Fin 4 → baseF) :=
  limbEquiv.trans (AddEquiv.piCongrRight (fun _ => baseAdd))

theorem coords54_val (x : QM31) (i : Fin 4) : ((coords54 x i : baseF) : QM31) = embed (limb x i) := by
  rfl

def imagI : QM31 := ⟨⟨0, 1⟩, 0⟩
def basis54 : Fin 4 → QM31 := ![1, imagI, wideU, imagI * wideU]

theorem limb_mul_embed (t : M31) (x : QM31) (i : Fin 4) : limb (embed t * x) i = t * limb x i := by
  fin_cases i <;> simp [limb]

def tower54 : TowerBasis baseF where
  coords := coords54
  base_linear := by
    intro a x i
    obtain ⟨t, ht⟩ := (mem_baseF _).1 a.2
    apply Subtype.ext
    have ha : (a : QM31) = embed t := ht.symm
    rw [coords54_val, Subfield.coe_mul, coords54_val, ha, limb_mul_embed, map_mul]
  basis := basis54
  reconstruct := by
    intro x
    rw [Fin.sum_univ_four]
    simp only [coords54_val, basis54]
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      simp [limb, imagI, wideU]
  embedded := by
    intro a i
    obtain ⟨t, ht⟩ := (mem_baseF _).1 a.2
    apply Subtype.ext
    rw [coords54_val]
    by_cases hi : i = 0
    · subst hi; simp [limb, ← ht]
    · simp only [hi, ite_false]
      fin_cases i <;> simp_all [limb, ← ht]
  basis_zero := rfl

/-- ext : E5 = Fin 8 -> Fin p ≃ the wide field E (limbs c0.c0.a ... c1.c1.b, as decode8 of wide_exact.rs). -/
def ext54 : (Fin 8 → Fin 2147483647) ≃ₑ WideE := wideLimbEquiv

theorem coords54_symm (f : Fin 4 → baseF) : coords54.symm f =
    ⟨⟨baseEquiv.symm (f 0), baseEquiv.symm (f 1)⟩, ⟨baseEquiv.symm (f 2), baseEquiv.symm (f 3)⟩⟩ := rfl

/-- The representation fixed by words54 and tower54 is the literal Rust limb map. -/
theorem rep54 (q : Fin 4 → Fin 2147483647) : canonicalRep22 baseF words54 tower54 q = limbsToQM31 q := by
  change coords54.symm (fun i => words54.decode (q i)) = _
  rw [coords54_symm]
  have key : ∀ y : Fin 2147483647, baseEquiv.symm (words54.decode y) = m31Res y :=
    fun y => baseEquiv.symm_apply_apply (m31Res y)
  simp only [key]
  rfl

#print axioms words54
#print axioms tower54
#print axioms rep54
#print axioms base_card
end FieldInstanceVb
end
