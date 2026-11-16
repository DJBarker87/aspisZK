import AspisAbsField
import AspisV8R19.SamplerFieldDecode

/-! The sampler's field construction and canonicalisation, for arbitrary u32
limbs. Positional-rank division remains a separate obligation. -/
set_option autoImplicit false
namespace AspisRefine.SamplerDecode
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open AspisV8R19.SamplerFieldDecode

def modP (x : U32) : U32 := ⟨x.bv % aspis_core.field.P.bv⟩
def canonQ (x : aspis_core.field.QM31) : aspis_core.field.QM31 :=
  ⟨⟨modP x.c0.a, modP x.c0.b⟩, ⟨modP x.c1.a, modP x.c1.b⟩⟩

theorem rem_P (x : U32) : (x % aspis_core.field.P : Result U32) = .ok (modP x) := by
  change UScalar.rem x aspis_core.field.P = _
  simp [UScalar.rem, aspis_core.field.P, modP]

theorem modP_val (x : U32) : (modP x).val = x.val % P := by
  change (x.bv % aspis_core.field.P.bv).toNat = x.val % P
  rw [BitVec.toNat_umod]
  change x.val % aspis_core.field.P.val = x.val % P
  have hp : aspis_core.field.P.val = P := by unfold aspis_core.field.P; decide
  rw [hp]

theorem modP_canon (x : U32) : CanonM31 (modP x) := by
  unfold CanonM31
  rw [modP_val]
  exact Nat.mod_lt _ (by decide)

theorem abs_modP (x : U32) : absM31 (modP x) = absM31 x := by
  simp only [absM31, modP_val]
  exact ZMod.natCast_mod x.val P

theorem canonical_qm31_total (x : aspis_core.field.QM31) :
    aspis_core.field.wide_exact.canonical_qm31 x = .ok (canonQ x) := by
  simp [aspis_core.field.wide_exact.canonical_qm31,
    aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call,
    rem_P, canonQ]

theorem canonQ_canon (x : aspis_core.field.QM31) : CanonQM31 (canonQ x) :=
  ⟨⟨modP_canon _, modP_canon _⟩, ⟨modP_canon _, modP_canon _⟩⟩

theorem abs_canonQ (x : aspis_core.field.QM31) : absQM31 (canonQ x) = absQM31 x := by
  simp [absQM31, absCM31, canonQ, abs_modP]

theorem from_qm31_total (x : aspis_core.field.QM31) :
    aspis_core.field.wide_exact.WideExact.from_qm31 x =
      .ok ⟨canonQ x, aspis_core.field.QM31.ZERO⟩ := by
  simp [aspis_core.field.wide_exact.WideExact.from_qm31, canonical_qm31_total]

theorem wide_new_total (x y : aspis_core.field.QM31) :
    aspis_core.field.wide_exact.WideExact.new x y = .ok ⟨canonQ x, canonQ y⟩ := by
  simp [aspis_core.field.wide_exact.WideExact.new, canonical_qm31_total]

/-- Abstracting the canonicalisation retains every field coordinate. -/
theorem abs_wide_new (x y : aspis_core.field.QM31) :
    absE ⟨canonQ x, canonQ y⟩ = (⟨absQM31 x, absQM31 y⟩ : AspisWideTower.WideExact) := by
  simp [absE, abs_canonQ]


abbrev Digits := Aeneas.Std.Array U32 8#usize

def limb (ds : Digits) (i : Fin 8) : U32 := ds.val[i.val]'(by simpa using i.isLt)

theorem index8 (ds : Digits) (i : Usize) (hi : i.val < 8) :
    Array.index_usize ds i = .ok (limb ds ⟨i.val, hi⟩) := by
  have hl : i.val < ds.val.length := by simpa using hi
  simp [Array.index_usize, limb, List.getElem?_eq_getElem hl]

def lowQ (ds : Digits) : aspis_core.field.QM31 :=
  ⟨⟨limb ds 0, limb ds 1⟩, ⟨limb ds 2, limb ds 3⟩⟩
def highQ (ds : Digits) : aspis_core.field.QM31 :=
  ⟨⟨limb ds 4, limb ds 5⟩, ⟨limb ds 6, limb ds 7⟩⟩

theorem decode8_total (ds : Digits) :
    aspis_r1_cost_probe.sampler.decode8 ds = .ok ⟨canonQ (lowQ ds), canonQ (highQ ds)⟩ := by
  simp [aspis_r1_cost_probe.sampler.decode8, index8, aspis_core.field.CM31.new,
    wide_new_total, lowQ, highQ]

/-- Equality to the existing mathematical four-limb decoders in both wide
coordinates. No canonicality restriction on the eight u32 inputs is needed. -/
theorem decode8_abs (ds : Digits) :
    absE ⟨canonQ (lowQ ds), canonQ (highQ ds)⟩ =
      (⟨decode4 (limb ds 0).val (limb ds 1).val (limb ds 2).val (limb ds 3).val,
         decode4 (limb ds 4).val (limb ds 5).val (limb ds 6).val (limb ds 7).val⟩ :
       AspisWideTower.WideExact) := by
  rw [abs_wide_new]
  rfl



def limb4 (ds : Aeneas.Std.Array U32 4#usize) (i : Fin 4) : U32 :=
  ds.val[i.val]'(by simpa using i.isLt)

theorem index4 (ds : Aeneas.Std.Array U32 4#usize) (i : Usize) (hi : i.val < 4) :
    Array.index_usize ds i = .ok (limb4 ds ⟨i.val, hi⟩) := by
  have hl : i.val < ds.val.length := by simpa using hi
  simp [Array.index_usize, limb4, List.getElem?_eq_getElem hl]

/-- Exact field-decoder bridge for qm31_sample, with the unresolved rank
computation exposed as qm31_digits rather than supplied as a hypothesis. -/
theorem qm31_abstract_decode (block : Aeneas.Std.Array U8 32#usize) :
    (do let q ← aspis_r1_cost_probe.sampler.qm31_sample block
        Result.ok (absQM31 q)) =
      (do let ds ← aspis_r1_cost_probe.sampler.qm31_digits block
          Result.ok (decode4 (limb4 ds 0).val (limb4 ds 1).val
            (limb4 ds 2).val (limb4 ds 3).val)) := by
  simp only [aspis_r1_cost_probe.sampler.qm31_sample, bind_tc_eq, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind _)
  funext ds
  simp [index4, aspis_core.field.CM31.new, absQM31, absCM31, absM31, decode4]



theorem ordinary_abstract_decode (block : Aeneas.Std.Array U8 32#usize) :
    (do let q ← aspis_r1_cost_probe.sampler.ordinary_sample block
        Result.ok (absE q)) =
      (do let (ds, _) ← aspis_r1_cost_probe.sampler.low_base_p_digits block
          Result.ok (⟨decode4 (limb ds 0).val (limb ds 1).val (limb ds 2).val (limb ds 3).val,
            decode4 (limb ds 4).val (limb ds 5).val (limb ds 6).val (limb ds 7).val⟩ :
            AspisWideTower.WideExact)) := by
  simp only [aspis_r1_cost_probe.sampler.ordinary_sample, bind_tc_eq, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind _)
  funext p
  rcases p with ⟨ds, quotient⟩
  simp [decode8_total, decode8_abs]


#print axioms rem_P
#print axioms ordinary_abstract_decode
#print axioms index4
#print axioms qm31_abstract_decode
#print axioms index8
#print axioms decode8_total
#print axioms decode8_abs
#print axioms modP_val
#print axioms modP_canon
#print axioms abs_modP
#print axioms canonical_qm31_total
#print axioms canonQ_canon
#print axioms abs_canonQ
#print axioms from_qm31_total
#print axioms wide_new_total
#print axioms abs_wide_new
end AspisRefine.SamplerDecode
