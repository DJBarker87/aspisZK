import I3PackBaseWord0
import I3PackBaseWord1
import I3PackBaseWord2
import I3PackBaseWord3
import I3PackedNatCast
import I3DotFinish
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def packBaseInputs (a b c d : aspis_core.field.QM31) (r l : Nat) : U64 :=
  core.convert.num.FromU64U32.from (limbWord (fourValue a b c d r) l)

def packBaseWord (a b c d : aspis_core.field.QM31) (l : Nat) : U64 :=
  let t := packBaseInputs a b c d
  let B := core.convert.num.FromU64U32.from aspis_core.field.P
  match l with
  | 0 => packBaseRawWord0 t B
  | 1 => packBaseRawWord1 t B
  | 2 => packBaseRawWord2 t B
  | _ => packBaseRawWord3 t B

theorem packBaseInputs_bound (a b c d : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) (cc : CanonQM31 c) (cd : CanonQM31 d) :
    ∀ r l : Fin 4, (packBaseInputs a b c d r.val l.val).val < P := by
  intro r l
  unfold packBaseInputs
  rw [wide_word]
  apply canonical_limbWord
  fin_cases r
  · exact ca
  · exact cb
  · exact cc
  · exact cd

theorem packBaseWord_field (a b c d : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) (cc : CanonQM31 c) (cd : CanonQM31 d) (l : Fin 4) :
    ((packBaseWord a b c d l.val).val : M31Exact)=
      limbProjection l (towerPack4 (absQM31 a) (absQM31 b) (absQM31 c) (absQM31 d)) := by
  let B := core.convert.num.FromU64U32.from aspis_core.field.P
  have eB : B.val=P := by simp [B,wide_word,aspis_core.field.P,P]
  have hb : ∀ r k : Fin 4, (packBaseInputs a b c d r.val k.val).val < B.val := by
    rw [eB]
    exact packBaseInputs_bound a b c d ca cb cc cd
  have hB : B.val < 2^60 := by rw [eB]; unfold P; decide
  have er : (packBaseWord a b c d l.val).val=
      packedRawNat (fun r k => (packBaseInputs a b c d r k).val) B.val l.val := by
    fin_cases l
    · exact packBaseRawWord0_value _ B hB hb
    · exact packBaseRawWord1_value _ B hB hb
    · exact packBaseRawWord2_value _ B hB hb
    · exact packBaseRawWord3_value _ B hB hb
  have hcast : (B.val : M31Exact)=0 := by
    rw [eB]
    exact ZMod.natCast_self _
  rw [er,packedRawNat_cast _ _ hb hcast l,towerPack4_limb_formula]
  fin_cases l <;> simp [packedLimbFormula,packBaseInputs,wide_word,limbWord,limbProjection,
    fourValue,absQM31,absCM31,absM31]

#print axioms packBaseInputs_bound
#print axioms packBaseWord_field
end I3
