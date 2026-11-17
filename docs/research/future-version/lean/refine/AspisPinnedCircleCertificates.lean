import AspisPinnedLowCodecCertificates
import R1SelectedOpeningClaims

/-! Concatenation bridge for compact low-field claim records. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1

theorem compact_values_append {m n : Nat}
    (a : Fin m → SemanticCoefficientCodec.LowWide) (b : Fin n → SemanticCoefficientCodec.LowWide) :
    HonestCompactValues.compactValues (Fin.append a b) =
      HonestCompactValues.compactValues a ++ HonestCompactValues.compactValues b := by
  simp only [HonestCompactValues.compactValues,FixedWidthDecoder.encode,
    List.ofFn_fin_append,List.flatMap_append]

theorem gamma_framed (v : OpeningRecordCodec.Payload .gamma) :
    OraclePortCompactDraft.framed (FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow v) =
      OpeningRecordCodec.encode v := by rfl

/-- Prove the selected order before introducing any concrete vector. -/
theorem circle_y_append
    (a b c d e f : Fin 29 → SemanticCoefficientCodec.LowWide) :
    SelectedOpeningClaims.Y (Fin.append a (Fin.append b (Fin.append c d))) e f =
      ![fun l => (a l).val,fun l => (b l).val,fun l => (c l).val,
        fun l => (d l).val,fun l => (e l).val,fun l => (f l).val] := by
  funext j l
  fin_cases j
  · change (Fin.append a (Fin.append b (Fin.append c d)) ⟨29*0+l.val,_⟩).val = (a l).val
    have hi : (⟨29*0+l.val,by omega⟩ : Fin 116) = Fin.castAdd 87 l :=
      Fin.ext (by simp only [Fin.val_castAdd]; omega)
    rw [hi,Fin.append_left]
  · change (Fin.append a (Fin.append b (Fin.append c d))
      (Fin.natAdd 29 (Fin.castAdd 58 l))).val = (b l).val
    rw [Fin.append_right,Fin.append_left]
  · change (Fin.append a (Fin.append b (Fin.append c d)) ⟨58+l.val,_⟩).val = (c l).val
    have hi : (⟨58+l.val,by omega⟩ : Fin 116) =
        Fin.natAdd 29 (Fin.natAdd 29 (Fin.castAdd 29 l)) :=
      Fin.ext (by simp only [Fin.val_natAdd,Fin.val_castAdd]; omega)
    rw [hi,Fin.append_right,Fin.append_right,Fin.append_left]
  · change (Fin.append a (Fin.append b (Fin.append c d)) ⟨87+l.val,_⟩).val = (d l).val
    have hi : (⟨87+l.val,by omega⟩ : Fin 116) =
        Fin.natAdd 29 (Fin.natAdd 29 (Fin.natAdd 29 l)) :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    rw [hi,Fin.append_right,Fin.append_right,Fin.append_right]
  · rfl
  · rfl

#print axioms gamma_framed
#print axioms circle_y_append
#print axioms compact_values_append
end AspisRefine.PinnedArithmetic
