import E2EHarvestRichDecode
import E2EHarvestRichBeginStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep


open AspisE2E.PortH.G1.ReplyBit AspisRefine.SemanticTranscript
open AspisE2E.PortH.G1.Labelled

theorem mask_return (p : r1_wire.Prefix) (valid : StrictFrames p) :
    ∃ a, r1_wire.ValidatedRecord.decode_k 1#usize ⟨14#u8, recordAt p 14#u8⟩ 0#usize = .ok (.Ok a) ∧
      ∀ j, CanonQM31 (Relation.arrayAt a j) := by
  have h := valid 14#u8 (by decide)
  simp only [StrictRecord, show (14#u8).val = 14 from rfl, dite_eq_left (by decide : 14 < 25)] at h
  obtain ⟨⟨pay,ok⟩,dec⟩ := h
  cases pay with
  | maskSum x =>
    obtain ⟨len,low⟩ := semantic_maskSum_low_sequence _ x dec
    exact decode_k_returns 1#usize ⟨14#u8,recordAt p 14#u8⟩ 1 (by decide) len _ low
      0#usize (by decide) (by exact Nat.le_refl 14)
  | _ => simp [SemanticRecordCodec.validRow] at ok

theorem coefficients_return (p : r1_wire.Prefix) (valid : StrictFrames p)
    (row : U8) (lo : 15 ≤ row.val) (hi : row.val < 25) :
    ∃ a, r1_wire.ValidatedRecord.decode_k 28#usize ⟨row, recordAt p row⟩ 0#usize = .ok (.Ok a) ∧
      ∀ j, CanonQM31 (Relation.arrayAt a j) := by
  have h := valid row (by omega)
  simp only [StrictRecord,dite_eq_left hi] at h
  obtain ⟨⟨pay,ok⟩,dec⟩ := h
  cases pay with
  | polynomial xs =>
    obtain ⟨len,low⟩ := semantic_polynomial_low_sequence ⟨row.val,hi⟩ lo _ xs dec
    exact decode_k_returns 28#usize ⟨row,recordAt p row⟩ 28 (by decide) len _ low
      0#usize (by decide) (by exact Nat.le_trans (by decide : 14 ≤ 15) lo)
  | _ => simp only [SemanticRecordCodec.validRow] at ok; omega

#print axioms mask_return
#print axioms coefficients_return
end AspisRefine.Messages
