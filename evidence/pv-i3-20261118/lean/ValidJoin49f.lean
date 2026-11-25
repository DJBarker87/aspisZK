import ValidJoin49e
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- Descriptor kind 0; ADDED kind/descriptor equations are local facts,
provided by LinkDescriptor48 and case analysis, not standard-library rows. -/
theorem weight_kind0_match49 (m : R0P.CopyLink) (e : CopyLink)
    (added_kind49 : m.weightKind.val = 0)
    (added_descriptor49 : m.weightKind.val = e.weight_kind.val)
    (append : U64) (variant : R0P.Variant) :
    copyLinkWeight e append (copyVariantOf48 variant) =
      R0P.copyLinkWeight m append.val variant := by
  have he : e.weight_kind = 0#u8 := UScalar.eq_of_val_eq (by change e.weight_kind.val = 0; omega)
  rw [copyLinkWeight, link_one49 e append _ he, successfulValue_ok48, base_word_nat44]
  norm_num [R0P.copyLinkWeight, added_kind49]

/-- Descriptor kind 1; ADDED kind/descriptor equations are local facts,
provided by LinkDescriptor48 and case analysis, not standard-library rows. -/
theorem weight_kind1_match49 (m : R0P.CopyLink) (e : CopyLink)
    (added_kind49 : m.weightKind.val = 1)
    (added_descriptor49 : m.weightKind.val = e.weight_kind.val)
    (append : U64) (variant : R0P.Variant) :
    copyLinkWeight e append (copyVariantOf48 variant) =
      R0P.copyLinkWeight m append.val variant := by
  have he : e.weight_kind = 1#u8 := UScalar.eq_of_val_eq (by change e.weight_kind.val = 1; omega)
  cases variant with
  | privateTransfer =>
    rw [copyLinkWeight, show copyVariantOf48 .privateTransfer = .PrivateTransfer from rfl,
      link_transfer_transfer49 e append he, successfulValue_ok48, base_word_nat44]
    norm_num [R0P.copyLinkWeight, added_kind49]
  | withdrawal =>
    rw [copyLinkWeight, show copyVariantOf48 .withdrawal = .Withdrawal from rfl,
      link_transfer_withdrawal49 e append he, successfulValue_ok48, base_word_nat44]
    norm_num [R0P.copyLinkWeight, added_kind49]

/-- Descriptor kind 2; ADDED kind/descriptor equations are local facts,
provided by LinkDescriptor48 and case analysis, not standard-library rows. -/
theorem weight_kind2_match49 (m : R0P.CopyLink) (e : CopyLink)
    (added_kind49 : m.weightKind.val = 2)
    (added_descriptor49 : m.weightKind.val = e.weight_kind.val)
    (append : U64) (variant : R0P.Variant) :
    copyLinkWeight e append (copyVariantOf48 variant) =
      R0P.copyLinkWeight m append.val variant := by
  have he : e.weight_kind = 2#u8 := UScalar.eq_of_val_eq (by change e.weight_kind.val = 2; omega)
  cases variant with
  | privateTransfer =>
    rw [copyLinkWeight, show copyVariantOf48 .privateTransfer = .PrivateTransfer from rfl,
      link_withdrawal_transfer49 e append he, successfulValue_ok48, base_word_nat44]
    norm_num [R0P.copyLinkWeight, added_kind49]
  | withdrawal =>
    rw [copyLinkWeight, show copyVariantOf48 .withdrawal = .Withdrawal from rfl,
      link_withdrawal_withdrawal49 e append he, successfulValue_ok48, base_word_nat44]
    norm_num [R0P.copyLinkWeight, added_kind49]

/-- Descriptor kind 3; ADDED kind/descriptor equations are local facts,
provided by LinkDescriptor48 and case analysis, not standard-library rows. -/
theorem weight_kind3_match49 (m : R0P.CopyLink) (e : CopyLink)
    (added_kind49 : m.weightKind.val = 3)
    (added_descriptor49 : m.weightKind.val = e.weight_kind.val)
    (added_level_match49 : m.weightLevel = e.weight_level.val)
    (added_level49 : e.weight_level.val < 64)
    (append : U64) (variant : R0P.Variant) :
    copyLinkWeight e append (copyVariantOf48 variant) =
      R0P.copyLinkWeight m append.val variant := by
  have he : e.weight_kind = 3#u8 := UScalar.eq_of_val_eq (by change e.weight_kind.val = 3; omega)
  rw [copyLinkWeight, link_left49 e append _ he, successfulValue_ok48, base_word_nat44,
    scalar_left_value49 append e.weight_level added_level49]
  simp only [R0P.copyLinkWeight, added_kind49, added_level_match49]

/-- Descriptor kind 4; ADDED kind/descriptor equations are local facts,
provided by LinkDescriptor48 and case analysis, not standard-library rows. -/
theorem weight_kind4_match49 (m : R0P.CopyLink) (e : CopyLink)
    (added_kind49 : m.weightKind.val = 4)
    (added_descriptor49 : m.weightKind.val = e.weight_kind.val)
    (added_level_match49 : m.weightLevel = e.weight_level.val)
    (added_level49 : e.weight_level.val < 64)
    (append : U64) (variant : R0P.Variant) :
    copyLinkWeight e append (copyVariantOf48 variant) =
      R0P.copyLinkWeight m append.val variant := by
  have he : e.weight_kind = 4#u8 := UScalar.eq_of_val_eq (by change e.weight_kind.val = 4; omega)
  rw [copyLinkWeight, link_right49 e append _ he, successfulValue_ok48, base_word_nat44,
    low_bit48 append e.weight_level added_level49]
  simp only [R0P.copyLinkWeight, added_kind49, added_level_match49]

/-- Transfer payment case, split by the five descriptor kinds. -/
theorem copy_link_weight_transfer49 (m : R0P.CopyLink) (e : CopyLink)
    (added_descriptor49 : LinkDescriptor48 m e) (added_level49 : e.weight_level.val < 64)
    (append : U64) :
    copyLinkWeight e append .PrivateTransfer = R0P.copyLinkWeight m append.val .privateTransfer := by
  obtain ⟨_,hk,hl,_⟩ := added_descriptor49
  have hb := m.weightKind.isLt
  have cases5 : m.weightKind.val = 0 ∨ m.weightKind.val = 1 ∨ m.weightKind.val = 2 ∨
      m.weightKind.val = 3 ∨ m.weightKind.val = 4 := by omega
  rcases cases5 with h | h | h | h | h
  · exact weight_kind0_match49 m e h hk append .privateTransfer
  · exact weight_kind1_match49 m e h hk append .privateTransfer
  · exact weight_kind2_match49 m e h hk append .privateTransfer
  · exact weight_kind3_match49 m e h hk hl added_level49 append .privateTransfer
  · exact weight_kind4_match49 m e h hk hl added_level49 append .privateTransfer

/-- Withdrawal payment case, split by the five descriptor kinds. -/
theorem copy_link_weight_withdrawal49 (m : R0P.CopyLink) (e : CopyLink)
    (added_descriptor49 : LinkDescriptor48 m e) (added_level49 : e.weight_level.val < 64)
    (append : U64) :
    copyLinkWeight e append .Withdrawal = R0P.copyLinkWeight m append.val .withdrawal := by
  obtain ⟨_,hk,hl,_⟩ := added_descriptor49
  have hb := m.weightKind.isLt
  have cases5 : m.weightKind.val = 0 ∨ m.weightKind.val = 1 ∨ m.weightKind.val = 2 ∨
      m.weightKind.val = 3 ∨ m.weightKind.val = 4 := by omega
  rcases cases5 with h | h | h | h | h
  · exact weight_kind0_match49 m e h hk append .withdrawal
  · exact weight_kind1_match49 m e h hk append .withdrawal
  · exact weight_kind2_match49 m e h hk append .withdrawal
  · exact weight_kind3_match49 m e h hk hl added_level49 append .withdrawal
  · exact weight_kind4_match49 m e h hk hl added_level49 append .withdrawal

/-- Full per-link weight readback. Both added local premises are supplied
by the generated-table descriptor and level theorems for actual links. -/
theorem copy_link_weight_match49 (m : R0P.CopyLink) (e : CopyLink)
    (added_descriptor49 : LinkDescriptor48 m e) (added_level49 : e.weight_level.val < 64)
    (append : U64) (variant : R0P.Variant) :
    copyLinkWeight e append (copyVariantOf48 variant) = R0P.copyLinkWeight m append.val variant := by
  cases variant
  · exact copy_link_weight_transfer49 m e added_descriptor49 added_level49 append
  · exact copy_link_weight_withdrawal49 m e added_descriptor49 added_level49 append

#print axioms weight_kind0_match49
#print axioms weight_kind1_match49
#print axioms weight_kind2_match49
#print axioms weight_kind3_match49
#print axioms weight_kind4_match49
#print axioms copy_link_weight_transfer49
#print axioms copy_link_weight_withdrawal49
#print axioms copy_link_weight_match49
end I3
