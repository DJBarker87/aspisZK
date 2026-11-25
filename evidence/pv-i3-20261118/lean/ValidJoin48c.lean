import ValidJoin48a
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis

/-- Integer descriptor correspondence; no field-valued fold is evaluated. -/
def LinkDescriptor48 (m : R0P.CopyLink) (e : CopyLink) : Prop :=
  m.tag = e.tag.val ∧ m.weightKind.val = e.weight_kind.val ∧
  m.weightLevel = e.weight_level.val ∧
  m.producer.row.val = e.producer.row.val ∧ m.producer.slot.val = e.producer.slot.val ∧
  m.producer.pattern.val = e.producer.pattern.val ∧
  m.consumer.row.val = e.consumer.row.val ∧ m.consumer.slot.val = e.consumer.slot.val ∧
  m.consumer.pattern.val = e.consumer.pattern.val

instance (m : R0P.CopyLink) (e : CopyLink) : Decidable (LinkDescriptor48 m e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem link_descriptors48 : List.Forall₂ LinkDescriptor48 R0P.copyLinks copyLinks.val := by
  decide +kernel

/-- The 14 by 16 pattern cells, including the literal offset, agree. -/
theorem pattern_descriptors48 (p : Fin 14) (i : Fin 16) :
    (R0P.copyPatterns p).kinds i = (copyPatterns[p.val]!).kinds[i.val]!.val ∧
    ((R0P.copyPatterns p).columns i).val = (copyPatterns[p.val]!).columns[i.val]!.val ∧
    (R0P.copyPatterns p).offsets i = (copyPatterns[p.val]!).offsets[i.val]!.val := by
  fin_cases p <;> fin_cases i <;> decide +kernel

#print axioms link_descriptors48
#print axioms pattern_descriptors48
end I3
