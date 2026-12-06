import AspisSemBCopyPatternData
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

theorem semB_copy_links_length : R0P.copyLinks.length=136 := by decide +kernel

def semBNativeLink (i : Fin 136) : CompiledPoolV1PairForestLink :=
  arrayAt constants.COPY_LINKS ⟨i.val,by have := i.isLt; scalar_tac⟩

def semBModelLink (i : Fin 136) : R0P.CopyLink :=
  R0P.copyLinks[i.val]'(by rw [semB_copy_links_length]; exact i.isLt)

/-- Exact frozen descriptor data, not a behavioral hypothesis about an endpoint. -/
theorem semB_copy_link_registry (i : Fin 136) :
    (semBNativeLink i).tag.val=(semBModelLink i).tag ∧
    (semBNativeLink i).weight_kind.val=(semBModelLink i).weightKind.val ∧
    (semBNativeLink i).weight_level.val=(semBModelLink i).weightLevel ∧
    (semBNativeLink i).producer.row.val=(semBModelLink i).producer.row.val ∧
    (semBNativeLink i).producer.slot.val=(semBModelLink i).producer.slot.val ∧
    (semBNativeLink i).producer.pattern.val=(semBModelLink i).producer.pattern.val ∧
    (semBNativeLink i).consumer.row.val=(semBModelLink i).consumer.row.val ∧
    (semBNativeLink i).consumer.slot.val=(semBModelLink i).consumer.slot.val ∧
    (semBNativeLink i).consumer.pattern.val=(semBModelLink i).consumer.pattern.val := by
  fin_cases i <;> decide +kernel

theorem semB_copy_link_bounds (i : Fin 136) :
    CanonM31 (semBNativeLink i).tag ∧ (semBNativeLink i).weight_kind.val<5 ∧
    (semBNativeLink i).weight_level.val<64 ∧
    (semBNativeLink i).producer.row.val<1024 ∧ (semBNativeLink i).producer.slot.val<2 ∧
    (semBNativeLink i).producer.pattern.val<14 ∧
    (semBNativeLink i).consumer.row.val<1024 ∧ (semBNativeLink i).consumer.slot.val<2 ∧
    (semBNativeLink i).consumer.pattern.val<14 := by
  fin_cases i <;> unfold CanonM31 <;> decide +kernel

#check semB_copy_links_length
#check semB_copy_link_registry
#check semB_copy_link_bounds
#print axioms semB_copy_links_length
#print axioms semB_copy_link_registry
#print axioms semB_copy_link_bounds
end AspisRefine.Semantic
