import AspisPrivacyCertificate63_69hg
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Original material receipts at fixed hash/input are unique. -/
theorem material_entry_unique69 (H : Hash) (d : AttemptData) (pub : AspisRR.Public)
    (left right : MaterialEntry35 H d pub) : left = right := by
  cases left with
  | mk left_sec left_store left_secrets left_reservation =>
    cases right with
    | mk right_sec right_store right_secrets right_reservation =>
      have secrets_added : left_sec = right_sec := Except.ok.inj (left_secrets.symm.trans right_secrets)
      subst right_sec
      have store_added : left_store = right_store := Option.some.inj (left_reservation.symm.trans right_reservation)
      subst right_store
      rfl

/-- The original reached source entry is determined by its attempt index.
The ADDED index equality is local; actual threaded-store and material
receipt uniqueness are supplied, with no Good or comparison premise. -/
theorem source_entry_at_unique69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (left right : SourceEntry36s H s store)
    (attempt_added : left.attempt = right.attempt) : left = right := by
  cases left with
  | mk left_k left_store left_reached left_entry =>
    cases right with
    | mk right_k right_store right_reached right_entry =>
      change left_k = right_k at attempt_added
      subst right_k
      have store_added : left_store = right_store := reached_target_unique69 H s 8 0 store left_k
        left_store right_store left_reached right_reached
      subst right_store
      have entry_added := material_entry_unique69 _ _ _ left_entry right_entry
      subst right_entry
      rfl

/-- The original source-phase entry is determined by its attempt index. -/
theorem source_d_entry_at_unique69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (left right : SourceDEntry36s H s store)
    (attempt_added : left.source.attempt = right.source.attempt) : left = right := by
  have source_added := source_entry_at_unique69 H s store left.source right.source attempt_added
  cases left with
  | mk left_source left_words left_ok =>
    cases right with
    | mk right_source right_words right_ok =>
      change left_source = right_source at source_added
      subst right_source
      have words_added : left_words = right_words := Option.some.inj (left_ok.symm.trans right_ok)
      subst right_words
      rfl
#print axioms material_entry_unique69
#print axioms source_entry_at_unique69
#print axioms source_d_entry_at_unique69
end PTOP.AspisPrivacyCertificate62
