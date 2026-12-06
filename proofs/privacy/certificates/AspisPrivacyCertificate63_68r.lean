import AspisPrivacyCertificate63_68d

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Semantic binding sites in the prelude carry the canonical entry terms. -/
theorem prelude_binding_origin68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (p : PreludePoint36s H s store)
    (binding_added : (preludePointSite36s p).2 = .poolBinding) :
    ∃ e : SourceEntry36s H s store,
      e.attempt = (preludePointSite36s p).1 ∧
      preludePointFrame36s p = bindingFrame
        (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry) := by
  cases p <;> simp only [preludePointSite36s,Prod.snd,reduceCtorEq] at binding_added
  case poolBinding e => exact ⟨e,rfl,rfl⟩

theorem tree_not_binding68 (tree i : Nat) : treeSite33 tree i ≠ .poolBinding := by
  unfold treeSite33
  split_ifs <;> simp

theorem prefix_not_binding68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (domain : Set Bytes) (p : PrefixPoint36s H s store domain) :
    (prefixPointSite36s p).2 ≠ .poolBinding := by
  cases p with
  | forest p => exact tree_not_binding68 _ _
  | start p => simp [prefixPointSite36s]
  | row p i bound phase => simp [prefixPointSite36s]

theorem tail_not_binding68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (domain : Set Bytes) (p : OpeningTailPoint36s H s store domain) :
    (openingTailSite36s p).2 ≠ .poolBinding := by
  cases p with
  | row p => simp [openingTailSite36s,openingRowSite36s]
  | rho p => simp [openingTailSite36s,rhoPointSite36s]
  | query p => cases p <;> simp [openingTailSite36s,queryPointSite36s]

/-- Opening salt-loop binding occurrences have the same canonical entry
operands as prelude binding occurrences, without a Good assumption. -/
theorem opening_binding_origin68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (domain : Set Bytes) (p : OpeningSlotPoint36s H s store domain)
    (binding_added : (openingSlotSite36s p).2 = .poolBinding) :
    ∃ e : SourceEntry36s H s store,
      e.attempt = (openingSlotSite36s p).1 ∧
      openingSlotAddress36s p = (bindingFrame
        (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry)).address := by
  cases p with
  | start p => simp [openingSlotSite36s] at binding_added
  | salt p =>
    obtain ⟨e,attempt_added,frame_added⟩ := prelude_binding_origin68 H s store p binding_added
    exact ⟨e,attempt_added,congrArg ExtraFrame.address frame_added⟩
  | tree p => exact False.elim (tree_not_binding68 _ _ binding_added)
  | tail p => exact False.elim (tail_not_binding68 H s store domain p binding_added)

#print axioms prelude_binding_origin68
#print axioms tree_not_binding68
#print axioms prefix_not_binding68
#print axioms tail_not_binding68
#print axioms opening_binding_origin68
end PTOP.AspisPrivacyCertificate62
