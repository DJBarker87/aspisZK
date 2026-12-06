import AspisPrivacyCertificate63_70af

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- Every publishing stage contains every original query squeeze slot.
All scanner receipt shapes and read counts are discharged by the composition's
opening_query_receiptX supplier; no query or decoder equality is assumed. -/
theorem stage_query_squeeze_slots70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (variant_added : (attemptData7 (backbone21 s).data k target).variant = 2) :
    ∀ j < 8, ∃ e : Bytes × State,
      (nativeAfterBlock36s H s k target .opening)[B40+13+2*j]? = some e := by
  obtain ⟨b,qr,start_added,first_added,salts_added,tree_added,second_added,query_added,
    _,_,length_added,_,_⟩ := opening_query_receiptX H s k target pub stage_added variant_added
  intro j bound_added
  have range_added : 1+2*j < qr.reads.length := by omega
  have slot_added := opening_query_slotX H s k target pub stage_added b qr start_added first_added
    salts_added tree_added second_added query_added (1+2*j) range_added
  refine ⟨qr.reads[1+2*j],?_⟩
  change (sourceOpening36s H s k target).1[B40+13+2*j]? = _
  rw [show B40+13+2*j = B40+12+(1+2*j) by omega,slot_added]
  exact List.getElem?_eq_getElem range_added

/-- General native publication supplies its actual reached attempt, public
precheck and all eight squeeze slots, even on collision runs. -/
theorem published_query_squeeze_slots70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (k : Nat) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k pub) :
    publicPrecheck21 s = true ∧ ∃ target, Reached35 H s 8 0 store k target ∧
      ∀ j < 8, ∃ e : Bytes × State,
        (nativeAfterBlock36s H s k target .opening)[B40+13+2*j]? = some e := by
  obtain ⟨precheck_added,target,reached_added,⟨stage_added⟩⟩ :=
    native_published_stage63 s store H k pub published_added
  refine ⟨precheck_added,target,reached_added,?_⟩
  apply stage_query_squeeze_slots70 H s k target pub stage_added
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1

#print axioms stage_query_squeeze_slots70
#print axioms published_query_squeeze_slots70
end PTOP.AspisPrivacyCertificate62
