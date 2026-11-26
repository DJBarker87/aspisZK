import AspisPrivacyCertificate63_68bf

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

theorem canonical_binding_length68 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) :
    (canonicalBindingFrame68 H s k).address.length = 280 := by
  exact (extra_lengths35 [] 0 0 _ _ _ zero zero zero 0).2.2.2.2.1

/-- A late 33-byte phase read in the original native call takes its wide tape
value. Its length discharges both shared and binding alternatives internally;
no occurrence-label or freshness antecedent is retained. -/
theorem publication_phase_value68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (i : Nat) (range_added : i < 28427056) (late_added : 2200000 ≤ i)
    (a : Bytes) (b : State) (length_added : a.length = 33)
    (read_added : (eval (switchedHash68 (publicationFixture68 s0 enabled) [] changed)
      (honestCallGuarded21 (withCoins50 (publicationFixture68 s0 enabled)
        (publicationCoins68 changed)) [])).1[i]? = some (a,b)) : b = wideIndex68 i := by
  let t := publicationFixture68 s0 enabled
  let s := withCoins50 t (publicationCoins68 changed)
  let H := switchedHash68 t [] changed
  rw [labelled_guarded_native36s,List.getElem?_map] at read_added
  obtain ⟨e,slot_added,value_added⟩ := Option.map_eq_some_iff.mp read_added
  have address_added : e.1.2 = a := congrArg Prod.fst value_added
  have answer_added : e.2 = b := congrArg Prod.snd value_added
  have nonshared_added : e.1.2 ≠ s0.publicInput.pubBytes := by
    intro equal_added
    have width_added := congrArg List.length (address_added.symm.trans equal_added)
    have public_added := (public_guard35 s0.publicInput guard_added).1
    omega
  have nonbinding_added : (callSite36s e.1.1).2 ≠ .poolBinding := by
    intro binding_added
    have bound_added := native_binding_address68 s [] (cut38 []) switchedTape68 (fun _ => zero)
      guard_added (publicationFixture_precheck68 s0 enabled guard_added)
      (publicationFixture_width68 s0 enabled) e (List.mem_of_getElem? slot_added) binding_added
    have width_added := congrArg List.length bound_added
    rw [canonical_binding_length68,address_added,length_added] at width_added
    omega
  exact answer_added.symm.trans (publication_late_value68 s0 enabled changed guard_added
    i range_added late_added e slot_added nonshared_added nonbinding_added)

#print axioms canonical_binding_length68
#print axioms publication_phase_value68
end PTOP.AspisPrivacyCertificate62
