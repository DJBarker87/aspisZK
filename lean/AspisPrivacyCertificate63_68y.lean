import AspisPrivacyCertificate63_68x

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

/-- The mandatory cache-pattern test on the exact distinct Good set.
EVERY non-shared cached read is a structural binding reread of its earliest
producer in this run. No input exclusion, new event, or independent ordinal,
separation, cache-pattern or producer premise is retained. -/
theorem distinct_cached_structural68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Nat) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i]? = some a)
    (nonshared_added : a.1.2 ≠ s0.publicInput.pubBytes)
    (cached_added : cacheAfter67 (fun _ => none)
      ((sim62 s0 store publish0 (sharedHash62 s0 store x) u).1.take i) a.1.2 ≠ none) :
    ∃ j b, j < i ∧ (nativeHistory68 s0 store x u)[j]? = some b ∧
      (∀ k, k < j → ∀ c, (nativeHistory68 s0 store x u)[k]? = some c → c.1.2 ≠ a.1.2) ∧
      a.2 = b.2 ∧ (callSite36s a.1.1).2 = .poolBinding ∧
      (callSite36s b.1.1).2 = .poolBinding ∧ a.1.1.1 = b.1.1.1 ∧
      a.1.2 = (canonicalBindingFrame68 (nativeHash68 s0 store x u)
        (withCoins50 s0 (jointCoins62 u)) a.1.1.1).address ∧
      b.1.2 = (canonicalBindingFrame68 (nativeHash68 s0 store x u)
        (withCoins50 s0 (jointCoins62 u)) b.1.1.1).address ∧
      ∀ (H : Hash) (s : CallInputs21 C D),
        canonicalBindingFrame68 H s a.1.1.1 = canonicalBindingFrame68 H s b.1.1.1 := by
  rw [sim_native_history68] at cached_added
  obtain ⟨j,raw,before_added,raw_slot_added,raw_address_added,earliest_added⟩ :=
    cached_earliest68 ((nativeHistory68 s0 store x u).map unlabelRead36s) i a.1.2 cached_added
  obtain ⟨b,slot_added,unlabel_added⟩ := mapped_slot68 unlabelRead36s
    (nativeHistory68 s0 store x u) j raw raw_slot_added
  have address_added : b.1.2 = a.1.2 :=
    (congrArg Prod.fst unlabel_added).trans raw_address_added
  have left_member_added := List.mem_of_getElem? read_added
  have right_member_added := List.mem_of_getElem? slot_added
  have different_added : a.1.1 ≠ b.1.1 := by
    intro same_added
    have left_label_added : ((nativeHistory68 s0 store x u).map (fun e => e.1.1))[i]? = some a.1.1 := by
      simpa only [List.getElem?_map,Option.map_some] using
        congrArg (Option.map (fun e : (Occurrence33 × Bytes) × State => e.1.1)) read_added
    have right_label_added : ((nativeHistory68 s0 store x u).map (fun e => e.1.1))[j]? = some a.1.1 := by
      simpa only [List.getElem?_map,Option.map_some,same_added] using
        congrArg (Option.map (fun e : (Occurrence33 × Bytes) × State => e.1.1)) slot_added
    have indices_added := whole_occurrence_injective33 (withCoins50 s0 (jointCoins62 u)) store
      (nativeLabelHash36s (nativeHash68 s0 store x u)) i j a.1.1 left_label_added right_label_added
    exact (Nat.ne_of_lt before_added) indices_added.symm
  obtain ⟨kind_a_added,kind_b_added,attempt_added,frame_a_added,frame_b_added,universal_added⟩ :=
    distinct_nonshared_repeat68 s0 store publish0 x u guard_added precheck_added c2width_added
      good_added a b left_member_added right_member_added address_added.symm different_added nonshared_added
  have a_producer_added := sim_reread_producer68 s0 store publish0 x u a.1.2 a.2
    (by rw [sim_native_history68]; exact List.mem_map.mpr ⟨a,left_member_added,rfl⟩)
  have b_producer_added := sim_reread_producer68 s0 store publish0 x u b.1.2 b.2
    (by rw [sim_native_history68]; exact List.mem_map.mpr ⟨b,right_member_added,rfl⟩)
  rw [address_added] at b_producer_added
  refine ⟨j,b,before_added,slot_added,?_,Option.some.inj (a_producer_added.symm.trans b_producer_added),
    kind_a_added,kind_b_added,attempt_added,frame_a_added,frame_b_added,universal_added⟩
  intro k earlier_added c read_c_added
  apply earliest_added k earlier_added (unlabelRead36s c)
  simpa only [List.getElem?_map,Option.map_some] using congrArg (Option.map unlabelRead36s) read_c_added

#print axioms distinct_cached_structural68
end PTOP.AspisPrivacyCertificate62
