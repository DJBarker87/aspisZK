import AspisPrivacyCertificate63_70v

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33 sourceHash35

/-- Static squeeze sites determine the ACTUAL native address shape. Every
original block is covered, including query pairs and failed attempts. ADDED
facts are public validity/width, literal native membership and the static site.
No address-constructor or byte-kind premise is retained. -/
theorem native_squeeze_site_shape70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (a : (Occurrence33 × Bytes) × State) (read_added : a ∈ nativeHistory68 s0 store x u)
    (site_added : SqueezeSite70 (callSite36s a.1.1).2) :
    Shape35 s0.publicInput.pubBytes.length .squeeze a.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck_added,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store a read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,site,address⟩ := labelled_prelude_point36s H s store a.1.1.1 target reached_added a prelude_added
    rw [← site] at site_added
    exact False.elim (prelude_not_squeeze_site70 p site_added)
  · rcases labelled_after_block36s H s a.1.1.1 target a after_added with prefix_added | arith_added | opening_added
    · obtain ⟨p,site,address⟩ := labelled_after_prefix_point36s s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added
        a.1.1.1 target reached_added a after_added prefix_added
      rw [← site] at site_added
      have shape_added := prefix_point_shape36s H s store _ p
      rw [prefix_squeeze_kind70 p site_added,address] at shape_added
      exact shape_added
    · obtain ⟨p,site,address⟩ := labelled_after_arith_point36s s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
        a.1.1.1 target reached_added a after_added arith_added
      rw [← site] at site_added
      have shape_added := arith_point_shape36s H s store p
      rw [arith_squeeze_kind70 p site_added,address] at shape_added
      exact shape_added
    · obtain ⟨p,site,address⟩ := labelled_after_opening_point36s s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added
        a.1.1.1 target reached_added a after_added opening_added
      rw [← site] at site_added
      have shape_added := opening_slot_shape36s H s store _ guard_added p
      rw [opening_squeeze_kind70 p site_added,address] at shape_added
      exact shape_added

/-- Every actual squeeze SITE is unselected in the fixed common inventory;
Good, synchronization and address-constructor premises are unnecessary. -/
theorem native_squeeze_site_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (site_added : SqueezeSite70 (callSite36s a.1.1).2) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  apply native_unclassified_unselected69 s0 store publish0 x u i a read_added
  rw [kindOf_eq35 _ _ .squeeze (public_guard35 s0.publicInput guard_added).1
    (native_squeeze_site_shape70 s0 store x u guard_added c2width_added a
      (List.mem_of_getElem? read_added) site_added)]
  rfl

#print axioms native_squeeze_site_shape70
#print axioms native_squeeze_site_unselected70
end PTOP.AspisPrivacyCertificate62
