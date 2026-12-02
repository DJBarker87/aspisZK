import AspisPrivacyCertificate63_69km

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
/-- Every native arithmetic-block read supplies its ORIGINAL arithmetic point.
No success or row-bound premise is added. -/
theorem native_arithmetic_point69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (block_added : e.1.1.2.1 = .arithmetic) :
    ∃ p : ArithPoint36s (sourceHash35 s store cut tape sigma) s store,
      arithPointSite36s p = callSite36s e.1.1 ∧ arithPointAddress36s p = e.1.2 := by
  let H := sourceHash35 s store cut tape sigma
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,ps,_⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    have site_added : (callSite36s e.1.1).2 = .semantic (15+e.1.1.2.2/3) (e.1.1.2.2%3) := by
      simp only [callSite36s,site33,block_added]
    rw [← ps] at site_added
    cases p <;> exact Site33.noConfusion site_added
  · exact labelled_after_arith_point36s s store cut tape sigma _ target reached_added e after_added block_added

/-- WINDOW comparison for ACTUAL matched native arithmetic consumers.
Original point extraction, producer values and eligibility, and source
labels are discharged internally. ADDED actual reads and their matched
label/family tests are local history facts; output exposure remains
separate, so no hidden-use or stability claim is made here. -/
theorem native_arithmetic_read_window_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : a ∈ nativeHistory68 s0 store x u)
    (right_read_added : b ∈ nativeHistory68 s0 store x v)
    (label_added : a.1.1 = b.1.1)
    (semantic_added : a.1.1.2.1 = .arithmetic)
    (i : Fin 28423216)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length a.1.2) ↔
    (v (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length b.1.2) := by
  obtain ⟨p,left_site_added,left_address_added⟩ := native_arithmetic_point69
    (withCoins50 s0 (jointCoins62 u)) store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) a left_read_added semantic_added
  have right_semantic_added : b.1.1.2.1 = .arithmetic := by rw [← label_added]; exact semantic_added
  obtain ⟨q,right_site_added,right_address_added⟩ := native_arithmetic_point69
    (withCoins50 s0 (jointCoins62 v)) store (cut38 store) (fun t => v (.inl t))
    (fun _ => x (anchor57 s0 store)) b right_read_added right_semantic_added
  have consumer_added : arithPointSite36s p = arithPointSite36s q :=
    left_site_added.trans ((congrArg callSite36s label_added).trans right_site_added.symm)
  have pair_added := native_arithmetic_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added class_added overlap_added p q consumer_added i producer_added
  rw [left_address_added,right_address_added] at pair_added
  exact pair_added
#print axioms native_arithmetic_point69
#print axioms native_arithmetic_read_window_pair69
end PTOP.AspisPrivacyCertificate62
