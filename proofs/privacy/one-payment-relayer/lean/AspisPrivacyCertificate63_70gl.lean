import AspisPrivacyCertificate63_70gk

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP

/-- Native transcript point attachments retain the actual read's site.
This local classification is not an exposure or stability assumption. -/
def NativeTranscriptPoint70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (e : (Occurrence33 × Bytes) × State) : Prop :=
  let H := sourceHash35 s store cut u sigma
  let domain := sourceWhole35 s store cut u sigma
  (∃ q : PrefixPoint36s H s store domain, prefixPointAddress36s q = e.1.2 ∧
    prefixPointSite36s q = callSite36s e.1.1) ∨
  (∃ q : ArithPoint36s H s store, arithPointAddress36s q = e.1.2 ∧ arithPointSite36s q = callSite36s e.1.1) ∨
  (∃ q : OpeningSlotPoint36s H s store domain, openingSlotAddress36s q = e.1.2 ∧
    openingSlotSite36s q = callSite36s e.1.1)

/-- The reverse-use classifier's consumer retains a transcript byte kind,
including squeeze phases, but excludes every prelude byte kind. -/
theorem transcript_consumer_shape70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (b : Bytes) (consumer_added : TranscriptConsumer70 s store cut u sigma b) :
    ∃ kind, TranscriptKind70 kind ∧ Shape35 s.publicInput.pubBytes.length kind b := by
  let H := sourceHash35 s store cut u sigma
  have semantic_kind (row : Nat) (phase : Fin 3) : TranscriptKind70 (rawPhaseKind36s (semanticKind35 row) phase) := by
    unfold rawPhaseKind36s semanticKind35; split_ifs <;> trivial
  have opening_kind (row : Nat) (phase : Fin 3) : TranscriptKind70 (rawPhaseKind36s (openingKind35 row) phase) := by
    unfold rawPhaseKind36s openingKind35; split_ifs <;> trivial
  rcases consumer_added with ⟨q,rfl | ⟨row,bound,phase,rfl⟩⟩ | ⟨q,rfl⟩ | ⟨q,rfl⟩ | ⟨q,rfl⟩ | ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact ⟨.semanticStart,trivial,semantic_start_shape35 s.publicInput _⟩
  · exact ⟨_,semantic_kind row phase,prefix_point_shape36s H s store _ (.row q row bound phase)⟩
  · exact ⟨_,semantic_kind q.z.row q.phase,arith_point_shape36s H s store q⟩
  · exact ⟨.openingStart,trivial,opening_start_shape35 _ _ _⟩
  · exact ⟨_,opening_kind (27+q.row) q.phase,opening_point_shape36s H s store _ q⟩
  · refine ⟨queryPointKind36s q,?_,query_point_shape36s H s store q⟩
    cases q with
    | root q => trivial
    | pair q j bound phase => cases phase <;> trivial
  · exact ⟨_,opening_kind 32 q.phase,rho_point_shape36s H s store q⟩

/-- The native classifier retains the actual site and original point.
The only excluded branch is the prelude, by its disjoint byte kinds. -/
theorem native_transcript_point70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (e : (Occurrence33 × Bytes) × State) (read_added : e ∈ nativeHistory68 s0 store x u)
    (kind : Kind35) (kind_added : TranscriptKind70 kind)
    (shape_added : Shape35 s0.publicInput.pubBytes.length kind e.1.2) :
    NativeTranscriptPoint70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) e := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck_added,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨q,site_q,address_q⟩ := labelled_prelude_point36s H s store e.1.1.1 target reached_added e prelude_added
    have qshape := prelude_point_shape36s H s store guard_added q
    have different_added : preludePointKind36s q ≠ kind := by
      intro same_added
      rw [← same_added] at kind_added
      cases q <;> simp only [preludePointKind36s,extraKind35,TranscriptKind70] at kind_added
    exact False.elim (different_kinds35 _ (public_guard35 s0.publicInput guard_added).1
      (preludePointKind36s q) kind _ _ qshape shape_added different_added address_q)
  · rcases labelled_after_block36s H s e.1.1.1 target e after_added with block_added | block_added | block_added
    · obtain ⟨q,site_q,address_q⟩ := labelled_after_prefix_point36s s store (cut38 store)
        (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added
        e.1.1.1 target reached_added e after_added block_added
      exact Or.inl ⟨q,address_q,site_q⟩
    · obtain ⟨q,site_q,address_q⟩ := labelled_after_arith_point36s s store (cut38 store)
        (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) e.1.1.1 target reached_added e after_added block_added
      exact Or.inr (Or.inl ⟨q,address_q,site_q⟩)
    · obtain ⟨q,site_q,address_q⟩ := labelled_after_opening_point36s s store (cut38 store)
        (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added
        e.1.1.1 target reached_added e after_added block_added
      exact Or.inr (Or.inr ⟨q,address_q,site_q⟩)

#print axioms transcript_consumer_shape70
#print axioms native_transcript_point70
end PTOP.AspisPrivacyCertificate62
