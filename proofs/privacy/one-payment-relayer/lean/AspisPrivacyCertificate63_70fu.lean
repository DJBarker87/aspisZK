import AspisPrivacyCertificate63_70fs
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33



/-- Exact missing construction, including the ORIGINAL producer and
address-specific coin alternative. This is a proposition, not an adopted row.
It is weaker than RemainingConsumerExposure70 and loses no selected case. -/
def RemainingReverseClosure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (i : Fin 28423216) : Prop :=
  SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i →
  ∀ b, TranscriptConsumer70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) b →
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) b →
    u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length b →
    ∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) store b (u (.inl i)) cn

/-- Exact assembly audit: the accepted attachment reduces unselection
IFF to this reverse closure. Neither implication adds a native hypothesis;
the reverse closure itself remains open for the 42 published coordinates. -/
theorem native_remaining_unselection_iff70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k t : Nat) (slot_added : t ∈ remainingTranscriptIndices70)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k,transcriptCoordinateX t))
 :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u ↔
      RemainingReverseClosure70 s0 store publish0 x u i := by
  constructor
  · intro unselected_added producer_added b consumer_added hidden_added window_added
    by_contra coinfree_added
    exact unselected_added ((common_tape_selected_iff69 s0 store publish0 x u i).mpr
      ⟨producer_added,b,hidden_added,window_added,coinfree_added⟩)
  · intro closure_added selected_added
    obtain ⟨producer_added,b,hidden_added,window_added,coinfree_added⟩ :=
      (common_tape_selected_iff69 s0 store publish0 x u i).mp selected_added
    have site_added : StartAdvanceSite70 (callSite36s a.1.1).2 := by
      rw [coordinate_added]
      exact remaining_transcript_site70 t slot_added
    obtain ⟨kind,kind_added,shape_added⟩ := native_start_advance_site_shape70 s0 store x u guard_added c2width_added a
      (List.mem_of_getElem? read_added) site_added
    have whole_added : wholeKind35 kind = some .transcriptState := by
      rcases kind_added with rfl | rfl | rfl <;> rfl
    have domain_added := native_classified_domain70 s0 store x u a (List.mem_of_getElem? read_added)
      kind .transcriptState shape_added whole_added
    let p : TranscriptPoint70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
        (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
          (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store))) :=
      ⟨a.1.2,kind,(start_advance_kind_transcript70 kind kind_added).1,shape_added,domain_added⟩
    have value_added : nativeHash68 s0 store x u (transcriptPointAddress70 p) = u (.inl i) :=
      (eval_value65 _ (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store) (a.1.2,a.2)
        (labelled_source_read36s _ _ store a (List.mem_of_getElem? read_added))).trans
        (native_selected_value70 s0 store publish0 x u i a read_added selected_added)
    obtain ⟨precheck_added,class_added⟩ := native_hidden_read_class70 s0 store publish0 x u guard_added c2width_added b hidden_added
    have consumer_added := transcript_read_class_consumer70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added
      (good_source_safe65 s0 store publish0 Dc67 x u good_added) p b class_added
      (by change nativeHash68 s0 store x u (transcriptPointAddress70 p) ∈ windows56 s0.publicInput.pubBytes.length b
          rwa [value_added])
      (by change ¬∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store b
            (nativeHash68 s0 store x u (transcriptPointAddress70 p)) cn
          rwa [value_added])
    exact coinfree_added (closure_added producer_added b consumer_added hidden_added window_added)

#print axioms native_remaining_unselection_iff70
end PTOP.AspisPrivacyCertificate62
