import AspisPrivacyCertificate63_70gm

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



/-- The complete original native consumer of a start answer has the
semantic/opening row-zero site and the exact producer-root address. -/
theorem native_start_consumer_rows70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (precheck_added : publicPrecheck21 (withCoins50 s0 (jointCoins62 u)) = true)
    (safe_added : ¬sourceBad35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)))
    (p : TranscriptPoint70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store))))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (e : (Occurrence33 × Bytes) × State) (read_added : e ∈ nativeHistory68 s0 store x u)
    (consumer_added : TranscriptConsumer70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) e.1.2)
    (window_added : nativeHash68 s0 store x u (transcriptPointAddress70 p) ∈
      windows56 s0.publicInput.pubBytes.length e.1.2) :
    let s := withCoins50 s0 (jointCoins62 u)
    let H := nativeHash68 s0 store x u
    let domain := sourceWhole35 s store (cut38 store) (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store))
    (∃ q : SemanticRail36s H s store domain, transcriptPointAddress70 p = semanticRoot36s q ∧
      callSite36s e.1.1 = (q.attempt,Site33.semantic 0 0)) ∨
    (∃ q : OpeningRail36s H s store domain, transcriptPointAddress70 p =
      (OpeningFrame5.start s.variant q.source.semanticState).address ∧
      callSite36s e.1.1 = (q.source.attempt,Site33.opening 27 0)) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have window_s : H (transcriptPointAddress70 p) ∈ windows56 s.publicInput.pubBytes.length e.1.2 := by
    rw [show s.publicInput = s0.publicInput from (withCoins_public50 s0 (jointCoins62 u)).1]
    exact window_added
  obtain ⟨kind,kind_added,shape_added⟩ := transcript_consumer_shape70 s store (cut38 store)
    (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) e.1.2 consumer_added
  have points_added := native_transcript_point70 s0 store x u guard_added c2width_added e read_added kind kind_added shape_added
  rcases points_added with ⟨q,address_q,site_q⟩ | ⟨q,address_q,site_q⟩ | ⟨q,address_q,site_q⟩
  · cases q with
    | forest q =>
      exact False.elim (transcript_forest_not_window70 s store (cut38 store) (fun j => u (.inl j))
        (fun _ => x (anchor57 s0 store)) guard_added safe_added p q (by simpa only [← address_q,prefixPointAddress36s,openingSlotAddress36s,openingTailAddress36s] using window_s))
    | start q =>
      exact False.elim (start_semantic_start_not_window70 s store (cut38 store) (fun j => u (.inl j))
        (fun _ => x (anchor57 s0 store)) guard_added precheck_added safe_added p start_added q (by simpa only [← address_q,prefixPointAddress36s,openingSlotAddress36s,openingTailAddress36s] using window_s))
    | row q row bound phase =>
      have keys := start_semantic_consumer_zero70 s store (cut38 store) (fun j => u (.inl j))
        (fun _ => x (anchor57 s0 store)) guard_added precheck_added safe_added p start_added q row bound phase
        (by simpa only [← address_q,prefixPointAddress36s,openingSlotAddress36s,openingTailAddress36s] using window_s)
      exact Or.inl ⟨q,keys.1,site_q.symm.trans (by simp only [prefixPointSite36s,keys.2.1,keys.2.2])⟩
  · exact False.elim (start_arith_not_window70 s store (cut38 store) (fun j => u (.inl j))
      (fun _ => x (anchor57 s0 store)) guard_added precheck_added safe_added p start_added q (by simpa only [← address_q,prefixPointAddress36s,openingSlotAddress36s,openingTailAddress36s] using window_s))
  · cases q with
    | start q =>
      exact False.elim (start_opening_start_not_window70 s store (cut38 store) (fun j => u (.inl j))
        (fun _ => x (anchor57 s0 store)) guard_added precheck_added safe_added p start_added q (by simpa only [← address_q,prefixPointAddress36s,openingSlotAddress36s,openingTailAddress36s] using window_s))
    | salt q =>
      have qshape := prelude_point_shape36s H s store guard_added q
      have different_added : preludePointKind36s q ≠ kind := by
        intro same_added
        rw [← same_added] at kind_added
        cases q <;> simp only [preludePointKind36s,extraKind35,TranscriptKind70] at kind_added
      exact False.elim (different_kinds35 _ (public_guard35 s0.publicInput guard_added).1
        (preludePointKind36s q) kind _ _ qshape shape_added different_added (by simpa only [openingSlotAddress36s] using address_q))
    | tree q =>
      exact False.elim (transcript_forest_not_window70 s store (cut38 store) (fun j => u (.inl j))
        (fun _ => x (anchor57 s0 store)) guard_added safe_added p q (by simpa only [← address_q,prefixPointAddress36s,openingSlotAddress36s,openingTailAddress36s] using window_s))
    | tail q =>
      cases q with
      | row q =>
        have keys := start_opening_consumer_zero70 s store (cut38 store) (fun j => u (.inl j))
          (fun _ => x (anchor57 s0 store)) guard_added precheck_added safe_added p start_added q (by simpa only [← address_q,prefixPointAddress36s,openingSlotAddress36s,openingTailAddress36s] using window_s)
        exact Or.inr ⟨q.rail,keys.1,site_q.symm.trans (by simp only [openingSlotSite36s,openingTailSite36s,openingRowSite36s,keys.2.1,keys.2.2,Nat.add_zero])⟩
      | query q =>
        exact False.elim (start_query_not_window70 s store (cut38 store) (fun j => u (.inl j))
          (fun _ => x (anchor57 s0 store)) guard_added precheck_added safe_added p start_added q (by simpa only [← address_q,prefixPointAddress36s,openingSlotAddress36s,openingTailAddress36s] using window_s))
      | rho q =>
        exact False.elim (start_rho_not_window70 s store (cut38 store) (fun j => u (.inl j))
          (fun _ => x (anchor57 s0 store)) guard_added precheck_added safe_added p start_added q (by simpa only [← address_q,prefixPointAddress36s,openingSlotAddress36s,openingTailAddress36s] using window_s))

#print axioms native_start_consumer_rows70
end PTOP.AspisPrivacyCertificate62
