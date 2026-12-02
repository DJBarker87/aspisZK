import AspisPrivacyCertificate63_70gc
import AspisPrivacyCertificate63_70fw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35



theorem rho_end_query_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : QueryPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (queryPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have shape_added := query_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added]
  cases q with
  | root r =>
    have rail_added := source_scanner_rail_domain36s s store cut u sigma precheck_added r
    have exclude_added : H (rhoEndAddress70 p) ≠ railBefore35 H
        (OpeningFrame5.start s.variant r.semanticState).address (scannerRail36s H s store r) 4 := by
      apply rho_end_advance_answer_ne70 s store cut u sigma guard_added safe_added p _
        (rail_added.2 3 (by omega)).1 (rail_added.2 3 (by omega)).2 (openingKind35 30) (by decide)
      exact source_opening_shape35 _ _ 30 _ (by omega) (by omega)
        (opening_four_messages_width36s H (backbone21 s).arith5 r.material s.publicInput s.variant r.semanticState
          (nonceId (s.data r.attempt).coins.1) r.context r.seed r.weights r.word 3 (by omega))
    rw [scanner_before36s] at exclude_added
    simpa only [queryPointKind36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,
      queryPointAddress36s,scannerRoot36s,source_opening_state_read56] using exclude_added
  | pair r i bound phase =>
    have exclude_added := rho_end_orbit_ne70 s store cut u sigma guard_added safe_added p _ 8
      (source_scanner_orbit_domain36s s store cut u sigma precheck_added r)
      (scanner_root_shape36s H s store r) i (by omega)
    cases phase <;>
      simpa only [queryPointKind36s,queryPointAddress36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,
        List.mem_singleton,phaseInput35,Bool.false_eq_true,if_false,if_true,squeeze_state_read56,advance_state_read56] using exclude_added

#print axioms rho_end_query_not_window70
/-- The rho consumer's selected state is an original query-orbit state;
its squeeze/advance operands are its own absorb answer. Every domain and
shape fact is supplied from the reached scanner and accepted receipt. -/
theorem rho_end_rho_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : RhoPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (rhoPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have shape_added := rho_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
    winOff_rawPhase56 _ _ (show winOff56 s.publicInput.pubBytes.length .open32 = some 0 from rfl)]
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton]
  by_cases zero_added : q.phase.val = 0
  · obtain ⟨i,bound,selected⟩ := query_selected_orbit36s H s store q.source q.positions q.state q.accepted
    have exclude_added := rho_end_orbit_ne70 s store cut u sigma guard_added safe_added p _ 8
      (source_scanner_orbit_domain36s s store cut u sigma precheck_added q.source)
      (scanner_root_shape36s H s store q.source) i bound
    simpa only [rhoPointAddress36s,rawPhase36s,if_pos zero_added,source_opening_state_read56,selected] using exclude_added
  · have exclude_added := rho_end_other_answer_ne70 s store cut u sigma guard_added safe_added p _
      (source_rho_absorb_domain36s s store cut u sigma precheck_added q.source q.positions q.state q.accepted)
      .open32 (by decide)
      (source_opening_shape35 s.publicInput.pubBytes.length q.state 32 [] (by omega) (by omega) rfl)
    unfold rhoPointAddress36s rawPhase36s
    rw [if_neg zero_added]
    by_cases two_added : q.phase.val = 2
    · simpa only [phaseInput35,two_added,decide_true,if_true,advance_state_read56] using exclude_added
    · simpa only [phaseInput35,two_added,decide_false,Bool.false_eq_true,if_false,squeeze_state_read56] using exclude_added

#print axioms rho_end_rho_not_window70


/-- No transcript consumer can use a final rho advance answer. Trees,
prelude and binding consumers were already removed by the accepted classifier. -/
theorem rho_end_transcript_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Bytes) (consumer_added : TranscriptConsumer70 s store cut u sigma a) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ∉ windows56 s.publicInput.pubBytes.length a := by
  rcases consumer_added with ⟨q,rfl | ⟨row,bound,phase,rfl⟩⟩ | ⟨q,rfl⟩ | ⟨q,rfl⟩ | ⟨q,rfl⟩ | ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact rho_end_semantic_start_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
  · exact rho_end_semantic_not_window70 s store cut u sigma guard_added precheck_added safe_added p q row bound phase
  · exact rho_end_arith_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
  · exact rho_end_opening_start_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
  · exact rho_end_opening_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
  · exact rho_end_query_not_window70 s store cut u sigma guard_added precheck_added safe_added p q
  · exact rho_end_rho_not_window70 s store cut u sigma guard_added precheck_added safe_added p q

/-- A native coordinate equal to an original final rho advance is
unselected. All reverse-use consumers are discharged; only the original local
rho point and value attachment remain for the publishing supplier. -/
theorem native_rho_end_value_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28423216)
    (p : RhoEndPoint70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (value_added : nativeHash68 s0 store x u (rhoEndAddress70 p) = u (.inl i)) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  intro selected_added
  obtain ⟨_,b,hidden_added,window_added,coinfree_added⟩ := (common_tape_selected_iff69 s0 store publish0 x u i).mp selected_added
  obtain ⟨precheck_added,class_added⟩ := native_hidden_read_class70 s0 store publish0 x u guard_added c2width_added b hidden_added
  have consumer_added := transcript_read_class_consumer70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added
    (good_source_safe65 s0 store publish0 Dc67 x u good_added) (rhoEndTranscriptPoint70 p) b class_added
    (by change nativeHash68 s0 store x u (rhoEndAddress70 p) ∈ windows56 s0.publicInput.pubBytes.length b
        rwa [value_added])
    (by change ¬∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store b
          (nativeHash68 s0 store x u (rhoEndAddress70 p)) cn
        rwa [value_added])
  exact rho_end_transcript_not_window70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added
    (good_source_safe65 s0 store publish0 Dc67 x u good_added) p b consumer_added
    (by change nativeHash68 s0 store x u (rhoEndAddress70 p) ∈ windows56 s0.publicInput.pubBytes.length b
        rwa [value_added])

#print axioms rho_end_transcript_not_window70
#print axioms native_rho_end_value_unselected70
end PTOP.AspisPrivacyCertificate62
