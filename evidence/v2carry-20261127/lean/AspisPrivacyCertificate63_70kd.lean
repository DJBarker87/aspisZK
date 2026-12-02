import AspisPrivacyCertificate63_70kc
import AspisPrivacyCertificate63_70ju
import AspisPrivacyCertificate63_70jq
import AspisPrivacyCertificate63_70gx
import AspisPrivacyCertificate63_70fm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP

/-- Remaining ADDED advance boundary after the arithmetic part of the SAME
native reverse step. This is an owed proposition, not an adopted supplier. -/
def PublishedAdvanceEndClosure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u : J57 → State),
    Good65 s0 store publish0 Dc67 x u → ∀ (k : Fin 8) (pub : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub →
    ∀ (t : Nat), t ∈ remainingTranscriptIndices70 → t ≠ 0 → t ≠ 82 → t ≠ 114 → 82 ≤ t →
    ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
    (nativeHistory68 s0 store x u)[i.val]? = some a → a.1.1 = (k.val,transcriptCoordinateX t) →
    RemainingReverseClosure70 s0 store publish0 x u i

/-- The arithmetic family is discharged for ONE general block ordinal
inside the SAME native reverse step. The end boundary is explicitly owed. -/
theorem native_publishing_reverse_arithmetic_step70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (advances_end_added : PublishedAdvanceEndClosure70 s0 store publish0) :
    PublishedAdvanceReverseClosure70 s0 store publish0 ∧ PublishedTranscriptChainStep70 s0 store publish0 := by
  apply native_publishing_reverse_step70 s0 store publish0 guard_added c2width_added
  intro x u gu k pub hp t ht n0 n82 n114 tail i a ha ca
  by_cases last : 82 ≤ t
  · exact advances_end_added x u gu k pub hp t ht n0 n82 n114 last i a ha ca
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let domain := sourceWhole35 s store (cut38 store) (fun j => u (.inl j)) sigma
  have public_s : s.publicInput = s0.publicInput := (withCoins_public50 s0 (jointCoins62 u)).1
  have precheck := (native_published_stage63 s store H k.val pub hp).1
  have safe := good_source_safe65 s0 store publish0 Dc67 x u gu
  have injective := source_injective35 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe
  -- Exact displayed goal, generalized over the original arithmetic ordinal.
  have arithmetic (ordinal : Nat) (ordinal_bound : ordinal < 36) (ordinal_phase : ordinal % 3 = 2)
      (ca : a.1.1 = (k.val,Block33.arithmetic,ordinal)) : RemainingReverseClosure70 s0 store publish0 x u i := by
    have sitea : callSite36s a.1.1 = (k.val,Site33.semantic (15+ordinal/3) 2) := by
      rw [ca]; change (_,Site33.semantic _ _) = _; rw [ordinal_phase]
    have origin := native_advance_origin_bound70 s0 store x u guard_added c2width_added a
      (List.mem_of_getElem? ha) (by rw [sitea]; rfl)
    rcases origin with ⟨p,rp,pb,p15,addr,sitep⟩ | ⟨p,ph,addr,sitep⟩ | ⟨p,ph,addr,sitep⟩ | ⟨p,j,jb,addr,sitep⟩ | ⟨p,ph,addr,sitep⟩
    · have eq := congrArg Prod.snd (sitep.trans sitea)
      have rows := (Site33.semantic.inj eq).1
      omega
    · have pattempt : p.attempt = k.val := congrArg Prod.fst (sitep.trans sitea)
      have pa := row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s p.attempt p.target p.pre)
        p.z (List.mem_of_getElem? p.seen)
      have pd := source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck
        p.attempt p.target p.reached p.pre p.z (List.mem_of_getElem? p.seen)
      have paddr : advanceInput p.z.absorbed = a.1.2 := by
        simpa only [arithPointAddress36s,rowSlotRead36s,ph,show ¬(2:Nat)=0 by decide,
          show ¬(2:Nat)=1 by decide,if_false] using addr
      let point : TranscriptPoint70 H s store domain :=
        ⟨advanceInput p.z.absorbed,.advance,trivial,advance_shape35 _ _,pd.2⟩
      have semantic_ne (q : SemanticRail36s H s store domain) (row : Nat) (rb : row ≤ q.cap) (r15 : row ≤ 15) :
          H (advanceInput p.z.absorbed) ≠ railBefore35 H (semanticRoot36s q) (semanticRail35 q.messages) row := by
        intro eq
        cases row with
        | zero =>
          exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .advance .semanticStart _ _
            (advance_shape35 _ _) (semantic_start_shape35 s.publicInput _) (by decide) (injective pd.2 q.reads.1 eq)
        | succ n =>
          have key := injective pd.2 (q.reads.2 n (by omega)).2 eq
          have exclude := source_semantic_arithmetic_raw_ne_lt15_36s s store (cut38 store) (fun j => u (.inl j)) sigma
            guard_added precheck safe q p.attempt p.target p.reached p.pre n p.row (by omega) (by omega) p.z p.seen ⟨2,by omega⟩ p.phase
          exact exclude (by simpa only [rawPhase36s,show ¬(2:Nat)=0 by decide,if_false,phaseInput35,decide_true,if_true,
            rowSlotRead36s,ph,show ¬(2:Nat)=1 by decide,H,nativeHash68,sigma,s,semanticRoot36s,AspisRR.Repaired.frameAddress,semanticAbsorb36s,openingAbsorb36s] using key.symm)
      have opening_ne (q : OpeningRail36s H s store domain) (row : Nat) (rb : row ≤ q.cap) :
          H (advanceInput p.z.absorbed) ≠ railBefore35 H (OpeningFrame5.start s.variant q.source.semanticState).address
            (openingRail35 q.messages) row := by
        intro eq
        cases row with
        | zero =>
          exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .advance .openingStart _ _
            (advance_shape35 _ _) (opening_start_shape35 _ _ _) (by decide) (injective pd.2 q.reads.1 eq)
        | succ n =>
          have key := injective pd.2 (q.reads.2 n (by omega)).2 eq
          have exclude := source_arithmetic_opening_raw_ne36s s store (cut38 store) (fun j => u (.inl j)) sigma
            guard_added precheck safe q p.attempt p.target p.reached p.pre n p.row (by omega) p.z p.seen p.phase ⟨2,by omega⟩
          exact exclude (by simpa only [rawPhase36s,show ¬(2:Nat)=0 by decide,if_false,phaseInput35,decide_true,if_true,
            rowSlotRead36s,ph,show ¬(2:Nat)=1 by decide,H,nativeHash68,sigma,s,semanticRoot36s,AspisRR.Repaired.frameAddress,semanticAbsorb36s,openingAbsorb36s] using key)
      have orbit_ne (q : ScannedAttempt36s H s store) (j : Nat) (jb : j ≤ 8) :
          H (advanceInput p.z.absorbed) ≠ advanceOrbit35 H (H (scannerRoot36s H s store q)) j := by
        have dom := source_scanner_orbit_domain36s s store (cut38 store) (fun j => u (.inl j)) sigma precheck q
        cases j with
        | zero =>
          exact transcript_other_answer_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe
            point _ dom.1 .open31 (by change Kind35.open31 ≠ .advance; decide) (scanner_root_shape36s H s store q)
        | succ j =>
          have absorb_shape := semantic_shape35 s.publicInput.pubBytes.length p.z.before p.z.row p.z.tag p.z.payload
            (arithmetic_rows_bounds35 H s p.attempt p.target p.pre p.z (List.mem_of_getElem? p.seen)).2
            (arithmetic_rows_width36s H s p.attempt p.target p.pre p.z (List.mem_of_getElem? p.seen))
          intro eq
          have key := injective pd.2 (dom.2 j (by omega)) eq
          have exclude := source_scanner_other_raw_ne36s s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe q
            (semanticAbsorbAddress p.z.before p.z.row p.z.tag p.z.payload) pd.1 (semanticKind35 p.z.row) absorb_shape
            (by unfold semanticKind35; split_ifs <;> decide) (by rw [semantic_length35]; omega) j (by omega) true ⟨2,by omega⟩
          apply exclude
          simpa only [rawPhase36s,show ¬(2:Nat)=0 by decide,if_false,phaseInput35,decide_true,if_true,pa.1,H,nativeHash68,sigma,s,semanticRoot36s,AspisRR.Repaired.frameAddress,AspisRR.Repaired.frameAddress] using key.symm
      intro producer b consumer hidden window
      apply False.elim
      have faithful := eval_value65 H (honestCallGuarded21 s store) (a.1.2,a.2)
        (labelled_source_read36s H s store a (List.mem_of_getElem? ha))
      have value : H (advanceInput p.z.absorbed) = u (.inl i) :=
        (congrArg H paddr).trans (faithful.trans (native_producer_value70 s0 store x u i a _ ha producer))
      obtain ⟨w,logged⟩ := hidden_log_mem64 _ _ b hidden
      rw [sim_native_history68] at logged
      obtain ⟨e,member,pair⟩ := List.mem_map.mp logged
      have eb : e.1.2 = b := congrArg Prod.fst pair
      have win : H (advanceInput p.z.absorbed) ∈ windows56 s.publicInput.pubBytes.length e.1.2 := by
        rw [public_s,eb,value]; exact window
      have hidden_e : hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 := by rwa [eb]
      have consumer_e : TranscriptConsumer70 s store (cut38 store) (fun j => u (.inl j)) sigma e.1.2 := by rwa [eb]
      obtain ⟨kind,kind_ok,shape⟩ := transcript_consumer_shape70 s store (cut38 store) (fun j => u (.inl j)) sigma e.1.2 consumer_e
      have points := native_transcript_point_bound70 s0 store x u guard_added c2width_added e member kind kind_ok (by rwa [public_s] at shape)
      have expose (attempt : (callSite36s e.1.1).1 = k.val) (bounded : ChainSite70 (callSite36s e.1.1).2) :=
        (native_published_transcript_site_public70 s0 store publish0 x u guard_added c2width_added k pub hp e member attempt bounded) hidden_e
      rcases points with ⟨q,qa,qs,bounds⟩ | ⟨q,qa,qs⟩ | ⟨q,qa,qs⟩
      · cases q with
        | forest q => exact transcript_forest_not_window70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point q (by rwa [←qa] at win)
        | start q =>
          let f := sourceC1Forest36s s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck q.attempt q.target q.reached q.ready q.source q.accepted
          let root : ForestPoint36s H s store domain := ⟨f,18,le_rfl,0,by simp [PModel.width]⟩
          have rwindows : windows56 s.publicInput.pubBytes.length (semanticRoot36s q) = [H (forestPointAddress36s root)] := by
            change windows56 s.publicInput.pubBytes.length (semanticStartAddress s.publicInput (H (forestPointAddress36s root))) = _
            rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (semantic_start_shape35 s.publicInput _)]
            simp only [winOff56,Option.toList_some,List.map_cons,List.map_nil,semantic_root_read56]
          rw [←qa] at win
          change _ ∈ windows56 s.publicInput.pubBytes.length (semanticRoot36s q) at win
          rw [rwindows,List.mem_singleton] at win
          exact transcript_other_answer_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point _
            (f.reads.2 18 le_rfl 0 (by simp [PModel.width])) (forestPointKind36s root)
            (by change forestPointKind36s root ≠ .advance; unfold forestPointKind36s treeKind36s; split_ifs <;> cases root.source.tree <;> decide)
            (forest_point_shape36s H s store domain root) win
        | row q row bound phase =>
          have window_q : H (advanceInput p.z.absorbed) ∈ windows56 s.publicInput.pubBytes.length (rawPhase36s H (semanticAbsorb36s q row) phase) := by simpa only [←qa,prefixPointAddress36s] using win
          by_cases zero : phase.val = 0
          · exact semantic_ne q row (by omega) (by have := bounds row phase.val rfl; omega)
              (semantic_zero_window70 H s store domain guard_added q row bound phase zero _ window_q)
          · exact transcript_semantic_nonzero_not_window70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point
              (by simp only [point,AbsorbKind70,not_false_eq_true]) q row bound phase zero window_q
      · have mem := List.mem_of_getElem? q.seen
        have answers := row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s q.attempt q.target q.pre) q.z mem
        have dom := source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck q.attempt q.target q.reached q.pre q.z mem
        have ashape := semantic_shape35 s.publicInput.pubBytes.length q.z.before q.z.row q.z.tag q.z.payload
          (arithmetic_rows_bounds35 H s q.attempt q.target q.pre q.z mem).2 (arithmetic_rows_width36s H s q.attempt q.target q.pre q.z mem)
        have window_q := win
        rw [←qa] at window_q
        change _ ∈ windows56 s.publicInput.pubBytes.length (rowSlotRead36s s.publicInput q.z q.phase).1 at window_q
        rw [row_slot_address36s _ H q.z answers.1] at window_q
        rcases raw_phase_operand70 _ (public_guard35 s.publicInput guard_added).1 H _ _ ashape (winOff_semanticKind56 _ _) q.phase _ window_q with ⟨zero,eq⟩ | ⟨nonzero,eq⟩
        · have equal : p.z.advanced = q.z.before := pa.2.2.trans (eq.trans (semantic_state_read56 _ _ _ _))
          have joined := arithmetic_advance_successor_join70 s0 store publish0 guard_added x u gu precheck k.val p q pattempt equal
          apply expose
          · rw [←qs]; exact joined.1
          · rw [←qs]; exact ⟨by have := row_chain_row35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s q.attempt q.target q.pre) q.row q.z q.seen; have := (arithmetic_rows_bounds35 H s q.attempt q.target q.pre q.z mem).2; omega,q.phase.isLt⟩
        · exact transcript_other_answer_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point _ dom.1 (semanticKind35 q.z.row)
            (by change semanticKind35 q.z.row ≠ .advance; unfold semanticKind35; split_ifs <;> decide) ashape (by simpa only [point,transcriptPointAddress70,H,nativeHash68,sigma,s,semanticRoot36s,AspisRR.Repaired.frameAddress] using eq)
      · cases q with
        | start q =>
          have eq : H (advanceInput p.z.absorbed) = q.semanticState := by
            rw [←qa] at win
            change _ ∈ windows56 s.publicInput.pubBytes.length (OpeningFrame5.start s.variant q.semanticState).address at win
            rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (opening_start_shape35 _ _ _)] at win
            simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,opening_start_read56] using win
          obtain ⟨pre,complete,state⟩ := opening_arithmetic_state35 H s q.attempt q.target q.material q.context q.seed q.semanticState q.opened
          have len := arithmetic_rows_complete_length35 H s q.attempt q.target pre complete
          have endpoint : p.z.advanced = rowEnd35 pre.material.semantic.state (arithmeticRows35 H s q.attempt q.target pre) :=
            pa.2.2.trans (eq.trans (state.trans (arithmetic_rows_complete_end35 H s q.attempt q.target pre complete).symm))
          have keys := row_chain_advance_endpoint70 s.publicInput H domain injective 15 _ _ _ _
            (arithmetic_rows_chain35 H s p.attempt p.target p.pre) (arithmetic_rows_chain35 H s q.attempt q.target pre)
            (source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck p.attempt p.target p.reached p.pre)
            (source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck q.attempt q.target q.reached pre)
            p.row p.z p.seen (arithmetic_rows_bounds35 H s p.attempt p.target p.pre p.z (List.mem_of_getElem? p.seen)).2
            (fun z hz => (arithmetic_rows_bounds35 H s q.attempt q.target pre z hz).2)
            (by intro empty; rw [empty] at len; cases len) endpoint
          have joined := source_arithmetic_entry_key35 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe
            p.attempt q.attempt p.target q.target p.reached q.reached p.pre pre keys.1
          apply expose
          · rw [←qs]; exact joined.symm.trans pattempt
          · rw [←qs]; trivial
        | salt q =>
          have sh := prelude_point_shape36s H s store guard_added q
          have diff : preludePointKind36s q ≠ kind := by
            intro eq; rw [←eq] at kind_ok; cases q <;> simp only [preludePointKind36s,extraKind35,TranscriptKind70] at kind_ok
          exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 _ _ _ _ sh shape diff qa
        | tree q => exact transcript_forest_not_window70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point q (by rwa [←qa] at win)
        | tail q =>
          cases q with
          | row q =>
            have window_q : H (advanceInput p.z.absorbed) ∈ windows56 s.publicInput.pubBytes.length (openingPointAddress36s q) := by simpa only [←qa,openingSlotAddress36s,openingTailAddress36s] using win
            by_cases zero : q.phase.val = 0
            · exact opening_ne q.rail q.row (by have := q.bound; omega)
                (opening_zero_window70 H s store domain guard_added q.rail q.row q.bound q.phase zero _ window_q)
            · exact transcript_opening_nonzero_not_window70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point
                (by simp only [point,AbsorbKind70,not_false_eq_true]) q zero window_q
          | query q =>
            rw [←qa] at win
            change _ ∈ windows56 s.publicInput.pubBytes.length (queryPointAddress36s q) at win
            rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (query_point_shape36s H s store q)] at win
            cases q with
            | root q =>
              have exclude := opening_ne (sourceOpeningFullRail36s s store (cut38 store) (fun j => u (.inl j)) sigma precheck q) 4 (by rfl)
              dsimp only [sourceOpeningFullRail36s,openedOfScan36s] at exclude
              change H (advanceInput p.z.absorbed) ≠ railBefore35 H (OpeningFrame5.start s.variant q.semanticState).address (scannerRail36s H s store q) 4 at exclude
              rw [scanner_before36s] at exclude
              exact exclude (by simpa only [queryPointKind36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,queryPointAddress36s,scannerRoot36s,source_opening_state_read56] using win)
            | pair q j jb phase =>
              apply orbit_ne q j (by omega)
              cases phase <;> simpa only [queryPointKind36s,queryPointAddress36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,phaseInput35,Bool.false_eq_true,ite_false,ite_true,squeeze_state_read56,advance_state_read56] using win
          | rho q =>
            rw [←qa] at win
            change _ ∈ windows56 s.publicInput.pubBytes.length (rhoPointAddress36s q) at win
            rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (rho_point_shape36s H s store q),
              winOff_rawPhase56 _ _ (show winOff56 s.publicInput.pubBytes.length .open32 = some 0 from rfl)] at win
            simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton] at win
            by_cases zero : q.phase.val = 0
            · obtain ⟨j,jb,selected⟩ := query_selected_orbit36s H s store q.source q.positions q.state q.accepted
              exact orbit_ne q.source j jb (by simpa only [rhoPointAddress36s,rawPhase36s,if_pos zero,source_opening_state_read56,selected] using win)
            · have exclude := transcript_other_answer_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point _
                (source_rho_absorb_domain36s s store (cut38 store) (fun j => u (.inl j)) sigma precheck q.source q.positions q.state q.accepted)
                .open32 (by change Kind35.open32 ≠ .advance; decide) (source_opening_shape35 s.publicInput.pubBytes.length q.state 32 [] (by omega) (by omega) rfl)
              apply exclude
              unfold rhoPointAddress36s rawPhase36s at win
              rw [if_neg zero] at win
              by_cases two : q.phase.val = 2
              · simpa only [phaseInput35,two,decide_true,ite_true,advance_state_read56,point,transcriptPointAddress70,H,nativeHash68,sigma,s,semanticRoot36s,AspisRR.Repaired.frameAddress] using win
              · simpa only [phaseInput35,two,decide_false,Bool.false_eq_true,ite_false,squeeze_state_read56,point,transcriptPointAddress70,H,nativeHash68,sigma,s,semanticRoot36s,AspisRR.Repaired.frameAddress] using win
    · have eq := congrArg Prod.snd (sitep.trans sitea); cases eq
    · have eq := congrArg Prod.snd (sitep.trans sitea); cases eq
    · have eq := congrArg Prod.snd (sitep.trans sitea); cases eq
  have tb : t < 115 := by omega
  have census := (published_advance_census70 ⟨t,tb⟩).mp ⟨ht,n0,n82,n114⟩
  rcases published_advance_sites70 ⟨t,tb⟩ census with ⟨r,eq,site⟩ | ⟨r,eq,site⟩ | ⟨j,eq,site⟩
  · change t = 3+3*r.val at eq
    have r15 : 15 ≤ r.val := by omega
    have index : transcriptCoordinateX t = (Block33.arithmetic,3*(r.val-15)+2) := by
      rw [eq]; simp only [transcriptCoordinateX,show 3+3*r.val ≠ 0 by omega,if_false,
        show 3+3*r.val ≤ 81 by have := r.isLt; omega,if_true,
        show (3+3*r.val-1)/3=r.val by omega,show (3+3*r.val-1)%3=2 by omega,
        show ¬r.val<15 by omega]
    exact arithmetic (3*(r.val-15)+2) (by have := r.isLt; omega) (by omega) (by rwa [index] at ca)
  · change t = 85+3*r.val at eq; omega
  · change t = 97+2*j.val at eq; omega

#print axioms native_publishing_reverse_arithmetic_step70
end PTOP.AspisPrivacyCertificate62
