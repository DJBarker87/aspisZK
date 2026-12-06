import AspisPrivacyCertificate63_70kd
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
def PublishedAdvanceScannerClosure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u : J57 → State),
    Good65 s0 store publish0 Dc67 x u → ∀ (k : Fin 8) (pub : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub →
    ∀ (t : Nat), t ∈ remainingTranscriptIndices70 → t ≠ 0 → t ≠ 82 → t ≠ 114 → 97 ≤ t →
    ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
    (nativeHistory68 s0 store x u)[i.val]? = some a → a.1.1 = (k.val,transcriptCoordinateX t) →
    RemainingReverseClosure70 s0 store publish0 x u i

/-- The opening family is discharged for ONE general block ordinal
inside the SAME native reverse step. The end boundary is explicitly owed. -/
theorem native_publishing_reverse_opening_step70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (advances_scanner_added : PublishedAdvanceScannerClosure70 s0 store publish0) :
    PublishedAdvanceReverseClosure70 s0 store publish0 ∧ PublishedTranscriptChainStep70 s0 store publish0 := by
  apply native_publishing_reverse_arithmetic_step70 s0 store publish0 guard_added c2width_added
  intro x u gu k pub hp t ht n0 n82 n114 tail i a ha ca
  by_cases last : 97 ≤ t
  · exact advances_scanner_added x u gu k pub hp t ht n0 n82 n114 last i a ha ca
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let domain := sourceWhole35 s store (cut38 store) (fun j => u (.inl j)) sigma
  have public_s : s.publicInput = s0.publicInput := (withCoins_public50 s0 (jointCoins62 u)).1
  have precheck := (native_published_stage63 s store H k.val pub hp).1
  have safe := good_source_safe65 s0 store publish0 Dc67 x u gu
  have injective := source_injective35 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe
  have census := (published_advance_census70 ⟨t,by omega⟩).mp ⟨ht,n0,n82,n114⟩
  obtain ⟨r,index,sitet⟩ : ∃ r : Fin 4, t = 85+3*r.val ∧
      site33 (transcriptCoordinateX t).1 (transcriptCoordinateX t).2 = .opening (27+r.val) 2 := by
    rcases published_advance_sites70 ⟨t,by omega⟩ census with ⟨r,eq,site⟩ | ⟨r,eq,site⟩ | ⟨j,eq,site⟩
    · change t = 3+3*r.val at eq; have := r.isLt; omega
    · exact ⟨r,eq,site⟩
    · change t = 97+2*j.val at eq; omega
  have sitea : callSite36s a.1.1 = (k.val,Site33.opening (27+r.val) 2) := by rw [ca]; exact Prod.ext rfl sitet
  have origin := native_advance_origin_bound70 s0 store x u guard_added c2width_added a (List.mem_of_getElem? ha) (by rw [sitea]; rfl)
  rcases origin with ⟨p,rp,pb,p15,addr,sitep⟩ | ⟨p,ph,addr,sitep⟩ | ⟨p,ph,addr,sitep⟩ | ⟨p,j,jb,addr,sitep⟩ | ⟨p,ph,addr,sitep⟩
  · have eq := congrArg Prod.snd (sitep.trans sitea); cases eq
  · have eq := congrArg Prod.snd (sitep.trans sitea); cases eq
  · have pattempt : p.rail.source.attempt = k.val := congrArg Prod.fst (sitep.trans sitea)
    let point : TranscriptPoint70 H s store domain :=
      ⟨advanceInput (H (openingAbsorb36s p.rail p.row)),.advance,trivial,advance_shape35 _ _,(p.rail.reads.2 p.row p.bound).2⟩
    have arith_first (q : ArithPoint36s H s store) :
        H (transcriptPointAddress70 point) ≠ q.pre.material.semantic.state := by
      obtain ⟨rail,attempt,cap,endpoint⟩ := arithmetic_entry_rail70 s store (cut38 store) (fun j => u (.inl j)) sigma precheck
        q.attempt q.target q.reached q.pre
      intro eq
      have endpoint' : q.pre.material.semantic.state = railBefore35 H (semanticRoot36s rail) (semanticRail35 rail.messages) 15 := endpoint
      exact opening_advance_semantic_before_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe
        rail p.rail p.row 15 p.bound (by omega) (eq.trans endpoint')
    have arith_before (q : ArithPoint36s H s store) : H (transcriptPointAddress70 point) ≠ q.z.before := by
      intro eq
      rcases row_chain_previousX s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s q.attempt q.target q.pre) q.row q.z q.seen with ⟨zero,first⟩ | ⟨prev,positive,slot,before⟩
      · exact arith_first q (eq.trans first)
      · have mem := List.mem_of_getElem? slot
        have answer := row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s q.attempt q.target q.pre) prev mem
        have dom := source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck q.attempt q.target q.reached q.pre prev mem
        have key := injective (p.rail.reads.2 p.row p.bound).2 dom.2 (eq.trans (before.trans answer.2.2))
        have exclude := source_arithmetic_opening_raw_ne36s s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe p.rail
          q.attempt q.target q.reached q.pre p.row (q.row-1) p.bound prev slot ⟨2,by omega⟩ ⟨2,by omega⟩
        exact exclude (by simpa only [rowSlotRead36s,rawPhase36s,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,
          if_false,phaseInput35,decide_true,if_true,point,transcriptPointAddress70,H,nativeHash68,sigma,s,openingAbsorb36s] using key.symm)
    have orbit_ne (q : ScannedAttempt36s H s store) (j : Nat) (jb : j ≤ 8) :
        H (transcriptPointAddress70 point) ≠ advanceOrbit35 H (H (scannerRoot36s H s store q)) j := by
      have dom := source_scanner_orbit_domain36s s store (cut38 store) (fun j => u (.inl j)) sigma precheck q
      cases j with
      | zero =>
        exact transcript_other_answer_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point _ dom.1
          .open31 (by change Kind35.open31 ≠ .advance; decide) (scanner_root_shape36s H s store q)
      | succ j =>
        intro eq
        have key := injective (p.rail.reads.2 p.row p.bound).2 (dom.2 j (by omega)) eq
        have exclude := source_scanner_other_raw_ne36s s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe q
          (openingAbsorb36s p.rail p.row) (p.rail.reads.2 p.row p.bound).1 (openingKind35 (27+p.row))
          (source_opening_shape35 _ _ _ _ (by omega) (by have := p.bound; have := p.rail.capBound; omega) (p.rail.payloadWidth p.row p.bound))
          (by
            have row_bound : p.row < 4 := by have := p.bound; have := p.rail.capBound; omega
            unfold openingKind35
            split_ifs <;> first | decide | omega) (by simp only [openingAbsorb36s,openingRail35,source_opening_length35]; omega)
          j (by omega) true ⟨2,by omega⟩
        exact exclude (by simpa only [rawPhase36s,show ¬(2:Nat)=0 by decide,if_false,phaseInput35,decide_true,if_true,
          point,transcriptPointAddress70,H,nativeHash68,sigma,s,openingAbsorb36s] using key.symm)
    intro producer b consumer hidden window
    apply False.elim
    have faithful := eval_value65 H (honestCallGuarded21 s store) (a.1.2,a.2) (labelled_source_read36s H s store a (List.mem_of_getElem? ha))
    have value : H (transcriptPointAddress70 point) = u (.inl i) := (congrArg H addr).trans
      (faithful.trans (native_producer_value70 s0 store x u i a _ ha producer))
    obtain ⟨w,logged⟩ := hidden_log_mem64 _ _ b hidden
    rw [sim_native_history68] at logged
    obtain ⟨e,member,pair⟩ := List.mem_map.mp logged
    have eb : e.1.2 = b := congrArg Prod.fst pair
    have win : H (transcriptPointAddress70 point) ∈ windows56 s.publicInput.pubBytes.length e.1.2 := by rw [public_s,eb,value]; exact window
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
        exact opening_advance_semantic_not_window70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe q p.rail p.row row p.bound bound phase
          (by simpa only [←qa,prefixPointAddress36s,point,transcriptPointAddress70,H,nativeHash68,sigma,s,openingAbsorb36s] using win)
    · have mem := List.mem_of_getElem? q.seen
      have answers := row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s q.attempt q.target q.pre) q.z mem
      have dom := source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck q.attempt q.target q.reached q.pre q.z mem
      have ashape := semantic_shape35 s.publicInput.pubBytes.length q.z.before q.z.row q.z.tag q.z.payload
        (arithmetic_rows_bounds35 H s q.attempt q.target q.pre q.z mem).2 (arithmetic_rows_width36s H s q.attempt q.target q.pre q.z mem)
      rw [←qa] at win
      change _ ∈ windows56 s.publicInput.pubBytes.length (rowSlotRead36s s.publicInput q.z q.phase).1 at win
      rw [row_slot_address36s _ H q.z answers.1] at win
      rcases raw_phase_operand70 _ (public_guard35 s.publicInput guard_added).1 H _ _ ashape (winOff_semanticKind56 _ _) q.phase _ win with ⟨zero,eq⟩ | ⟨nonzero,eq⟩
      · exact arith_before q (eq.trans (semantic_state_read56 _ _ _ _))
      · exact transcript_other_answer_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point _ dom.1 (semanticKind35 q.z.row)
          (by change semanticKind35 q.z.row ≠ .advance; unfold semanticKind35; split_ifs <;> decide) ashape eq
    · cases q with
      | start q =>
        obtain ⟨pre,complete,state⟩ := opening_arithmetic_state35 H s q.attempt q.target q.material q.context q.seed q.semanticState q.opened
        have len := arithmetic_rows_complete_length35 H s q.attempt q.target pre complete
        obtain ⟨z,slot,last⟩ := row_end_last70 pre.material.semantic.state (arithmeticRows35 H s q.attempt q.target pre)
          (by intro empty; rw [empty] at len; cases len)
        let lastq : ArithPoint36s H s store := ⟨q.attempt,q.target,q.reached,pre,12-1,z,by simpa only [len] using slot,⟨2,by omega⟩⟩
        have dom := source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck q.attempt q.target q.reached pre z (List.mem_of_getElem? slot)
        have eq : H (transcriptPointAddress70 point) = q.semanticState := by
          rw [←qa] at win
          change _ ∈ windows56 s.publicInput.pubBytes.length (OpeningFrame5.start s.variant q.semanticState).address at win
          rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (opening_start_shape35 _ _ _)] at win
          simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,opening_start_read56] using win
        have answers := row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s q.attempt q.target pre) z (List.mem_of_getElem? slot)
        have key := injective (p.rail.reads.2 p.row p.bound).2 dom.2
          (eq.trans (state.trans ((arithmetic_rows_complete_end35 H s q.attempt q.target pre complete).symm.trans (last.trans answers.2.2))))
        have exclude := source_arithmetic_opening_raw_ne36s s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe p.rail
          q.attempt q.target q.reached pre p.row _ p.bound z slot ⟨2,by omega⟩ ⟨2,by omega⟩
        exact exclude (by simpa only [rowSlotRead36s,rawPhase36s,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,if_false,
          phaseInput35,decide_true,if_true,point,transcriptPointAddress70,H,nativeHash68,sigma,s,openingAbsorb36s] using key.symm)
      | salt q =>
        have sh := prelude_point_shape36s H s store guard_added q
        have diff : preludePointKind36s q ≠ kind := by
          intro eq; rw [←eq] at kind_ok; cases q <;> simp only [preludePointKind36s,extraKind35,TranscriptKind70] at kind_ok
        exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 _ _ _ _ sh shape diff qa
      | tree q => exact transcript_forest_not_window70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point q (by rwa [←qa] at win)
      | tail q =>
        cases q with
        | row q =>
          have joined := opening_advance_consumer70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe
            p.rail q.rail p.row q.row p.bound q.bound q.phase
            (by simpa only [←qa,openingSlotAddress36s,openingTailAddress36s,openingPointAddress36s,point,transcriptPointAddress70,H,nativeHash68,sigma,s,openingAbsorb36s] using win)
          apply expose
          · rw [←qs]; exact joined.1.symm.trans pattempt
          · rw [←qs]; exact ⟨Or.inl ⟨by omega,by have := q.bound; have := q.rail.capBound; omega⟩,q.phase.isLt⟩
        | query q =>
          rw [←qa] at win
          change _ ∈ windows56 s.publicInput.pubBytes.length (queryPointAddress36s q) at win
          rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (query_point_shape36s H s store q)] at win
          cases q with
          | root q =>
            have eq : H (transcriptPointAddress70 point) =
                railBefore35 H (OpeningFrame5.start s.variant q.semanticState).address (scannerRail36s H s store q) 4 := by
              rw [scanner_before36s]
              simpa only [queryPointKind36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,
                queryPointAddress36s,scannerRoot36s,source_opening_state_read56] using win
            have joined := opening_advance_successor70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe
              p.rail (sourceOpeningFullRail36s s store (cut38 store) (fun j => u (.inl j)) sigma precheck q) p.row 4 p.bound (by rfl) eq
            apply expose
            · rw [←qs]; exact joined.1.symm.trans pattempt
            · rw [←qs]; trivial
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
  · have eq := congrArg Prod.snd (sitep.trans sitea)
    change Site33.opening 32 p.phase.val = .opening (27+r.val) 2 at eq
    have rows := (Site33.opening.inj eq).1
    have := r.isLt
    omega

#print axioms native_publishing_reverse_opening_step70
end PTOP.AspisPrivacyCertificate62
