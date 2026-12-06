import AspisPrivacyCertificate63_70jt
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

/-- Remaining ADDED advance boundary after the prefix part of the SAME
native reverse step. This is an owed proposition, not an adopted supplier. -/
def PublishedAdvanceTailClosure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u : J57 → State),
    Good65 s0 store publish0 Dc67 x u → ∀ (k : Fin 8) (pub : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub →
    ∀ (t : Nat), t ∈ remainingTranscriptIndices70 → t ≠ 0 → t ≠ 82 → t ≠ 114 → 48 ≤ t →
    ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
    (nativeHistory68 s0 store x u)[i.val]? = some a → a.1.1 = (k.val,transcriptCoordinateX t) →
    RemainingReverseClosure70 s0 store publish0 x u i

/-- All source/consumer joins stay inside the same native step. The
ADDED tail boundary is explicit; the original chain induction is not repeated. -/
theorem native_publishing_reverse_step70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (advances_tail_added : PublishedAdvanceTailClosure70 s0 store publish0) :
    PublishedAdvanceReverseClosure70 s0 store publish0 ∧ PublishedTranscriptChainStep70 s0 store publish0 := by
  have advances : PublishedAdvanceReverseClosure70 s0 store publish0 := by
    intro x u gu k pub hp t ht n0 n82 n114 i a ha ca
    by_cases tail : 48 ≤ t
    · exact advances_tail_added x u gu k pub hp t ht n0 n82 n114 tail i a ha ca
    have tb : t < 115 := by
      have h := ht
      simp only [remainingTranscriptIndices70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
        List.mem_map,List.mem_range] at h
      simp only [or_assoc] at h
      rcases h with h | h | ⟨r,hr,h⟩ | h | h | h | h | ⟨j,hj,h⟩ | h <;> omega
    have h39 := (published_advance_census70 ⟨t,tb⟩).mp ⟨ht,n0,n82,n114⟩
    have semsite : ∃ r : Fin 27, t = 3+3*r.val ∧ r.val < 15 ∧
        site33 (transcriptCoordinateX t).1 (transcriptCoordinateX t).2 = .semantic r.val 2 := by
      rcases published_advance_sites70 ⟨t,tb⟩ h39 with ⟨r,eq,site⟩ | ⟨r,eq,site⟩ | ⟨j,eq,site⟩
      · change t = 3+3*r.val at eq
        exact ⟨r,eq,by omega,site⟩
      · change t = 85+3*r.val at eq
        omega
      · change t = 97+2*j.val at eq
        omega
    obtain ⟨r,index,r15,sitet⟩ := semsite
    have sitea : callSite36s a.1.1 = (k.val,Site33.semantic r.val 2) := by
      rw [ca]
      exact Prod.ext rfl sitet
    have origin := native_advance_origin_bound70 s0 store x u guard_added c2width_added a (List.mem_of_getElem? ha)
      (by rw [sitea]; rfl)
    let s := withCoins50 s0 (jointCoins62 u)
    let H := nativeHash68 s0 store x u
    let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
    let domain := sourceWhole35 s store (cut38 store) (fun j => u (.inl j)) sigma
    have public_s : s.publicInput = s0.publicInput := (withCoins_public50 s0 (jointCoins62 u)).1
    have precheck := (native_published_stage63 s store H k.val pub hp).1
    have safe := good_source_safe65 s0 store publish0 Dc67 x u gu
    have injective := source_injective35 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe
    rcases origin with ⟨p,rp,pbound,p15,addr,sitep⟩ | ⟨p,ph,addr,sitep⟩ | ⟨p,ph,addr,sitep⟩ | ⟨p,j,jb,addr,sitep⟩ | ⟨p,ph,addr,sitep⟩
    · have pattempt : p.attempt = k.val := congrArg Prod.fst (sitep.trans sitea)
      intro producer b consumer hidden window
      apply False.elim
      have faithful := eval_value65 H (honestCallGuarded21 s store) (a.1.2,a.2)
        (labelled_source_read36s H s store a (List.mem_of_getElem? ha))
      have value : H (advanceInput (H (semanticAbsorb36s p rp))) = u (.inl i) :=
        (congrArg H addr).trans (faithful.trans (native_producer_value70 s0 store x u i a _ ha producer))
      obtain ⟨w,logged⟩ := hidden_log_mem64 _ _ b hidden
      rw [sim_native_history68] at logged
      obtain ⟨e,member,pair⟩ := List.mem_map.mp logged
      have eb : e.1.2 = b := congrArg Prod.fst pair
      have window_e : H (advanceInput (H (semanticAbsorb36s p rp))) ∈ windows56 s.publicInput.pubBytes.length e.1.2 := by
        rw [public_s,eb,value]
        exact window
      have hidden_e : hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 := by rwa [eb]
      have consumer_e : TranscriptConsumer70 s store (cut38 store) (fun j => u (.inl j)) sigma e.1.2 := by rwa [eb]
      obtain ⟨kind,kind_ok,shape⟩ := transcript_consumer_shape70 s store (cut38 store) (fun j => u (.inl j)) sigma e.1.2 consumer_e
      have points := native_transcript_point70 s0 store x u guard_added c2width_added e member kind kind_ok (by rwa [public_s] at shape)
      let point : TranscriptPoint70 H s store domain :=
        ⟨advanceInput (H (semanticAbsorb36s p rp)),.advance,trivial,advance_shape35 _ _,(p.reads.2 rp pbound).2⟩
      have orbit_ne (q : ScannedAttempt36s H s store) (j : Nat) (jb : j ≤ 8) :
          H (advanceInput (H (semanticAbsorb36s p rp))) ≠ advanceOrbit35 H (H (scannerRoot36s H s store q)) j := by
        have dom := source_scanner_orbit_domain36s s store (cut38 store) (fun j => u (.inl j)) sigma precheck q
        cases j with
        | zero =>
          exact transcript_other_answer_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point _ dom.1
            .open31 (by change Kind35.open31 ≠ .advance; decide) (scanner_root_shape36s H s store q)
        | succ j =>
          intro eq
          have equal := injective (p.reads.2 rp pbound).2 (dom.2 j (by omega)) eq
          have exclude := source_scanner_other_raw_ne36s s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe q
            (semanticAbsorb36s p rp) (p.reads.2 rp pbound).1 (semanticKind35 rp)
            (semantic_shape35 _ _ _ _ _ (by have := p.capBound; omega) (p.payloadWidth rp pbound))
            (by unfold semanticKind35; split_ifs <;> decide)
            (by simp only [semanticAbsorb36s,semanticRail35,semantic_length35]; omega) j (by omega) true ⟨2,by omega⟩
          exact exclude equal.symm
      rcases points with ⟨q,qa,qs⟩ | ⟨q,qa,qs⟩ | ⟨q,qa,qs⟩
      · cases q with
        | forest q =>
          exact transcript_forest_not_window70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point q
            (by simpa only [←qa,prefixPointAddress36s,point,transcriptPointAddress70,H,nativeHash68,sigma] using window_e)
        | start q =>
          let f := sourceC1Forest36s s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck
            q.attempt q.target q.reached q.ready q.source q.accepted
          let root : ForestPoint36s H s store domain := ⟨f,18,le_rfl,0,by simp [PModel.width]⟩
          have win : H (advanceInput (H (semanticAbsorb36s p rp))) ∈ windows56 s.publicInput.pubBytes.length (semanticRoot36s q) := by
            simpa only [←qa,prefixPointAddress36s] using window_e
          have rwindows : windows56 s.publicInput.pubBytes.length (semanticRoot36s q) = [H (forestPointAddress36s root)] := by
            change windows56 s.publicInput.pubBytes.length (semanticStartAddress s.publicInput (H (forestPointAddress36s root))) = _
            rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (semantic_start_shape35 s.publicInput _)]
            simp only [winOff56,Option.toList_some,List.map_cons,List.map_nil,semantic_root_read56]
          rw [rwindows,List.mem_singleton] at win
          exact transcript_other_answer_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point _
            (f.reads.2 18 le_rfl 0 (by simp [PModel.width])) (forestPointKind36s root)
            (by change forestPointKind36s root ≠ .advance; unfold forestPointKind36s treeKind36s; split_ifs <;> cases root.source.tree <;> decide)
            (forest_point_shape36s H s store domain root) win
        | row q row bound phase =>
          have keys := semantic_advance_consumer70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe
            p q rp row pbound bound phase (by simpa only [←qa,prefixPointAddress36s,point,transcriptPointAddress70,H,nativeHash68,sigma] using window_e)
          have exposed := native_published_transcript_site_public70 s0 store publish0 x u guard_added c2width_added k pub hp e member
            (by rw [←qs]; exact keys.1.symm.trans pattempt)
            (by rw [←qs]; change row < 27 ∧ phase.val < 3; exact ⟨by have := q.capBound; omega,phase.isLt⟩)
          exact exposed hidden_e
      · have keys := semantic_advance_arith_consumer70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe
          p rp pbound p15 q (by simpa only [←qa] using window_e)
        have exposed := native_published_transcript_site_public70 s0 store publish0 x u guard_added c2width_added k pub hp e member
          (by rw [←qs]; exact keys.1.symm.trans pattempt)
          (by rw [←qs]; change 15+q.row < 27 ∧ q.phase.val < 3; rw [keys.2.1]; exact ⟨by omega,q.phase.isLt⟩)
        exact exposed hidden_e
      · cases q with
        | start q =>
          obtain ⟨pre,complete,state⟩ := opening_arithmetic_state35 H s q.attempt q.target q.material q.context q.seed q.semanticState q.opened
          have len := arithmetic_rows_complete_length35 H s q.attempt q.target pre complete
          obtain ⟨z,slot,lastdom,last⟩ := row_chain_end_preimage70 s.publicInput H domain 15 pre.material.semantic.state _
            (arithmetic_rows_chain35 H s q.attempt q.target pre)
            (source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck q.attempt q.target q.reached pre)
            (by intro empty; rw [empty] at len; cases len)
          have win : H (advanceInput (H (semanticAbsorb36s p rp))) = q.semanticState := by
            have win := window_e
            rw [←qa] at win
            change _ ∈ windows56 s.publicInput.pubBytes.length (OpeningFrame5.start s.variant q.semanticState).address at win
            rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (opening_start_shape35 _ _ _)] at win
            simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,opening_start_read56] using win
          have endstate := arithmetic_rows_complete_end35 H s q.attempt q.target pre complete
          have eq := injective (p.reads.2 rp pbound).2 lastdom (win.trans (state.trans (endstate.symm.trans last)))
          exact source_semantic_arithmetic_raw_ne_lt15_36s s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe
            p q.attempt q.target q.reached pre rp _ pbound p15 z slot ⟨2,by omega⟩ ⟨2,by omega⟩ eq
        | salt q =>
          have sh := prelude_point_shape36s H s store guard_added q
          have diff : preludePointKind36s q ≠ kind := by
            intro eq
            rw [←eq] at kind_ok
            cases q <;> simp only [preludePointKind36s,extraKind35,TranscriptKind70] at kind_ok
          exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 _ _ _ _ sh shape diff qa
        | tree q =>
          exact transcript_forest_not_window70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe point q
            (by simpa only [←qa,openingSlotAddress36s,point,transcriptPointAddress70,H,nativeHash68,sigma] using window_e)
        | tail q =>
          cases q with
          | row q =>
            exact semantic_advance_opening_not_window70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe
              p q.rail rp q.row pbound q.bound q.phase (by simpa only [←qa,openingSlotAddress36s,openingTailAddress36s,openingPointAddress36s] using window_e)
          | query q =>
            have win := window_e
            rw [←qa] at win
            change _ ∈ windows56 s.publicInput.pubBytes.length (queryPointAddress36s q) at win
            rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (query_point_shape36s H s store q)] at win
            cases q with
            | root q =>
              have exclude := semantic_advance_opening_before_ne70 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe
                p (sourceOpeningFullRail36s s store (cut38 store) (fun j => u (.inl j)) sigma precheck q) rp 4 pbound (by rfl)
              dsimp only [sourceOpeningFullRail36s,openedOfScan36s] at exclude
              change H (advanceInput (H (semanticAbsorb36s p rp))) ≠ railBefore35 H
                (OpeningFrame5.start s.variant q.semanticState).address (scannerRail36s H s store q) 4 at exclude
              rw [scanner_before36s] at exclude
              exact exclude (by simpa only [queryPointKind36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,
                queryPointAddress36s,scannerRoot36s,source_opening_state_read56] using win)
            | pair q j jb phase =>
              apply orbit_ne q j (by omega)
              cases phase <;> simpa only [queryPointKind36s,queryPointAddress36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,
                List.mem_singleton,phaseInput35,Bool.false_eq_true,ite_false,ite_true,squeeze_state_read56,advance_state_read56,point,transcriptPointAddress70,H,nativeHash68,sigma] using win
          | rho q =>
            have win := window_e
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
              · simpa only [phaseInput35,two,decide_true,ite_true,advance_state_read56,point,transcriptPointAddress70,H,nativeHash68,sigma] using win
              · simpa only [phaseInput35,two,decide_false,Bool.false_eq_true,ite_false,squeeze_state_read56,point,transcriptPointAddress70,H,nativeHash68,sigma] using win
    · have eq := congrArg Prod.snd (sitep.trans sitea)
      change Site33.semantic (15+p.row) p.phase.val = .semantic r.val 2 at eq
      have := (Site33.semantic.inj eq).1
      omega
    · have eq := congrArg Prod.snd (sitep.trans sitea)
      change Site33.opening (27+p.row) p.phase.val = .semantic r.val 2 at eq
      cases eq
    · have eq := congrArg Prod.snd (sitep.trans sitea)
      cases eq
    · have eq := congrArg Prod.snd (sitep.trans sitea)
      change Site33.opening 32 p.phase.val = .semantic r.val 2 at eq
      cases eq
  exact ⟨advances,native_publishing_chain_step_of_advances70 s0 store publish0 guard_added c2width_added advances⟩

#print axioms native_publishing_reverse_step70
end PTOP.AspisPrivacyCertificate62
