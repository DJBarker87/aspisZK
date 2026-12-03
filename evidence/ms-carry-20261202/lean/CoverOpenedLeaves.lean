import CoverSaltOracle
import CoverLateRowsReplay
import CoverSelectedRow14

/-! Native byte-address membership for all 22 opened C1 leaves (0x71) and
all 22 opened C2 leaves (0xf1) at the actual public-publisher encoding, for
arbitrary leaf salts. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.LinkModelPivot
open PTOP.SpecAttempt (Public)
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeArithmetic27P
open PTOP.ComposeChallenge40P PTOP.ComposeFactor33P PTOP.ComposeInstance42P
open PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.ComposeReadback50P PTOP.ComposeReplayX PTOP.ComposeSeparation36sP
open PTOP.ComposeFinal52P PTOP.ComposeFinal53
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] publicIssued issued42 valueT supportT sE sMT guarded33
  preludeCode treeCode semanticCode c2Code3 publicJoint
  PModel.offset readSet ComposeP.addresses List.ofFn publicTCReader decodeReceived40

private theorem leafEvent_mem_closed_salt (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (h : Nat) (root : State) (idx : Nat) (hidx : idx < 2^h) :
    ∀ level : Nat, PModel.leafEvent x H d root idx ∈ PModel.closed x H d h root level
  | 0 => by
      unfold PModel.closed
      simp only [List.range_zero, List.flatMap_nil, List.append_nil]
      exact List.mem_map.mpr ⟨idx, List.mem_range.mpr (by simpa only [PModel.width, Nat.sub_zero] using hidx), rfl⟩
  | level + 1 => by
      unfold PModel.closed
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨idx, List.mem_range.mpr (by simpa only [PModel.width, Nat.sub_zero] using hidx), rfl⟩

theorem tree_leaf_mem (x : AspisRR.Public) (d : PModel.Input) (h : Nat)
    (idx : Nat) (hidx : idx < 2^h) :
    frameAddress x (.leaf 0x71 (d.payload idx) (d.salt idx)) ∈
      ComposeP.addresses (PModel.offset h (h+1) + 1) (treeCode x d h) := by
  let H : Hash := fun _ => 0
  have hit := byte_eval_mem H (treeCode x d h)
    (frameAddress x (.leaf 0x71 (d.payload idx) (d.salt idx)), 0) (by
      rw [treeCode_eval]
      dsimp only [PModel.run]
      rw [sreads_append]
      apply List.mem_append_left
      unfold sreads
      apply List.mem_flatMap.mpr
      refine ⟨PModel.leafEvent x H d (PModel.foldRow x H d h 0) idx,
        (PModel.build_exact x H d h (PModel.foldRow x H d h 0) h).2.symm ▸
          leafEvent_mem_closed_salt x H d h _ idx hidx h, ?_⟩
      simp only [PModel.leafEvent, PModel.leaf, PModel.leafWord, SEvent.erase,
        PVSim.Round23.eventReads, H, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_singleton])
  simpa only [c1_full_count36s] using hit

theorem c2_leaf_mem (x : AspisRR.Public) (d : PModel.Input) (h : Nat)
    (idx : Nat) (hidx : idx < 2^h) :
    frameAddress x (.leaf 0xf1 (d.payload idx) (d.salt idx)) ∈
      ComposeP.addresses (PModel.offset h (h+1)) (c2Code3 x d h) := by
  let H : Hash := fun _ => 0
  have hl : (eval H (c2Code3 x d h)).1.length = PModel.offset h (h+1) :=
    native_tree_count36s x H d .c2 h
  rw [← hl]
  apply byte_eval_mem H (c2Code3 x d h)
    (frameAddress x (.leaf 0xf1 (d.payload idx) (d.salt idx)), 0)
  rw [c2Code3_eval]
  dsimp only
  rw [← body_c2_events3, ← body_c2_reads3]
  apply List.mem_map.mpr
  refine ⟨(frameAddress x (.leaf 0x71 (d.payload idx) (d.salt idx)), 0), ?_, ?_⟩
  · unfold bodyEvents3 sreads
    apply List.mem_flatMap.mpr
    refine ⟨PModel.leafEvent x (Semantic.c2Hash H) d (PModel.foldRow x (Semantic.c2Hash H) d h 0) idx,
      List.mem_append_left _ (leafEvent_mem_closed_salt x (Semantic.c2Hash H) d h _ idx hidx h), ?_⟩
    simp only [PModel.leafEvent, PModel.leaf, PModel.leafWord, SEvent.erase,
      PVSim.Round23.eventReads, Semantic.c2Hash, H, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton]
  · simp only [Prod.mk.injEq, and_true]
    simp only [Semantic.c2Address, frameAddress, AspisRR.Fixed.saltedLeafAddress,
      AspisR1.BinMerkle32Leaf.leafInput]
    rfl

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

theorem statement_public_c1_c2_leaves (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50)
    (entry : publicEntry (pubView a.s a.store) pc)
    (t : ReplayTC → State)
    (early : a.earlyGuard (List.ofFn (decodeReceived40 (publicTCReader t)).alpha) = true)
    (y : UT pivot a.base (publicIssued a.g (canonicalRep22 a.base a.words a.tower)
      a.ext a.queryPoint a.foldPoint (publicTCReader t)) × V F E 10 64 22)
    (hy : y ∈ supportT pivot a.base a.terminal (publicIssued a.g
      (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (publicTCReader t)))
    (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot a.g a.base a.words
      (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin
        (countShape_of_family pivot a.g a.hfacts a.hcode)) a.tower u ≠ none)
    (pass : specPassT pivot a.base (ConcreteSources.aSource a.base 10)
      (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
      (publicIssued a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (publicTCReader t))
      (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))) :
    ∀ (i : Fin 22) (salt : State),
      frameAddress a.s.publicInput (.leaf 0x71
        (c1fromOrig50 (canonicalRep22 a.base a.words a.tower) (injectU y.1.val + y.2.2).2.2.2.1 i) salt) ∈
        AD57 a.s a.store ∧
      frameAddress a.s.publicInput (.leaf 0xf1
        (c2fromOrig50 (canonicalRep22 a.base a.words a.tower) (injectU y.1.val + y.2.2).2.2.2.1 i) salt) ∈
        AD57 a.s a.store := by
  intro i salt
  let s' := withCoins50 a.s pc
  let rep := canonicalRep22 a.base a.words a.tower
  let L := layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin
    (countShape_of_family pivot a.g a.hfacts a.hcode)
  let alpha := List.ofFn (decodeReceived40 (publicTCReader t)).alpha
  have halpha_len : alpha.length = 10 := by simp [alpha]
  obtain ⟨lambda, chi, tc, masks, clear, update, hm⟩ :=
    statement_native_late_masks a epsChk h pc entry alpha halpha_len early t y hy pass
  have hl0 := congrArg ReceivedPublic27.lambda update
  have hc0 := congrArg ReceivedPublic27.chi update
  have hl : lambda40 (tcReader40 (guarded33 s' a.store) tc) = Semantic.sample lambda := by
    simpa only [decodeReceived40, mkRec40] using hl0
  have hc : chi40 (tcReader40 (guarded33 s' a.store) tc) = Semantic.sample chi := by
    simpa only [decodeReceived40, mkRec40] using hc0
  have helpers : helperClear23 a.pre a.index a.variant (rep (Semantic.sample lambda))
      (rep (Semantic.sample chi)) := by
    unfold poleTC45 at clear
    rw [hl, hc] at clear
    exact not_not.mp clear
  have helper := statement_fixed_helper a epsChk h pc (Semantic.sample lambda) (Semantic.sample chi) helpers
  have ent : EntersMaterial44 s' a.store := (entry_public a.s a.store pc).mpr entry
  obtain ⟨H, ready, ha, hsource, hpay_enc, hc1_salt, hc2_salt⟩ :=
    selected_masks_prelude_salts a.g a.base a.words L a.tower s' a.store h.precheck_added ent u success masks salt
  obtain ⟨Lp, r, path, heq, bound⟩ := prelude_record_path s' a.store H
  have accepted : r.2.outcome = .Accepted ready := by rw [heq]; exact ha
  let later_tc := unpack_public27 (decodeTC40 (guarded33 s' a.store) tc).1
  let c := challengeOf22 a.g rep a.ext a.queryPoint a.foldPoint later_tc
  let T := instanceWitness22 pivot a.g rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint later_tc
  have hT := hW42 pivot a.g a.base rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint s' a.store h.hpre tc
  have hfull := injectU_valueT_eq_fullOf23 a.g a.base a.terminal c T hT masks
  dsimp only at hfull
  unfold issued42 W42 issued40 at hm
  have hfull_late : (fullOf23 pivot a.g a.base a.terminal c T masks).2 = (injectU y.1.val + y.2.2).2 :=
    hfull.symm ▸ hm.2.2
  let C := sourceColumns pivot a.g.inactive (ConcreteSources.aSource a.base 10)
    (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
    T masks.1 masks.2
  have hcol : columnsAt23 pivot a.g a.base L a.words a.tower a.pre a.index a.variant (restrictReady21 ready)
      (rep (Semantic.sample lambda)) (rep (Semantic.sample chi)) = C := by
    have hc_att := columns_attachment23 pivot a.g a.base L a.words a.tower rep a.ext a.pre a.index a.variant
      a.queryPoint a.foldPoint (restrictReady21 ready) later_tc masks hsource
    have hlam' : Semantic.sample lambda = later_tc.lambda := hl0.symm
    have hchi' : Semantic.sample chi = later_tc.chi := hc0.symm
    rw [hlam', hchi']
    exact hc_att
  have hq_lt : c.queries i < 2^18 := by
    change later_tc.queries.getD i.val 0 < 2^18
    unfold later_tc unpack_public27
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
    simp only [List.getElem_ofFn, Option.getD_some]
    exact ((decodeTC40 (guarded33 s' a.store) tc).1.queries i).isLt
  have hpoint : ∀ (s : Fin 4) (l : Fin 29),
      circleL (a.domain (4 * c.queries i + s.val)).1 (a.domain (4 * c.queries i + s.val)).2
        (coefficient a.g.order (C l)) =
      originals c.order c.cx c.cy C i s l := by
    intro s l
    rw [h.chart (c.queries i) hq_lt s]
    exact circle_fibre24 (coefficient a.g.order (C l)) (c.cx i) (c.cy i) s
  constructor
  · have hc1_pay : ready.payload (c.queries i) =
        c1fromOrig50 rep (injectU y.1.val + y.2.2).2.2.2.1 i := by
      rw [← hfull_late, hpay_enc]
      have henc : (attemptData7 (backbone21 s').data 0 a.store).encoder =
          encoderC123 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant a.domain := by
        dsimp only [s']
        rw [h.instance_added]
        rfl
      rw [henc, encoderC1_value23]
      change (c1Leaf23 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant a.domain
        {restrictReady21 ready with payload := fun _ => []} (c.queries i)).val = _
      rw [congrArg Subtype.val (c1_words27 pivot a.g a.base a.words rep L a.tower a.pre a.index a.variant a.domain
        (restrictReady21 ready) (fun _ => []) (c.queries i))]
      have h1 := c1_payload24 pivot a.g a.base a.words rep L a.tower a.pre a.index a.variant a.domain
        (restrictReady21 ready) (rep (Semantic.sample lambda)) (rep (Semantic.sample chi)) (c.queries i)
      rw [hcol] at h1
      unfold fullOf23 fullRecord lateMap
      exact h1.trans (c1_orig50 a.g rep C a.domain c i hpoint)
    apply prefix_mem_AD a.s a.store pc _ (Lp + (PModel.offset 18 19 + 1))
    · have ht := height18_count36s; omega
    · apply after_prelude_subset s' a.store h.precheck_added Lp _ r path
      unfold afterPrelude314m; dsimp only; rw [accepted]
      apply byte_bind_left
      have hleaf := tree_leaf_mem a.s.publicInput (input (nonceId (attemptData7 (backbone21 s').data 0 a.store).coins.1) ready)
        18 (c.queries i) hq_lt
      change frameAddress a.s.publicInput (.leaf 0x71 (ready.payload (c.queries i)) (ready.c1Salt (c.queries i))) ∈ _ at hleaf
      rw [hc1_pay, hc1_salt (c.queries i) hq_lt] at hleaf
      exact hleaf
  · obtain ⟨raw, hs, hh, hpad, hlen, hsum⟩ := helper (restrictReady21 (restrictReady ready))
    have hp : Semantic.applyPadding (selectPadding14m s'.fallbackPadding (padding21 s') r.2) raw = .ok hs := by
      simpa only [selectPadding14m, accepted, padding21] using hpad
    have hcells : ∀ row, rep (hs.getD (L.phys.symm row).val Semantic.zero) =
        columnsAt23 pivot a.g a.base L a.words a.tower a.pre a.index a.variant (restrictReady21 ready)
          (rep (Semantic.sample lambda)) (rep (Semantic.sample chi)) 26 row := by
      have hh' : helper23 pivot a.g L rep a.pre a.index a.variant (Semantic.sample lambda) (Semantic.sample chi) = .ok raw := by
        rw [h.instance_added] at hh; exact hh
      have hp' : Semantic.applyPadding (padding23 pivot a.g a.base L a.words a.tower rep (restrictReady21 ready)) raw = .ok hs := by
        rw [h.instance_added, restrictReady21_twice] at hpad; exact hpad
      exact padded_helper27 pivot a.g a.base a.words rep L a.tower a.pre a.index a.variant
        a.terminalShape (addLaw52 a.base a.words a.tower) (restrictReady21 ready)
        (Semantic.sample lambda) (Semantic.sample chi) raw hs hh' hp'
    have hc2_pay : (backbone21 s').encodeC2 (restrictReady ready) hs (c.queries i) =
        c2fromOrig50 rep (injectU y.1.val + y.2.2).2.2.2.1 i := by
      rw [← hfull_late]
      have henc2 : (backbone21 s').encodeC2 (restrictReady ready) hs (c.queries i) =
          encodeC223 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant a.domain
            (restrictReady21 ready) hs (c.queries i) := by
        change (withCoins50 a.s pc).encodeC2 (restrictReady21 (restrictReady ready)) hs (c.queries i) = _
        rw [h.instance_added, restrictReady21_twice]
        rfl
      rw [henc2]
      have h2 := c2_payload24 pivot a.g a.base a.words rep L a.tower a.pre a.index a.variant a.domain
        (restrictReady21 ready) hs (rep (Semantic.sample lambda)) (rep (Semantic.sample chi)) (c.queries i) hcells
      rw [hcol] at h2
      unfold fullOf23 fullRecord lateMap
      exact h2.trans (c2_orig50 a.g rep C a.domain c i hpoint)
    apply prefix_mem_AD a.s a.store pc _ (Lp + ((PModel.offset 18 19 + 1) + (3 + (3 + PModel.offset 18 19))))
    · have ht := height18_count36s; omega
    · apply after_prelude_subset s' a.store h.precheck_added Lp _ r path
      unfold afterPrelude314m; dsimp only; rw [accepted]
      obtain ⟨tree, pt, _⟩ := tree_lastState_path a.s.publicInput _ 18 0
      apply byte_bind_cont pt
      apply byte_bind_left
      obtain ⟨z0, p0, e0, _⟩ := step_value_state_path a.s.publicInput _ lambda 0 0 0 []
      obtain ⟨z1, p1, e1, _⟩ := step_value_state_path a.s.publicInput z0.state chi 0 1 0 []
      unfold semanticCode
      apply byte_bind_cont p0 _ (3 + PModel.offset 18 19)
      apply byte_bind_cont p1 _ (PModel.offset 18 19)
      simp only [s', e0, e1, hh, hp, hlen, hsum, ne_eq, not_true_eq_false, ite_false]
      apply byte_bind_left
      have hleaf := c2_leaf_mem a.s.publicInput
        (Semantic.c2Input (nonceId (attemptData7 (backbone21 s').data 0 a.store).coins.1) ready hs
          (fun _ => (backbone21 s').encodeC2 (restrictReady ready))) 18 (c.queries i) hq_lt
      change frameAddress a.s.publicInput (.leaf 0xf1
        ((backbone21 s').encodeC2 (restrictReady ready) hs (c.queries i)) (ready.c2Salt (c.queries i))) ∈ _ at hleaf
      rw [hc2_pay, hc2_salt (c.queries i) hq_lt] at hleaf
      exact hleaf

end ManySpend.Cover
end
#print axioms ManySpend.Cover.statement_public_c1_c2_leaves
