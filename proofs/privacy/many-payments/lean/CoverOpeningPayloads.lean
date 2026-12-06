import CoverLateRowsReplay
import CoverSelectedCircle
import CoverOpeningRho

/-! Native byte-address membership for opening payload rows 27..30, scanner
payload row 31, and all 22 folded leaves at the actual public-publisher encoding. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.LinkModelPivot
open PTOP.SpecAttempt (Public)
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeReadback50P PTOP.ComposeReplayX PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic25P PTOP.ComposeFinal53 AspisRR.Repaired
open PTOP.ComposeArithmetic27P PTOP.ComposeChallenge40P PTOP.ComposeFactor33P
open PTOP.ComposeInstance42P PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] publicIssued issued42 valueT supportT sE sMT guarded33
  saltsCode foldedTreeCode6 PModel.offset readSet ComposeP.addresses List.ofFn publicTCReader decodeReceived40

theorem blockCode5_path (s : State) (r : Nat) (p : Bytes) (u v w : State) :
    PPath (blockCode5 s r p) 3 ⟨s,r,p,u,v,w⟩ := by
  unfold blockCode5
  exact PPath.ask _ _ u (PPath.ask _ _ v (PPath.ask _ _ w (PPath.done _)))

theorem leafEvent_mem_closed (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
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

theorem folded_tree_root_path (x : AspisRR.Public) (d : PModel.Input) (h : Nat) (root : State) :
    ∃ tv, PPath (foldedTreeCode6 x d h) (PModel.offset h (h+1)) tv ∧ tv.1 = root := by
  let H : Hash := fun _ => root
  have hp := ppath_eval44 H (foldedTreeCode6 x d h)
  have hl : (eval H (foldedTreeCode6 x d h)).1.length = PModel.offset h (h+1) :=
    native_tree_count36s x H d .folded h
  rw [hl] at hp
  refine ⟨_, hp, ?_⟩
  rw [foldedTreeCode6_eval]
  cases h <;> simp [foldedRoot6, PModel.foldRow, PModel.leafWord, PModel.parentRow, foldedHash6, H]

theorem salts_const_eval (ctx : Context) (seed : State) (tag : Fin 256) (salt : State) :
    ∀ l : List Nat, (eval (fun _ => salt) (saltsCode ctx seed tag l)).2.1 =
      List.replicate l.length salt
  | [] => by unfold saltsCode; rfl
  | i :: rest => by
      unfold saltsCode
      simp only [askAll_eval, eval_bind, eval, List.map_cons, List.map_nil, answerAt,
        List.getElem?_cons_zero, Option.getD_some, List.length_cons, List.replicate_succ]
      exact congrArg (List.cons salt) (salts_const_eval ctx seed tag salt rest)

theorem salts_const_path (ctx : Context) (seed : State) (tag : Fin 256) (n : Nat) (salt : State) :
    ∃ sv, PPath (record (saltsCode ctx seed tag (List.range n))) (2*n) sv ∧
      ∀ i, i < n → answerAt sv.2.1 i = salt := by
  let H : Hash := fun _ => salt
  have hp := ppath_eval44 H (saltsCode ctx seed tag (List.range n))
  rw [salts_pair_rows36s, pair_rows_length36s, List.length_range] at hp
  obtain ⟨trace, hr⟩ := record_program_path hp
  refine ⟨(trace, (eval H (saltsCode ctx seed tag (List.range n))).2), hr, ?_⟩
  intro i hi
  have hrep := salts_const_eval ctx seed tag salt (List.range n)
  rw [List.length_range] at hrep
  change answerAt (eval (fun _ => salt) (saltsCode ctx seed tag (List.range n))).2.1 i = salt
  rw [hrep, answerAt, List.getElem?_replicate, if_pos hi]
  rfl

theorem folded_tree_leaf_mem (x : AspisRR.Public) (d : PModel.Input) (h : Nat)
    (idx : Nat) (hidx : idx < 2^h) :
    frameAddress x (.leaf 0x72 (d.payload idx) (d.salt idx)) ∈
      ComposeP.addresses (PModel.offset h (h+1)) (foldedTreeCode6 x d h) := by
  let H : Hash := fun _ => 0
  have hl : (eval H (foldedTreeCode6 x d h)).1.length = PModel.offset h (h+1) :=
    native_tree_count36s x H d .folded h
  rw [← hl]
  apply byte_eval_mem H (foldedTreeCode6 x d h)
    (frameAddress x (.leaf 0x72 (d.payload idx) (d.salt idx)), 0)
  rw [foldedTreeCode6_eval]
  dsimp only
  rw [← folded_reads6]
  apply List.mem_map.mpr
  refine ⟨(frameAddress x (.leaf 0x71 (d.payload idx) (d.salt idx)), 0), ?_, ?_⟩
  · unfold bodyEvents3 sreads
    apply List.mem_flatMap.mpr
    refine ⟨PModel.leafEvent x (foldedHash6 H) d (PModel.foldRow x (foldedHash6 H) d h 0) idx,
      List.mem_append_left _ (leafEvent_mem_closed x (foldedHash6 H) d h _ idx hidx h), ?_⟩
    simp only [PModel.leafEvent, PModel.leaf, PModel.leafWord, SEvent.erase,
      PVSim.Round23.eventReads, foldedHash6, H, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton]
  · simp only [Prod.mk.injEq, and_true]
    simp only [foldedAddress6, frameAddress, AspisRR.Fixed.saltedLeafAddress,
      AspisR1.BinMerkle32Leaf.leafInput]
    rfl

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

theorem public_payload_27_31
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (D : Full F E 10 64 22) (qs : List Nat)
    (tree : Block33 → Nat → State) (answers : List State) :
    let gp : GamePublication := ⟨pubOf50 g rep ext qs tree D, answers⟩
    gp.payload10 27 = (encodeE23 (fun l => ext.symm (g.embedding (D.2.1 1 l)))).val ∧
    gp.payload10 28 = (encodeE23 (fun _ : Fin 1 => ext.symm D.2.2.1)).val ∧
    gp.payload10 29 = (encodeE23 (fun k => ext.symm (D.2.2.2.2.1 k))).val ∧
    gp.payload10 30 = bytes (tree .opening (10+2*2^18+(PModel.offset 18 18 + 0))) ++
      (encodeE23 (fun k => ext.symm (D.2.2.2.2.2.1 k))).val ∧
    gp.payload10 31 = (encodeE23 (fun k => ext.symm (D.2.2.2.2.2.2.1 k))).val := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold GamePublication.payload10 pubOf50 recordsOf50
    simp only [List.cons_append, List.nil_append, List.find?_cons, show (14 : Nat) ≠ 27 by omega, decide_false]
    rw [find?_ofFn_skip 15 _ _ 27 (by omega) _ (fun q => by simp only [decide_eq_true_eq])]
    simp only [List.find?_cons, show (25 : Nat) ≠ 27 by omega, show (26 : Nat) ≠ 27 by omega,
      decide_false, decide_true, Option.map_some, Option.getD_some]
  · unfold GamePublication.payload10 pubOf50 recordsOf50
    simp only [List.cons_append, List.nil_append, List.find?_cons, show (14 : Nat) ≠ 28 by omega, decide_false]
    rw [find?_ofFn_skip 15 _ _ 28 (by omega) _ (fun q => by simp only [decide_eq_true_eq])]
    simp only [List.find?_cons, show (25 : Nat) ≠ 28 by omega, show (26 : Nat) ≠ 28 by omega,
      show (27 : Nat) ≠ 28 by omega, decide_false, decide_true, Option.map_some, Option.getD_some]
  · unfold GamePublication.payload10 pubOf50 recordsOf50
    simp only [List.cons_append, List.nil_append, List.find?_cons, show (14 : Nat) ≠ 29 by omega, decide_false]
    rw [find?_ofFn_skip 15 _ _ 29 (by omega) _ (fun q => by simp only [decide_eq_true_eq])]
    simp only [List.find?_cons, show (25 : Nat) ≠ 29 by omega, show (26 : Nat) ≠ 29 by omega,
      show (27 : Nat) ≠ 29 by omega, show (28 : Nat) ≠ 29 by omega,
      decide_false, decide_true, Option.map_some, Option.getD_some]
  · unfold GamePublication.payload10 pubOf50 recordsOf50
    simp only [List.cons_append, List.nil_append, List.find?_cons, show (14 : Nat) ≠ 30 by omega, decide_false]
    rw [find?_ofFn_skip 15 _ _ 30 (by omega) _ (fun q => by simp only [decide_eq_true_eq])]
    simp only [List.find?_cons, show (25 : Nat) ≠ 30 by omega, show (26 : Nat) ≠ 30 by omega,
      show (27 : Nat) ≠ 30 by omega, show (28 : Nat) ≠ 30 by omega, show (29 : Nat) ≠ 30 by omega,
      decide_false, decide_true, Option.map_some, Option.getD_some]
  · unfold GamePublication.payload10 pubOf50 recordsOf50
    simp only [List.cons_append, List.nil_append, List.find?_cons, show (14 : Nat) ≠ 31 by omega, decide_false]
    rw [find?_ofFn_skip 15 _ _ 31 (by omega) _ (fun q => by simp only [decide_eq_true_eq])]
    simp only [List.find?_cons, show (25 : Nat) ≠ 31 by omega, show (26 : Nat) ≠ 31 by omega,
      show (27 : Nat) ≠ 31 by omega, show (28 : Nat) ≠ 31 by omega, show (29 : Nat) ≠ 31 by omega,
      show (30 : Nat) ≠ 31 by omega, decide_false, decide_true, Option.map_some, Option.getD_some]

theorem opening_weights_eq
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (m : OpeningMaterial21) (c : PublicChallenges7)
    (halpha : m.alpha = c.alpha) (hz0 : m.z0 = c.z0) (hz1 : m.z1 = c.z1) :
    weights pivot (openingPublic23 g rep m (ext c.kappa)) =
      weights pivot (challengeOf22 g rep ext queryPoint foldPoint c) := by
  funext j
  unfold weights openingPublic23 challengeOf22
  simp only [halpha, hz0, hz1]
  congr 1

theorem statement_public_opening_replay (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50)
    (entry : publicEntry (pubView a.s a.store) pc)
    (t : ReplayTC → State)
    (early : a.earlyGuard (List.ofFn (decodeReceived40 (publicTCReader t)).alpha) = true)
    (hdist : (decodeReceived40 (publicTCReader t)).z0 ≠ (decodeReceived40 (publicTCReader t)).z1)
    (y : UT pivot a.base (publicIssued a.g (canonicalRep22 a.base a.words a.tower)
      a.ext a.queryPoint a.foldPoint (publicTCReader t)) × V F E 10 64 22)
    (hy : y ∈ supportT pivot a.base a.terminal (publicIssued a.g
      (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (publicTCReader t)))
    (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot a.g a.base a.words
      (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin
        (countShape_of_family pivot a.g a.hfacts a.hcode)) a.tower u ≠ none)
    (qs : List Nat) (tree : Block33 → Nat → State)
    (pass : specPassT pivot a.base (ConcreteSources.aSource a.base 10)
      (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
      (publicIssued a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (publicTCReader t))
      (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))) :
    let pub := pubOf50 a.g (canonicalRep22 a.base a.words a.tower) a.ext qs tree (injectU y.1.val+y.2.2)
    ∀ (answers : List State),
      (∀ r, 27 ≤ r → r < 31 → ∀ v,
        (OpeningFrame5.absorb v r (GamePublication.payload10 ⟨pub,answers⟩ r)).address ∈ AD57 a.s a.store) ∧
      (∀ v, (OpeningFrame5.absorb v 31 (GamePublication.payload10 ⟨pub,answers⟩ 31)).address ∈ AD57 a.s a.store) ∧
      (∀ (i : Fin 22) (salt : State),
        frameAddress a.s.publicInput (.leaf 0x72
          (encodeE23 (fun s : Fin 4 => a.ext.symm ((injectU y.1.val+y.2.2).2.2.2.2.2.2.2 i s))).val salt) ∈
          AD57 a.s a.store) := by
  intro pub answers
  let s' := withCoins50 a.s pc
  let rep := canonicalRep22 a.base a.words a.tower
  let L := layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin
    (countShape_of_family pivot a.g a.hfacts a.hcode)
  let alpha := List.ofFn (decodeReceived40 (publicTCReader t)).alpha
  have halpha_len : alpha.length = 10 := by simp [alpha]
  obtain ⟨lambda,chi,tc,masks,clear,update,hm⟩ :=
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
    rw [hl,hc] at clear
    exact not_not.mp clear
  have helper := statement_fixed_helper a epsChk h pc (Semantic.sample lambda) (Semantic.sample chi) helpers
  obtain ⟨boundaries,terminal⟩ := statement_clear_arithmetic a epsChk h pc
  have ent : EntersMaterial44 s' a.store := (entry_public a.s a.store pc).mpr entry
  let later_tc := unpack_public27 (decodeTC40 (guarded33 s' a.store) tc).1
  have hlater_len : later_tc.later.length = 13 := by simp [later_tc, unpack_public27]
  let sq25 : State := publicTCReader t .arithmetic (3*10+1)
  let sq26 : State := publicTCReader t .arithmetic (3*11+1)
  have hdist_sq : circleSample4 false sq25 ≠ circleSample4 true sq26 := by
    unfold decodeReceived40 mkRec40 z0v40 z1v40 at hdist
    exact hdist
  obtain ⟨K,m5,ctx,seed,hm6,hsource,hlam,hchi,hlater,hm5_alpha,hm5_z0,hm5_z1⟩ :=
    selected_opening_material pivot a.g a.base a.words L a.tower s' a.store h.precheck_added h.guard_added
      ent u success masks (Semantic.sample lambda) (Semantic.sample chi) helper boundaries terminal
      (h.c2width pc) later_tc.later hlater_len alpha halpha_len
      (by dsimp only [s']; rw [h.instance_added]; exact early) sq25 sq26 0 hdist_sq
  let a5 := liftArith521 (arithmetic523 pivot a.g a.base L a.words a.tower rep a.ext a.pre a.index a.variant
    a.g.node a.allocateWeights a.allocateEvaluation)
  have ha5 : (backbone21 (withCoins50 a.s pc)).arith5 = a5 := by
    change liftArith521 (withCoins50 a.s pc).arith5 = a5
    rw [h.instance_added]
    rfl
  let c := challengeOf22 a.g rep a.ext a.queryPoint a.foldPoint later_tc
  let T := instanceWitness22 pivot a.g rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint later_tc
  have hT := hW42 pivot a.g a.base rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint s' a.store h.hpre tc
  have hfull := injectU_valueT_eq_fullOf23 a.g a.base a.terminal c T hT masks
  dsimp only at hfull
  unfold issued42 W42 issued40 at hm
  have hfull_late : (fullOf23 pivot a.g a.base a.terminal c T masks).2 = (injectU y.1.val + y.2.2).2 :=
    hfull.symm ▸ hm.2.2
  have hlt_lam : m5.material.semantic.lambda = later_tc.lambda := hlam.trans hl0.symm
  have hlt_chi : m5.material.semantic.chi = later_tc.chi := hchi.trans hc0.symm
  have hlt_alpha : m5.alpha = later_tc.alpha := by
    have ha0 := congrArg ReceivedPublic27.alpha update
    exact hm5_alpha.trans (unpack_alpha_of_eq _ _ ha0).symm
  have hlt_z0 : m5.z0 = later_tc.z0 := by
    have hz0_pub : (decodeReceived40 (publicTCReader t)).z0 = circleSample4 false sq25 := by
      unfold decodeReceived40 mkRec40 z0v40; rfl
    exact hm5_z0.trans (hz0_pub.symm.trans (congrArg ReceivedPublic27.z0 update).symm)
  have hlt_z1 : m5.z1 = later_tc.z1 := by
    have hz1_pub : (decodeReceived40 (publicTCReader t)).z1 = circleSample4 true sq26 := by
      unfold decodeReceived40 mkRec40 z1v40; rfl
    exact hm5_z1.trans (hz1_pub.symm.trans (congrArg ReceivedPublic27.z1 update).symm)
  let C := sourceColumns pivot a.g.inactive (ConcreteSources.aSource a.base 10)
    (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
    T masks.1 masks.2
  have hcol : a5.columns (restrictMaterial5 m5) = C := by
    have hc_att := columns_attachment23 pivot a.g a.base L a.words a.tower rep a.ext a.pre a.index a.variant
      a.queryPoint a.foldPoint (restrictReady21 m5.material.ready) later_tc masks hsource
    change columnsAt23 pivot a.g a.base L a.words a.tower a.pre a.index a.variant
      (restrictReady21 (restrictReady m5.material.ready))
      (rep m5.material.semantic.lambda) (rep m5.material.semantic.chi) = C
    rw [restrictReady21_twice, hlt_lam, hlt_chi]
    exact hc_att
  have hvar : (attemptData7 (backbone21 s').data 0 a.store).variant = 2 := by
    have hv := h.precheck_added
    simp only [publicPrecheck21, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1
  have hlift : ∀ (n : Nat) {q : Bytes}, N4 + n ≤ 28423216 →
      q ∈ ComposeP.addresses n (openingCode a5 m5 a.s.publicInput 2 0
        (nonceId (attemptData7 (backbone21 s').data 0 a.store).coins.1) ctx seed) →
      q ∈ AD57 a.s a.store := by
    intro n q hcap hmem
    apply opening_byte_AD a.s a.store pc K h.precheck_added n hcap
    rw [afterPrefix6, hm6, hvar, ha5]
    apply byte_bind_left
    exact hmem
  let sq27 : State := publicTCReader t .opening 2
  let sq28 : State := publicTCReader t .opening 5
  let sq29 : State := publicTCReader t .opening 8
  let sq30 : State := publicTCReader t .opening (B40+10)
  have hgam : gammaSample5 sq27 = later_tc.gamma := by
    have hp : (decodeReceived40 (publicTCReader t)).gamma = gammaSample5 sq27 := by
      unfold decodeReceived40 mkRec40 gamma40; rfl
    exact hp.symm.trans (congrArg ReceivedPublic27.gamma update).symm
  have hkap : ordinarySample5 sq28 = later_tc.kappa := by
    have hp : (decodeReceived40 (publicTCReader t)).kappa = ordinarySample5 sq28 := by
      unfold decodeReceived40 mkRec40 kappa40; rfl
    exact hp.symm.trans (congrArg ReceivedPublic27.kappa update).symm
  have ha0 : ordinarySample5 sq29 = later_tc.alpha0 := by
    have hp : (decodeReceived40 (publicTCReader t)).alpha0 = ordinarySample5 sq29 := by
      unfold decodeReceived40 mkRec40 alpha0v40; rfl
    exact hp.symm.trans (congrArg ReceivedPublic27.alpha0 update).symm
  have ha1 : ordinarySample5 sq30 = later_tc.alpha1 := by
    have hp : (decodeReceived40 (publicTCReader t)).alpha1 = ordinarySample5 sq30 := by
      unfold decodeReceived40 mkRec40 alpha1v40; rfl
    exact hp.symm.trans (congrArg ReceivedPublic27.alpha1 update).symm
  let q_vec := a5.batch C (gammaSample5 sq27)
  have hq_ext : (fun j => a.ext (q_vec j)) = batchedLift a.g.order a.g.embedding c.gamma C := by
    funext j
    change a.ext (a.ext.symm (batchedLift a.g.order a.g.embedding (a.ext (gammaSample5 sq27)) C j)) = _
    rw [a.ext.apply_symm_apply, hgam]
    rfl
  let w_vec : Vector5 1024 := fun j => a.ext.symm (weights pivot c j)
  have hw_eq : a5.weights (restrictMaterial5 m5) (ordinarySample5 sq28) = some w_vec := by
    change (if a.allocateWeights (restrictOpening21 (restrictMaterial5 m5)) (ordinarySample5 sq28) then
      some (fun j => a.ext.symm (weights pivot (openingPublic23 a.g rep
        (restrictOpening21 (restrictMaterial5 m5)) (a.ext (ordinarySample5 sq28))) j)) else none) = some w_vec
    rw [h.weights_total, if_pos rfl, hkap]
    congr 1
    funext j
    congr 1
    exact congrFun (opening_weights_eq a.g rep a.ext a.queryPoint a.foldPoint
      (restrictOpening21 (restrictMaterial5 m5)) later_tc hlt_alpha hlt_z0 hlt_z1) j
  let q1_vec := a5.fold (n := 256) q_vec (ordinarySample5 sq29) false
  let w1_vec := a5.fold (n := 256) w_vec (ordinarySample5 sq29) true
  have hq1_ext : (fun d => a.ext (q1_vec d)) = ProtocolRecords.fold c.alpha0 (batchedLift a.g.order a.g.embedding c.gamma C) := by
    funext d
    change a.ext (a.ext.symm (ProtocolRecords.fold (a.ext (ordinarySample5 sq29)) (fun i => a.ext (q_vec i)) d)) = _
    rw [a.ext.apply_symm_apply, ha0, hq_ext]
    rfl
  have hw1_ext : (fun d => a.ext (w1_vec d)) = ProtocolRecords.dual c.alpha0 (weights pivot c) := by
    funext d
    change a.ext (a.ext.symm (ProtocolRecords.dual (a.ext (ordinarySample5 sq29)) (fun i => a.ext (w_vec i)) d)) = _
    rw [a.ext.apply_symm_apply, ha0]
    have hwe : (fun i => a.ext (w_vec i)) = weights pivot c := by
      funext i; exact a.ext.apply_symm_apply _
    rw [hwe]
    rfl
  let word_vec : Vector5 (2^18) := fun i => a.ext.symm (lineEval (fun j => a.ext (q1_vec j)) (a.g.node i.val))
  have heval_eq : a5.evaluate q1_vec = some word_vec := by
    change (if a.allocateEvaluation q1_vec then some word_vec else none) = some word_vec
    rw [h.evaluation_total, if_pos rfl]
  have hpays := public_payload_27_31 a.g rep a.ext (injectU y.1.val + y.2.2) qs tree answers
  dsimp only at hpays
  have hp27 : (a5.encode (a5.y1 C (restrictMaterial5 m5).z1)).1 =
      GamePublication.payload10 ⟨pub, answers⟩ 27 := by
    dsimp only [pub]
    rw [hpays.1, ← hfull_late]
    unfold fullOf23 fullRecord lateMap
    dsimp only [c, challengeOf22]
    change (encodeE23 (fun l => a.ext.symm (a.g.embedding (circleL (rep m5.z1.1) (rep m5.z1.2)
      (coefficient a.g.order (C l)))))).val =
      (encodeE23 (fun l => a.ext.symm (a.g.embedding (circleL (if (1 : Fin 2) = 0 then rep later_tc.z0.1 else rep later_tc.z1.1)
        (if (1 : Fin 2) = 0 then rep later_tc.z0.2 else rep later_tc.z1.2)
        (coefficient a.g.order (C l)))))).val
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [hlt_z1]
  have hp28 : (a5.encode (fun _ : Fin 1 => a5.inactive q_vec (restrictMaterial5 m5))).1 =
      GamePublication.payload10 ⟨pub, answers⟩ 28 := by
    dsimp only [pub]
    rw [hpays.2.1, ← hfull_late]
    have hin : a5.inactive q_vec (restrictMaterial5 m5) =
        a.ext.symm (columnDotLift a.g.embedding c.gamma (inactiveLAt pivot a.g.inactive) C) := by
      apply a.ext.injective
      rw [a.ext.apply_symm_apply]
      have h := inactive_value23 pivot a.g a.base L a.words a.tower rep a.ext a.pre a.index a.variant
        a.g.node a.allocateWeights a.allocateEvaluation C (gammaSample5 sq27) (restrictOpening21 (restrictMaterial5 m5))
      dsimp only at h
      exact h.trans (by rw [hgam]; rfl)
    rw [hin]
    unfold fullOf23 fullRecord lateMap
    rfl
  have hp29 : (a5.encode (a5.round q_vec w_vec)).1 =
      GamePublication.payload10 ⟨pub, answers⟩ 29 := by
    dsimp only [pub]
    rw [hpays.2.2.1, ← hfull_late]
    have hr29 : a5.round q_vec w_vec = fun k => a.ext.symm (ProtocolRecords.round (n := 256)
        (weights pivot c) (batchedLift a.g.order a.g.embedding c.gamma C) k) := by
      funext k
      apply a.ext.injective
      rw [a.ext.apply_symm_apply]
      have h := congrFun (round1024_value23 a.ext (batchedLift a.g.order a.g.embedding c.gamma C) (weights pivot c)) k
      have hq' : (fun i => a.ext.symm (batchedLift a.g.order a.g.embedding c.gamma C i)) = q_vec := by
        funext i; apply a.ext.injective; rw [a.ext.apply_symm_apply, ← congrFun hq_ext i]
      rw [hq'] at h
      exact h
    rw [hr29]
    unfold fullOf23 fullRecord lateMap
    rfl
  have hp30 : (a5.encode (a5.round q1_vec w1_vec)).1 =
      (encodeE23 (fun k => a.ext.symm ((injectU y.1.val + y.2.2).2.2.2.2.2.1 k))).val := by
    rw [← hfull_late]
    have hr30 : a5.round q1_vec w1_vec = fun k => a.ext.symm (ProtocolRecords.round (n := 64)
        (ProtocolRecords.dual c.alpha0 (weights pivot c))
        (ProtocolRecords.fold c.alpha0 (batchedLift a.g.order a.g.embedding c.gamma C)) k) := by
      funext k
      apply a.ext.injective
      rw [a.ext.apply_symm_apply]
      have h := congrFun (round256_value23 a.ext
        (ProtocolRecords.fold c.alpha0 (batchedLift a.g.order a.g.embedding c.gamma C))
        (ProtocolRecords.dual c.alpha0 (weights pivot c))) k
      have hq' : (fun i => a.ext.symm (ProtocolRecords.fold c.alpha0 (batchedLift a.g.order a.g.embedding c.gamma C) i)) = q1_vec := by
        funext i; apply a.ext.injective; rw [a.ext.apply_symm_apply, ← congrFun hq1_ext i]
      have hw' : (fun i => a.ext.symm (ProtocolRecords.dual c.alpha0 (weights pivot c) i)) = w1_vec := by
        funext i; apply a.ext.injective; rw [a.ext.apply_symm_apply, ← congrFun hw1_ext i]
      rw [hq', hw'] at h
      exact h
    rw [hr30]
    unfold fullOf23 fullRecord lateMap
    rfl
  have hp31 : (a5.encode (a5.fold (n := 64) q1_vec (ordinarySample5 sq30) false)).1 =
      GamePublication.payload10 ⟨pub, answers⟩ 31 := by
    dsimp only [pub]
    rw [hpays.2.2.2.2, ← hfull_late]
    have hfm : a5.fold (n := 64) q1_vec (ordinarySample5 sq30) false = fun d =>
        a.ext.symm (ProtocolRecords.fold c.alpha1
          (ProtocolRecords.fold c.alpha0 (batchedLift a.g.order a.g.embedding c.gamma C)) d) := by
      funext d
      apply a.ext.injective
      rw [a.ext.apply_symm_apply]
      change a.ext (a.ext.symm (ProtocolRecords.fold (a.ext (ordinarySample5 sq30)) (fun i => a.ext (q1_vec i)) d)) = _
      rw [a.ext.apply_symm_apply, ha1, hq1_ext]
      rfl
    rw [hfm]
    unfold fullOf23 fullRecord lateMap
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro r hr1 hr2 v
    have hcases : r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · apply hlift 2 (by rw [N4_value]; omega)
      unfold openingCode; rw [if_neg (by simp)]
      apply byte_tail_mem 1 _ _ v
      rw [hcol, hp27]
      apply byte_bind_left; unfold blockCode5; exact byte_head_mem 0 _ _
    · apply hlift 5 (by rw [N4_value]; omega)
      unfold openingCode; rw [if_neg (by simp)]
      apply byte_tail_mem 4 _ _ 0
      rw [hcol]
      change _ ∈ ComposeP.addresses (3 + 1) _
      apply byte_bind_cont (blockCode5_path 0 27 _ 0 sq27 v) _ 1
      change _ ∈ ComposeP.addresses 1 (bind (blockCode5 v 28 (a5.encode (fun _ : Fin 1 => a5.inactive q_vec (restrictMaterial5 m5))).1) _)
      rw [hp28]
      apply byte_bind_left; unfold blockCode5; exact byte_head_mem 0 _ _
    · apply hlift 8 (by rw [N4_value]; omega)
      unfold openingCode; rw [if_neg (by simp)]
      apply byte_tail_mem 7 _ _ 0
      rw [hcol]
      change _ ∈ ComposeP.addresses (3 + (3 + 1)) _
      apply byte_bind_cont (blockCode5_path 0 27 _ 0 sq27 0) _ (3 + 1)
      apply byte_bind_cont (blockCode5_path 0 28 _ 0 sq28 v) _ 1
      change _ ∈ ComposeP.addresses 1 (match a5.weights (restrictMaterial5 m5) (ordinarySample5 sq28) with | none => _ | some w => _)
      rw [hw_eq]
      change _ ∈ ComposeP.addresses 1 (bind (blockCode5 v 29 (a5.encode (a5.round q_vec w_vec)).1) _)
      rw [hp29]
      apply byte_bind_left; unfold blockCode5; exact byte_head_mem 0 _ _
    · apply hlift (B40 + 10) (by rw [N4_value, B40_eq]; omega)
      have hcnt : B40 + 10 = (3 + (3 + (3 + (2*2^18 + (PModel.offset 18 19 + 1))))) + 1 := by
        have ht := height18_count36s; have hb := B40_eq; omega
      rw [hcnt]
      unfold openingCode; rw [if_neg (by simp)]
      apply byte_tail_mem _ _ _ 0
      rw [hcol]
      apply byte_bind_cont (blockCode5_path 0 27 _ 0 sq27 0) _ (3 + (3 + (2*2^18 + (PModel.offset 18 19 + 1))))
      apply byte_bind_cont (blockCode5_path 0 28 _ 0 sq28 0) _ (3 + (2*2^18 + (PModel.offset 18 19 + 1)))
      change _ ∈ ComposeP.addresses _ (match a5.weights (restrictMaterial5 m5) (ordinarySample5 sq28) with | none => _ | some w => _)
      rw [hw_eq]
      apply byte_bind_cont (blockCode5_path 0 29 _ 0 sq29 v) _ (2*2^18 + (PModel.offset 18 19 + 1))
      unfold afterAlpha06; dsimp only
      change _ ∈ ComposeP.addresses _ (match a5.evaluate q1_vec with | none => _ | some word => _)
      rw [heval_eq]
      obtain ⟨sv, ps⟩ := salts_record_path ctx seed 0x72 (2^18)
      apply byte_bind_cont ps _ (PModel.offset 18 19 + 1)
      let froot := tree .opening (10 + 2*2^18 + (PModel.offset 18 18 + 0))
      obtain ⟨tv, pt, htv⟩ := folded_tree_root_path a.s.publicInput _ 18 froot
      apply byte_bind_cont pt _ 1
      unfold afterTree6
      rw [htv]
      change _ ∈ ComposeP.addresses 1 (bind (blockCode5 v 30 (bytes froot ++ (a5.encode (a5.round q1_vec w1_vec)).1)) _)
      rw [hp30]
      dsimp only [pub]; rw [hpays.2.2.2.1]
      apply byte_bind_left; unfold blockCode5; exact byte_head_mem 0 _ _
  · intro v
    apply hlift (B40 + 13) (by rw [N4_value, B40_eq]; omega)
    have hcnt : B40 + 13 = (3 + (3 + (3 + (2*2^18 + (PModel.offset 18 19 + (3 + 1)))))) + 1 := by
      have ht := height18_count36s; have hb := B40_eq; omega
    rw [hcnt]
    unfold openingCode; rw [if_neg (by simp)]
    apply byte_tail_mem _ _ _ 0
    rw [hcol]
    apply byte_bind_cont (blockCode5_path 0 27 _ 0 sq27 0) _ (3 + (3 + (2*2^18 + (PModel.offset 18 19 + (3 + 1)))))
    apply byte_bind_cont (blockCode5_path 0 28 _ 0 sq28 0) _ (3 + (2*2^18 + (PModel.offset 18 19 + (3 + 1))))
    change _ ∈ ComposeP.addresses _ (match a5.weights (restrictMaterial5 m5) (ordinarySample5 sq28) with | none => _ | some w => _)
    rw [hw_eq]
    apply byte_bind_cont (blockCode5_path 0 29 _ 0 sq29 0) _ (2*2^18 + (PModel.offset 18 19 + (3 + 1)))
    unfold afterAlpha06; dsimp only
    change _ ∈ ComposeP.addresses _ (match a5.evaluate q1_vec with | none => _ | some word => _)
    rw [heval_eq]
    obtain ⟨sv, ps⟩ := salts_record_path ctx seed 0x72 (2^18)
    apply byte_bind_cont ps _ (PModel.offset 18 19 + (3 + 1))
    obtain ⟨tv, pt⟩ := folded_tree_path a.s.publicInput _ 18
    apply byte_bind_cont pt _ (3 + 1)
    unfold afterTree6
    apply byte_bind_cont (blockCode5_path 0 30 _ 0 sq30 v) _ 1
    change _ ∈ ComposeP.addresses 1 (bind (queryCode5 v (a5.encode (a5.fold (n := 64) q1_vec (ordinarySample5 sq30) false)).1) _)
    rw [hp31]
    apply byte_bind_left; unfold queryCode5; exact byte_head_mem 0 _ _
  · intro i salt
    apply hlift (B40 + 9) (by rw [N4_value, B40_eq]; omega)
    have hcnt : B40 + 9 = (3 + (3 + (3 + (2*2^18 + PModel.offset 18 19)))) + 1 := by
      have ht := height18_count36s; have hb := B40_eq; omega
    rw [hcnt]
    unfold openingCode; rw [if_neg (by simp)]
    apply byte_tail_mem _ _ _ 0
    rw [hcol]
    apply byte_bind_cont (blockCode5_path 0 27 _ 0 sq27 0) _ (3 + (3 + (2*2^18 + PModel.offset 18 19)))
    apply byte_bind_cont (blockCode5_path 0 28 _ 0 sq28 0) _ (3 + (2*2^18 + PModel.offset 18 19))
    change _ ∈ ComposeP.addresses _ (match a5.weights (restrictMaterial5 m5) (ordinarySample5 sq28) with | none => _ | some w => _)
    rw [hw_eq]
    apply byte_bind_cont (blockCode5_path 0 29 _ 0 sq29 0) _ (2*2^18 + PModel.offset 18 19)
    unfold afterAlpha06; dsimp only
    change _ ∈ ComposeP.addresses _ (match a5.evaluate q1_vec with | none => _ | some word => _)
    rw [heval_eq]
    obtain ⟨sv, ps, hsalt⟩ := salts_const_path ctx seed 0x72 (2^18) salt
    apply byte_bind_cont ps _ (PModel.offset 18 19)
    apply byte_bind_left
    let idx := c.queries i / 4
    have hq_lt : c.queries i < 2^18 := by
      change later_tc.queries.getD i.val 0 < 2^18
      unfold later_tc unpack_public27
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
      simp only [List.getElem_ofFn, Option.getD_some]
      exact ((decodeTC40 (guarded33 s' a.store) tc).1.queries i).isLt
    have hidx16 : idx < 2^16 := by dsimp only [idx]; omega
    have hidx18 : idx < 2^18 := by omega
    have hleaf := folded_tree_leaf_mem a.s.publicInput
      ⟨nonceId (attemptData7 (backbone21 s').data 0 a.store).coins.1,
       fun j => (foldedPayload5 a5 word_vec j).1, answerAt sv.2.1⟩ 18 idx hidx18
    dsimp only at hleaf
    rw [hsalt idx hidx18] at hleaf
    have hpay_leaf : (foldedPayload5 a5 word_vec idx).1 =
        (encodeE23 (fun s : Fin 4 => a.ext.symm ((injectU y.1.val + y.2.2).2.2.2.2.2.2.2 i s))).val := by
      rw [← hfull_late]
      unfold foldedPayload5
      rw [dif_pos hidx16]
      change (encodeE23 (fun j : Fin 4 => word_vec ⟨4*idx + j.val, by omega⟩)).val = _
      congr 2
      funext j
      change a.ext.symm (lineEval (fun d => a.ext (q1_vec d)) (a.g.node (4*idx + j.val))) = _
      rw [hq1_ext]
      unfold fullOf23 fullRecord lateMap
      rfl
    rw [hpay_leaf] at hleaf
    exact hleaf

end ManySpend.Cover
end
#print axioms ManySpend.Cover.blockCode5_path
#print axioms ManySpend.Cover.folded_tree_root_path
#print axioms ManySpend.Cover.salts_const_path
#print axioms ManySpend.Cover.folded_tree_leaf_mem
#print axioms ManySpend.Cover.public_payload_27_31
#print axioms ManySpend.Cover.opening_weights_eq
#print axioms ManySpend.Cover.statement_public_opening_replay
