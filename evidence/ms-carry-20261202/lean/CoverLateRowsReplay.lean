import CoverEarlyRowsReplay

/-! Native byte-address membership for late semantic rows 25 and 26 at the
actual public-publisher encoding, for arbitrary prior states. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.LinkModelPivot
open PTOP.SpecAttempt (Public)
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeReadback50P PTOP.ComposeReplayX
open PTOP.ComposeArithmetic25P PTOP.ComposeFinal53 AspisRR.Repaired
open PTOP.ComposeArithmetic27P PTOP.ComposeChallenge40P PTOP.ComposeFactor33P
open PTOP.ComposeInstance42P PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] publicIssued issued42 valueT supportT sE sMT guarded33 List.ofFn publicTCReader decodeReceived40

theorem unpack_alpha_of_eq (r1 r2 : ReceivedPublic27) (h : r1.alpha = r2.alpha) :
    (unpack_public27 r1).alpha = List.ofFn r2.alpha :=
  congrArg List.ofFn h

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

theorem challengeOf22_alpha_list
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (c : PublicChallenges7) (f : Fin 10 → Q4) (halpha : c.alpha = List.ofFn f) :
    List.ofFn (challengeOf22 g rep ext queryPoint foldPoint c).alpha = (List.ofFn f).map rep := by
  change List.ofFn (fun i : Fin 10 => rep (c.alpha.getD i.val Semantic.zero)) = _
  rw [halpha, List.map_ofFn]
  congr 1
  funext j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  simp only [List.getElem_ofFn, Option.getD_some]
  rfl

theorem injectU_valueT_eq_fullOf23
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (c : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (T : Columns F 10) (hT : T ∈ typedColumns base)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :
    let got := valueT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      terminal c
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T hT p
    injectU got.1.val + got.2.2 = fullOf23 pivot g base terminal c T p := by
  dsimp only
  have hc := value_coordinates23 pivot g base terminal c T hT p
  dsimp only at hc
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg (fun v => v.2.2) hc
  dsimp only [recordCoordinates23] at h1 h2
  rw [← h1, ← h2]
  exact add_sub_cancel _ _

theorem public_row25_payload
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (D : Full F E 10 64 22) (qs : List Nat)
    (tree : Block33 → Nat → State) (answers : List State) :
    semanticPayload10 ⟨pubOf50 g rep ext qs tree D, answers⟩ 25 =
      (4, (encodeQ23 (fun k => rep.symm (flattenClaims23 D.1.2.2 k))).val) := by
  simp only [semanticPayload10, show (25 : Nat) ≠ 2 by omega, show (25 : Nat) ≠ 14 by omega,
    show ¬ ((15 : Nat) ≤ 25 ∧ 25 ≤ 24) by omega, ite_false, ite_true]
  unfold GamePublication.payload10 pubOf50 recordsOf50
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show (14 : Nat) ≠ 25 by omega, decide_false]
  rw [find?_ofFn_skip 15 _ _ 25 (by omega) _ (fun q => by simp only [decide_eq_true_eq])]
  simp only [List.find?_cons, decide_true, Option.map_some, Option.getD_some]

theorem public_row26_payload
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (D : Full F E 10 64 22) (qs : List Nat)
    (tree : Block33 → Nat → State) (answers : List State) :
    semanticPayload10 ⟨pubOf50 g rep ext qs tree D, answers⟩ 26 =
      (5, (encodeQ23 (fun l => rep.symm (D.2.1 0 l))).val) := by
  simp only [semanticPayload10, show (26 : Nat) ≠ 2 by omega, show (26 : Nat) ≠ 14 by omega,
    show ¬ ((15 : Nat) ≤ 26 ∧ 26 ≤ 24) by omega, show (26 : Nat) ≠ 25 by omega, ite_false, ite_true]
  unfold GamePublication.payload10 pubOf50 recordsOf50
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show (14 : Nat) ≠ 26 by omega, decide_false]
  rw [find?_ofFn_skip 15 _ _ 26 (by omega) _ (fun q => by simp only [decide_eq_true_eq])]
  simp only [List.find?_cons, show (25 : Nat) ≠ 26 by omega, decide_false,
    decide_true, Option.map_some, Option.getD_some]

theorem statement_public_late_rows_replay (a : AspisData pivot F E) (epsChk : ℚ)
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
    (qs : List Nat) (tree : Block33 → Nat → State)
    (pass : specPassT pivot a.base (ConcreteSources.aSource a.base 10)
      (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
      (publicIssued a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (publicTCReader t))
      (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))) :
    let pub := pubOf50 a.g (canonicalRep22 a.base a.words a.tower) a.ext qs tree (injectU y.1.val+y.2.2)
    ∀ (answers : List State) (r : Nat), 25 ≤ r → r ≤ 26 → ∀ v,
      frameAddress a.s.publicInput (.semantic v r
        (semanticPayload10 ⟨pub,answers⟩ r).1 (semanticPayload10 ⟨pub,answers⟩ r).2) ∈ AD57 a.s a.store := by
  intro pub answers r hr1 hr2 v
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
  obtain ⟨H,m,o,hm4,hpath,hcut,ho_alpha,hsource,hlam,hchi,_,_⟩ :=
    selected_rounds pivot a.g a.base a.words L a.tower s' a.store h.precheck_added h.guard_added
      ent u success masks (Semantic.sample lambda) (Semantic.sample chi) helper boundaries terminal
      (h.c2width pc) later_tc.later hlater_len 0 alpha halpha_len (by dsimp only [s']; rw [h.instance_added]; exact early)
  let a4 := liftArith421 (arithmetic423 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant a.terminal a.earlyGuard)
  let m21 := restrictMaterial21 m
  let z := arithmeticColumns23 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant m21
  have ha4 : (backbone21 (withCoins50 a.s pc)).arith4 = a4 := by
    change liftArith421 (withCoins50 a.s pc).arith4 = a4
    rw [h.instance_added]
    rfl
  have hz' : a4.columns (restrictMaterial4 m) = z := by
    change arithmeticColumns23 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant
      (restrictMaterial21 (restrictMaterial4 m)) = z
    rw [restrictMaterial21_twice]
  have hcol : z.1 = sourceColumns pivot a.g.inactive (ConcreteSources.aSource a.base 10)
      (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
      (instanceWitness22 pivot a.g rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint later_tc)
      masks.1 masks.2 := by
    have hc_att := columns_attachment23 pivot a.g a.base L a.words a.tower rep a.ext a.pre a.index a.variant
      a.queryPoint a.foldPoint m21.ready later_tc masks hsource
    change columnsAt23 pivot a.g a.base L a.words a.tower a.pre a.index a.variant m21.ready
      (rep m.semantic.lambda) (rep m.semantic.chi) = _
    have hlam' : m.semantic.lambda = later_tc.lambda := by
      unfold later_tc unpack_public27 decodeTC40 decodeControl40
      exact hlam.trans hl0.symm
    have hchi' : m.semantic.chi = later_tc.chi := by
      unfold later_tc unpack_public27 decodeTC40 decodeControl40
      exact hchi.trans hc0.symm
    rw [hlam', hchi']
    exact hc_att
  let c := challengeOf22 a.g rep a.ext a.queryPoint a.foldPoint later_tc
  let T := instanceWitness22 pivot a.g rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint later_tc
  have hT := hW42 pivot a.g a.base rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint s' a.store h.hpre tc
  have hfull := injectU_valueT_eq_fullOf23 a.g a.base a.terminal c T hT masks
  dsimp only at hfull
  unfold issued42 W42 issued40 at hm
  have hfull_claims : (fullOf23 pivot a.g a.base a.terminal c T masks).1.2.2 = (injectU y.1.val + y.2.2).1.2.2 :=
    hfull.symm ▸ hm.2.1
  have hfull_late : (fullOf23 pivot a.g a.base a.terminal c T masks).2 = (injectU y.1.val + y.2.2).2 :=
    hfull.symm ▸ hm.2.2
  obtain ⟨o',hp',hcut',ho'_alpha,ho'_state⟩ := sumcheck_ppath_state (backbone21 s').arith4
    ((backbone21 s').arith4.columns (restrictMaterial4 m)) m.semantic a.s.publicInput H 10 0
    (initialCursor4 (backbone21 s').arith4 ((backbone21 s').arith4.columns (restrictMaterial4 m)) m.semantic)
    o hpath hcut m.semantic.state v (by omega)
  have halpha_map : List.ofFn c.alpha = alpha.map rep := by
    dsimp only [c, alpha]
    have ha0 := congrArg ReceivedPublic27.alpha update
    have hlt_alpha : later_tc.alpha = List.ofFn (decodeReceived40 (publicTCReader t)).alpha :=
      unpack_alpha_of_eq _ _ ha0
    exact challengeOf22_alpha_list a.g rep a.ext a.queryPoint a.foldPoint later_tc
      (decodeReceived40 (publicTCReader t)).alpha hlt_alpha
  have hr_cases : r = 25 ∨ r = 26 := by omega
  rcases hr_cases with rfl | rfl
  · dsimp only [pub]
    rw [public_row25_payload a.g rep a.ext (injectU y.1.val + y.2.2) qs tree answers, ← hfull_claims]
    apply arith_byte_AD a.s a.store pc H h.precheck_added 34 (by rw [N3_value]; omega)
    dsimp only
    rw [afterPrefix4, hm4]
    unfold suffixCode4
    rw [show (34 : Nat) = 30 + 4 by omega]
    apply byte_bind_cont hp' _ 4
    rw [hcut']
    apply byte_bind_left
    unfold circleCode
    rw [ho'_state, ho'_alpha, ho_alpha, ha4, hz']
    have hpay25 : (a4.encodeClaims (a4.claimsRecord z alpha)).1 =
        (encodeQ23 (fun k => rep.symm (flattenClaims23 (fullOf23 pivot a.g a.base a.terminal c T masks).1.2.2 k))).val := by
      unfold fullOf23 fullRecord EarlyRows.honest
      rw [halpha_map]
      dsimp only [c, challengeOf22]
      rw [← hcol]
      rfl
    rw [hpay25]
    apply byte_mono _ (show 1 ≤ 4 by omega)
    apply byte_bind_left
    unfold rowCode4
    exact byte_head_mem 0 _ _
  · dsimp only [pub]
    rw [public_row26_payload a.g rep a.ext (injectU y.1.val + y.2.2) qs tree answers, ← hfull_late]
    apply arith_byte_AD a.s a.store pc H h.precheck_added 34 (by rw [N3_value]; omega)
    dsimp only
    rw [afterPrefix4, hm4]
    unfold suffixCode4
    rw [show (34 : Nat) = 30 + 4 by omega]
    apply byte_bind_cont hp' _ 4
    rw [hcut']
    apply byte_bind_left
    unfold circleCode
    rw [ha4, hz']
    change _ ∈ ComposeP.addresses (3 + 1) _
    let sq25 : State := publicTCReader t .arithmetic (3*10+1)
    apply byte_bind_cont (rowCode4_path a.s.publicInput o'.cursor.state 25 4
      (a4.encodeClaims (a4.claimsRecord z o'.cursor.alpha)).1 0 sq25 v) _ 1
    have hz0 : circleSample4 false sq25 = later_tc.z0 := by
      have hz0_eq := congrArg ReceivedPublic27.z0 update
      have hz0_pub : (decodeReceived40 (publicTCReader t)).z0 = circleSample4 false sq25 := by
        unfold decodeReceived40 mkRec40 z0v40; rfl
      exact hz0_pub.symm.trans hz0_eq.symm
    have hpay26 : (a4.encodeEndpoint (a4.endpointRecord z (circleSample4 false sq25))).1 =
        (encodeQ23 (fun l => rep.symm ((fullOf23 pivot a.g a.base a.terminal c T masks).2.1 0 l))).val := by
      rw [hz0]
      unfold fullOf23 fullRecord lateMap
      dsimp only [c, challengeOf22]
      change (encodeQ23 (fun l => rep.symm (circleL (rep later_tc.z0.1) (rep later_tc.z0.2)
        (coefficient a.g.order (z.1 l))))).val =
        (encodeQ23 (fun l => rep.symm (circleL (if (0 : Fin 2) = 0 then rep later_tc.z0.1 else rep later_tc.z1.1)
          (if (0 : Fin 2) = 0 then rep later_tc.z0.2 else rep later_tc.z1.2)
          (coefficient a.g.order (sourceColumns pivot a.g.inactive (ConcreteSources.aSource a.base 10)
            (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
            T masks.1 masks.2 l))))).val
      simp only [ite_true]
      rw [← hcol]
    dsimp only
    rw [hpay26]
    apply byte_bind_left
    unfold rowCode4
    exact byte_head_mem 0 _ _

end ManySpend.Cover
end
#print axioms ManySpend.Cover.injectU_valueT_eq_fullOf23
#print axioms ManySpend.Cover.public_row25_payload
#print axioms ManySpend.Cover.public_row26_payload
#print axioms ManySpend.Cover.statement_public_late_rows_replay
