import CoverArithPrefix
import CoverSelectedRounds
import CoverPublicMaskReplay
import CoverStatementEarlyMasks

/-! Native byte-address membership for all ten early sumcheck rows (15..24) at
the actual public-publisher encoding, for arbitrary prior states. -/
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
attribute [local irreducible] publicIssued issued42 valueT supportT sE sMT guarded33

theorem find?_ofFn_offset (b : Nat) (pred : PublishedRecord8 → Bool) :
    ∀ {n : Nat} (g : Fin n → Bytes) (k : Nat) (hk : k < n) (tail : List PublishedRecord8),
    (∀ r, pred r = true ↔ r.row = b + k) →
    (List.ofFn (fun j : Fin n => PublishedRecord8.mk (b+j.val) (g j)) ++ tail).find? pred =
      some (PublishedRecord8.mk (b+k) (g ⟨k, hk⟩))
  | 0, _, _, hk, _, _ => by omega
  | n+1, g, 0, _, tail, hpred => by
      rw [List.ofFn_succ, List.cons_append, List.find?_cons]
      simp only [Fin.val_zero]
      have htrue : pred (PublishedRecord8.mk (b + 0) (g 0)) = true := (hpred _).mpr rfl
      rw [htrue]
      rfl
  | n+1, g, k+1, hk, tail, hpred => by
      rw [List.ofFn_succ, List.cons_append, List.find?_cons]
      simp only [Fin.val_zero]
      have hfalse : pred (PublishedRecord8.mk (b + 0) (g 0)) = false := by
        cases hc : pred (PublishedRecord8.mk (b + 0) (g 0)) with
        | false => rfl
        | true => exfalso; have := (hpred _).mp hc; dsimp only at this; omega
      rw [hfalse]
      have heq : (fun j : Fin n => PublishedRecord8.mk (b + (j.succ).val) (g j.succ)) =
          (fun j : Fin n => PublishedRecord8.mk ((b+1) + j.val) (g j.succ)) := by
        funext j; congr 1; simp only [Fin.val_succ]; omega
      rw [heq]
      have hbk : b + (k + 1) = (b + 1) + k := by omega
      rw [hbk]
      exact find?_ofFn_offset (b + 1) pred (fun j => g j.succ) k (by omega) tail
        (fun r => (hpred r).trans (by rw [hbk]))

theorem find?_ofFn_skip (b : Nat) (pred : PublishedRecord8 → Bool) :
    ∀ {n : Nat} (g : Fin n → Bytes) (r : Nat) (hr : b + n ≤ r) (tail : List PublishedRecord8),
    (∀ q, pred q = true ↔ q.row = r) →
    (List.ofFn (fun j : Fin n => PublishedRecord8.mk (b+j.val) (g j)) ++ tail).find? pred =
      tail.find? pred
  | 0, _, _, _, tail, _ => by simp
  | n+1, g, r, hr, tail, hpred => by
      rw [List.ofFn_succ, List.cons_append, List.find?_cons]
      simp only [Fin.val_zero]
      have hfalse : pred (PublishedRecord8.mk (b + 0) (g 0)) = false := by
        cases hc : pred (PublishedRecord8.mk (b + 0) (g 0)) with
        | false => rfl
        | true => exfalso; have := (hpred _).mp hc; dsimp only at this; omega
      rw [hfalse]
      have heq : (fun j : Fin n => PublishedRecord8.mk (b + (j.succ).val) (g j.succ)) =
          (fun j : Fin n => PublishedRecord8.mk ((b+1) + j.val) (g j.succ)) := by
        funext j; congr 1; simp only [Fin.val_succ]; omega
      rw [heq]
      exact find?_ofFn_skip (b + 1) pred (fun j => g j.succ) r (by omega) tail hpred

theorem restrictMaterial21_twice (m : Material4) :
    restrictMaterial21 (restrictMaterial4 m) = restrictMaterial21 m := by
  cases m with
  | mk pub var wit rdy sem =>
    unfold restrictMaterial21 restrictMaterial4
    dsimp only
    rw [restrictReady21_twice]

theorem receivedPublic23_eq (s : Semantic21) (sc : SumResult4) (c : PublicChallenges7)
    (hl : s.lambda = c.lambda) (hc : s.chi = c.chi)
    (hlat : s.later = c.later) (ha : sc.cursor.alpha = c.alpha) :
    receivedPublic23 s sc c = c := by
  cases c
  simp only [receivedPublic23, hl, hc, hlat, ha]

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

theorem public_early_payload
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (fields : URecord F 22 × V F E 10 64 22) (qs : List Nat)
    (tree : Block33 → Nat → State) (answers : List State) (i : Fin 10) :
    semanticPayload10 ⟨pubOf50 g rep ext qs tree (injectU fields.1+fields.2.2),answers⟩ (15+i.val) =
      (2,(encodeQ23 (fun k => rep.symm (wireValues23 (fields.2.2.1.2.1 i) k))).val) := by
  simp only [semanticPayload10, show (15+i.val : Nat) ≠ 2 by omega,
    show (15+i.val : Nat) ≠ 14 by omega, show (15 : Nat) ≤ 15+i.val ∧ 15+i.val ≤ 24 by omega,
    and_self, ite_false, ite_true]
  unfold GamePublication.payload10 pubOf50 recordsOf50
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show (14 : Nat) ≠ 15 + i.val by omega, decide_false]
  rw [find?_ofFn_offset 15 _ _ i.val i.isLt _ (fun q => by simp only [decide_eq_true_eq])]
  simp only [Option.map_some, Option.getD_some]
  have hr : (injectU fields.1 + fields.2.2).1.2.1 = fields.2.2.1.2.1 := by
    change (0 : Rounds F 10) + fields.2.2.1.2.1 = _
    exact zero_add _
  rw [hr]

theorem sumcheck_rows_value
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (m : Material21) (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash)
    (later : PublicChallenges7)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower m.ready = some p)
    (w26 : ∀ x, g.w 26 x = 0)
    (o : SumResult4)
    (heval : (eval H (sumcheckCode
      (liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard))
      (arithmeticColumns23 pivot g base layout words tower rep pre index variant m)
      sem x 10 0 (initialCursor4
        (liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard))
        (arithmeticColumns23 pivot g base layout words tower rep pre index variant m) sem))).2 = o)
    (hrec : receivedPublic23 m.semantic o later = later)
    (hT : instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint later ∈ typedColumns base)
    (hcut : o.cut = none) :
    o.rows.map Row4.payload =
      List.ofFn (fun i : Fin 10 =>
        (encodeQ23 (fun k => rep.symm (wireValues23
          ((valueT pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            terminal (challengeOf22 g rep ext queryPoint foldPoint later)
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint later) hT p).2.2.1.2.1 i) k))).1) := by
  have hraw := records_value_a_typed23 pivot g base layout words tower rep ext pre index variant terminal
    queryPoint foldPoint earlyGuard m sem x H later p sampled w26
  dsimp only at hraw
  rw [heval, hrec] at hraw
  exact congrArg Prod.snd (hraw hT hcut)

theorem statement_public_early_rows_replay (a : AspisData pivot F E) (epsChk : ℚ)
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
    ∀ (answers : List State) (r : Nat), 15 ≤ r → r ≤ 24 → ∀ v,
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
    statement_native_early_masks a epsChk h pc entry alpha halpha_len early t y hy pass
  have hl0 := congrArg ReceivedPublic27.lambda update
  have hc0 := congrArg ReceivedPublic27.chi update
  have hl : lambda40 (tcReader40 (guarded33 s' a.store) tc) = Semantic.sample lambda := hl0
  have hc : chi40 (tcReader40 (guarded33 s' a.store) tc) = Semantic.sample chi := hc0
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
  obtain ⟨H,m,o,hm4,hpath,hcut,ho_alpha,hsource,hlam,hchi,hlater,hstate⟩ :=
    selected_rounds pivot a.g a.base a.words L a.tower s' a.store h.precheck_added h.guard_added
      ent u success masks (Semantic.sample lambda) (Semantic.sample chi) helper boundaries terminal
      (h.c2width pc) later_tc.later hlater_len v alpha halpha_len (by dsimp only [s']; rw [h.instance_added]; exact early)
  let a4 := liftArith421 (arithmetic423 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant a.terminal a.earlyGuard)
  let m21 := restrictMaterial21 m
  let z := arithmeticColumns23 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant m21
  have ha4 : (backbone21 s').arith4 = a4 := by
    change liftArith421 (withCoins50 a.s pc).arith4 = a4
    rw [h.instance_added]
    rfl
  have hz' : a4.columns (restrictMaterial4 m) = z := by
    change arithmeticColumns23 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant
      (restrictMaterial21 (restrictMaterial4 m)) = z
    rw [restrictMaterial21_twice]
  have hpath' : SumPath4 a4 z m.semantic a.s.publicInput H 10 0 (initialCursor4 a4 z m.semantic) o := by
    have hp1 : SumPath4 (backbone21 s').arith4 ((backbone21 s').arith4.columns (restrictMaterial4 m))
        m.semantic a.s.publicInput H 10 0
        (initialCursor4 (backbone21 s').arith4 ((backbone21 s').arith4.columns (restrictMaterial4 m)) m.semantic) o := hpath
    rw [ha4, hz'] at hp1
    exact hp1
  have heval : (eval H (sumcheckCode a4 z m.semantic a.s.publicInput 10 0 (initialCursor4 a4 z m.semantic))).2 = o := by
    rw [sumcheckCode_path a4 z m.semantic a.s.publicInput H 10 0 _ o hpath']
  have hrec : receivedPublic23 m21.semantic o later_tc = later_tc := by
    apply receivedPublic23_eq
    · exact hlam.trans hl0.symm
    · exact hchi.trans hc0.symm
    · exact hlater
    · exact ho_alpha.trans (congrArg (fun r : ReceivedPublic27 => List.ofFn r.alpha) update).symm
  have hrows := sumcheck_rows_value a.g a.base L a.words a.tower rep a.ext a.pre a.index a.variant
    a.terminal a.queryPoint a.foldPoint a.earlyGuard m21 m.semantic a.s.publicInput H later_tc masks
    hsource h.w26 o heval hrec
    (hW42 pivot a.g a.base rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint s' a.store h.hpre tc) hcut
  have hrows' : o.rows.map Row4.payload =
      List.ofFn (fun i : Fin 10 => (encodeQ23 (fun k => rep.symm (wireValues23 (y.2.2.1.2.1 i) k))).1) := by
    unfold issued42 W42 issued40 at hm
    rw [hm.2.2] at hrows
    exact hrows
  have hlen : o.rows.length = 10 := by
    have h := congrArg List.length hrows'
    simpa only [List.length_map, List.length_ofFn] using h
  let i : Fin 10 := ⟨r - 15, by omega⟩
  have hr_eq : 15 + i.val = r := by dsimp only [i]; omega
  rw [← hr_eq]
  dsimp only [pub]
  rw [public_early_payload a.g rep a.ext (y.1.val, y.2) qs tree answers i]
  have hi : i.val < o.rows.length := by omega
  have hpay : (o.rows[i.val]'hi).payload = (encodeQ23 (fun k => rep.symm (wireValues23 (y.2.2.1.2.1 i) k))).val := by
    have hg : (o.rows.map Row4.payload)[i.val]'(by rw [List.length_map]; exact hi) =
        (List.ofFn (fun i : Fin 10 => (encodeQ23 (fun k => rep.symm (wireValues23 (y.2.2.1.2.1 i) k))).1))[i.val]'(by simp) := by
      simp only [hrows']
    simpa only [List.getElem_map, List.getElem_ofFn] using hg
  rw [← hpay]
  apply arith_byte_AD a.s a.store pc H h.precheck_added 30 (by rw [N3_value]; omega)
  dsimp only
  rw [afterPrefix4, hm4]
  unfold suffixCode4
  apply byte_bind_left
  have hmem := sumcheck_row_mem (backbone21 s').arith4 ((backbone21 s').arith4.columns (restrictMaterial4 m))
    m.semantic a.s.publicInput H 10 0 (initialCursor4 (backbone21 s').arith4 ((backbone21 s').arith4.columns (restrictMaterial4 m)) m.semantic)
    o hpath hcut m.semantic.state i.val hi v (fun _ => hstate)
  rw [Nat.add_zero] at hmem
  exact hmem

end ManySpend.Cover
end
#print axioms ManySpend.Cover.find?_ofFn_offset
#print axioms ManySpend.Cover.find?_ofFn_skip
#print axioms ManySpend.Cover.restrictMaterial21_twice
#print axioms ManySpend.Cover.receivedPublic23_eq
#print axioms ManySpend.Cover.public_early_payload
#print axioms ManySpend.Cover.sumcheck_rows_value
#print axioms ManySpend.Cover.statement_public_early_rows_replay
