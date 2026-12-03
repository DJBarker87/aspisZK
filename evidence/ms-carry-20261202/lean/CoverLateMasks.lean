import CoverLateSupport
import CoverHelperReader
import CoverStatementOpening
import V1InstalledLate

/-! Realize late public field values at a clear native challenge. The only
payment premises are the original StatementHypotheses; successful public
sampling supplies the rank gate. This does not yet construct byte execution. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.LinkModelPivot
open PTOP.SpecAttempt (Public)
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic27P PTOP.ComposeChallenge40P PTOP.ComposeFactor33P
open PTOP.ComposeInstance42P PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] publicIssued issued42 valueT supportT sE sMT

/-- Native field masks at a replacement challenge preserve the entire late
record and row25 claims. Validity is required only at that replacement. -/
theorem late_masks_changed {F E A B Ch : Type} [Field F] [Field E]
    [Fintype F] [Fintype E] [AddCommGroup A] [AddCommGroup B]
    {n m nq : Nat} (positive : 0 < n)
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (challenge : Ch) (eta : F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (T : Columns F n) (hT : T ∈ typedColumns base)
    (degree : terminalDegree terminal {c with challenge := challenge,eta := eta})
    (valid : boundaryValid pivot aSource bSource terminal {c with challenge := challenge,eta := eta} T)
    (pass : specPassT pivot base aSource bSource c bTyped)
    (y : UT pivot base c × V F E n m nq) (hy : y ∈ supportT pivot base terminal c) :
    ∃ masks : A × B,
      let got := valueT pivot base aSource bSource terminal
        {c with challenge := challenge,eta := eta} bTyped T hT masks
      got.1.val = y.1.val ∧
      (injectU got.1.val+got.2.2).1.2.2 = (injectU y.1.val+y.2.2).1.2.2 ∧
      (injectU got.1.val+got.2.2).2 = (injectU y.1.val+y.2.2).2 := by
  obtain ⟨y',hy',hu,hclaims,hlate⟩ :=
    supportT_change_challenge_late positive pivot base terminal c challenge eta y hy
  obtain ⟨masks,hm⟩ := field_support_realized pivot base aSource bSource terminal
    {c with challenge := challenge,eta := eta} bTyped aTyped degree T hT valid
    ((specPassT_challenge_invariant pivot base aSource bSource c bTyped challenge eta).mpr pass) y' hy'
  exact ⟨masks,by rw [hm]; exact ⟨hu,hclaims,hlate⟩⟩

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- Both helper squeezes are actual public transcript coordinates. -/
theorem replayTC_helper_mem (j : Nat) (hj : j < 15) :
    (.prefixTranscript,sqPrefix40 j) ∈ replayTCPositions := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr ?_),tc_prefix_pos40 j hj⟩
  unfold reads40
  simp only [List.mem_append,List.mem_map,List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨j,hj,rfl⟩))

/-- Original statement facts cover the complete native TC decoder, once one
public early input passes. That input is supplied by published_early_pass. -/
theorem statement_replayTC_coverage (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50)
    (entry : publicEntry (pubView a.s a.store) pc)
    (alpha : List Q4) (length : alpha.length = 10) (pass : a.earlyGuard alpha = true) :
    CoversReplayTC (guarded33 (withCoins50 a.s pc) a.store) := by
  have ent : EntersMaterial44 (withCoins50 a.s pc) a.store := (entry_public a.s a.store pc).mpr entry
  rw [h.instance_added] at ent ⊢
  apply installed_replayTC_coverage pivot a.g a.base _ a.words a.tower a.ext a.pre a.index a.variant
    a.terminal a.data a.publicInput a.history a.domain a.queryPoint a.foldPoint a.earlyGuard
    a.traceGuard a.guard4 a.allocateWeights a.allocateEvaluation pc a.store h.guard ent a.hfacts.pv_notin
    ⟨h.nodes_distinct_added,h.helper_balance_added,h.material_degree_added,
      h.material_cube_clear_added,h.padding_support_added,h.padding_total_added⟩
    h.weights_total h.evaluation_total alpha length pass

/-- The statement has a covered CLEAR native field-mask preimage for every
supported public late record. All non-helper decoder coordinates are retained.
The native joint-sampler preimage is supplied separately by the published tape. -/
theorem statement_native_late_masks (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50)
    (entry : publicEntry (pubView a.s a.store) pc)
    (alpha : List Q4) (length : alpha.length = 10) (early : a.earlyGuard alpha = true)
    (t : ReplayTC → State)
    (y : UT pivot a.base (publicIssued a.g (canonicalRep22 a.base a.words a.tower)
      a.ext a.queryPoint a.foldPoint (publicTCReader t)) × V F E 10 64 22)
    (hy : y ∈ supportT pivot a.base a.terminal (publicIssued a.g
      (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (publicTCReader t)))
    (pass : specPassT pivot a.base (ConcreteSources.aSource a.base 10)
      (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
      (publicIssued a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (publicTCReader t))
      (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))) :
    ∃ (lambda chi : State) (tc : TCs42 (withCoins50 a.s pc) a.store)
        (masks : ConcreteSources.A a.base 10 × BIndependent pivot a.g a.base (TraceModelP.elig pivot a.g)),
      ¬ poleTC45 (withCoins50 a.s pc) a.store (canonicalRep22 a.base a.words a.tower)
        a.pre a.index a.variant tc ∧
      decodeReceived40 (tcReader40 (guarded33 (withCoins50 a.s pc) a.store) tc) =
        {decodeReceived40 (publicTCReader t) with lambda := Semantic.sample lambda,chi := Semantic.sample chi} ∧
      let got := valueT pivot a.base (ConcreteSources.aSource a.base 10)
        (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
        a.terminal (issued42 a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint
          (withCoins50 a.s pc) a.store tc)
        (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
        (W42 pivot a.g (canonicalRep22 a.base a.words a.tower) a.ext a.pre a.index a.variant
          a.queryPoint a.foldPoint (withCoins50 a.s pc) a.store tc)
        (hW42 pivot a.g a.base (canonicalRep22 a.base a.words a.tower) a.ext a.pre a.index a.variant
          a.queryPoint a.foldPoint (withCoins50 a.s pc) a.store h.hpre tc) masks
      got.1.val = y.1.val ∧
      (injectU got.1.val+got.2.2).1.2.2 = (injectU y.1.val+y.2.2).1.2.2 ∧
      (injectU got.1.val+got.2.2).2 = (injectU y.1.val+y.2.2).2 := by
  let s := withCoins50 a.s pc
  let rep := canonicalRep22 a.base a.words a.tower
  let c := publicIssued a.g rep a.ext a.queryPoint a.foldPoint (publicTCReader t)
  let bSource := ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g)
  let bTyped := ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g)
  have coverage := statement_replayTC_coverage a epsChk h pc entry alpha length early
  obtain ⟨tc0,_,hcontrol,_,_⟩ := publicTC_lift (guarded33 s a.store) coverage t
  have cov : CovPrefix37 s a.store :=
    ⟨coverage _ (replayTC_helper_mem 0 (by omega)),coverage _ (replayTC_helper_mem 1 (by omega))⟩
  obtain ⟨lambda,chi,tc,ht,hclear⟩ := native_helper_clear (guarded33 s a.store) cov.1 cov.2
    a.base a.words a.tower a.pre a.index a.variant tc0
  have old : issued42 a.g rep a.ext a.queryPoint a.foldPoint s a.store tc0 = c := by
    unfold issued42
    rw [hcontrol]
    unfold c publicIssued
    rfl
  have update : issued42 a.g rep a.ext a.queryPoint a.foldPoint s a.store tc =
      {c with challenge := {c.challenge with lambda := rep (Semantic.sample lambda),chi := rep (Semantic.sample chi)},eta := c.eta} := by
    have oldPublic : publicIssued a.g rep a.ext a.queryPoint a.foldPoint
        (tcReader40 (guarded33 s a.store) tc0) = c := by
      rw [←issued42_public]
      exact old
    rw [issued42_public,ht,helperReader_issued,oldPublic]
  let challenge := {c.challenge with lambda := rep (Semantic.sample lambda),chi := rep (Semantic.sample chi)}
  have newPass : specPassT pivot a.base (ConcreteSources.aSource a.base 10) bSource
      (issued42 a.g rep a.ext a.queryPoint a.foldPoint s a.store tc) bTyped := by
    rw [update]
    exact (specPassT_challenge_invariant pivot a.base _ bSource c bTyped challenge c.eta).mpr pass
  have clear : ¬poleTC45 s a.store rep a.pre a.index a.variant tc := by
    exact not_not_intro hclear
  let T := W42 pivot a.g rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint s a.store tc
  have hT := hW42 pivot a.g a.base rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint
    s a.store h.hpre tc
  have degree := h.degree ((fun _ => 0),pc) tc newPass
  have valid := h.valid ((fun _ => 0),pc) tc cov clear newPass
  rw [update] at degree valid
  obtain ⟨masks,hm⟩ := late_masks_changed (by omega : 0 < 10) pivot a.base
    (ConcreteSources.aSource a.base 10) bSource a.terminal c challenge c.eta bTyped
    (ConcreteSources.aTyped_concrete a.base 10) T hT degree valid pass y hy
  refine ⟨lambda,chi,tc,masks,clear,?_,?_⟩
  · have e0 := congrArg (fun z : PTOP.ComposeStaged32P.ControlChallenges32 => z.1) hcontrol
    change decodeReceived40 (tcReader40 (guarded33 s a.store) tc0) =
      decodeReceived40 (publicTCReader t) at e0
    rw [ht,helperReader_received,e0]
  · change (let got := valueT pivot a.base (ConcreteSources.aSource a.base 10) bSource a.terminal (issued42 a.g rep a.ext a.queryPoint a.foldPoint s a.store tc) bTyped T hT masks;
      got.1.val = y.1.val ∧ _)
    rw [update]
    exact hm

end ManySpend.Cover
end
#print axioms ManySpend.Cover.late_masks_changed
#print axioms ManySpend.Cover.statement_replayTC_coverage
#print axioms ManySpend.Cover.statement_native_late_masks

#print axioms ManySpend.Cover.replayTC_helper_mem
