import CoverEarlyMasks
import CoverLateMasks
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

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- The statement has a covered CLEAR native field-mask preimage for every
supported public early record. All non-helper decoder coordinates are retained.
The native joint-sampler preimage is supplied separately by the published tape. -/
theorem statement_native_early_masks (a : AspisData pivot F E) (epsChk : ℚ)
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
      got.2.2.1.1 = y.2.2.1.1 ∧ got.2.2.1.2.1 = y.2.2.1.2.1 := by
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
  obtain ⟨masks,hm⟩ := early_masks_changed pivot a.base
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
#print axioms ManySpend.Cover.statement_native_early_masks
