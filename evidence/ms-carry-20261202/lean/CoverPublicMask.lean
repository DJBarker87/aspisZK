import CoverMaskPayload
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
open PTOP.ComposeArithmetic25P PTOP.ComposeFinal53 AspisRR.Repaired
open PTOP.ComposeArithmetic27P PTOP.ComposeChallenge40P PTOP.ComposeFactor33P
open PTOP.ComposeInstance42P PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] publicIssued issued42 valueT supportT sE sMT guarded33

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

theorem statement_public_mask_address (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50)
    (entry : publicEntry (pubView a.s a.store) pc)
    (alpha : List Q4) (length : alpha.length = 10) (early : a.earlyGuard alpha = true)
    (t : ReplayTC → State)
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

    ∀ v, frameAddress a.s.publicInput (.semantic v 14 3
      (Semantic.wide ((canonicalRep22 a.base a.words a.tower).symm y.2.2.1.1))) ∈ AD57 a.s a.store := by
  let rep := canonicalRep22 a.base a.words a.tower
  let L := layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin
    (countShape_of_family pivot a.g a.hfacts a.hcode)
  obtain ⟨lambda,chi,tc,masks,clear,update,hm⟩ :=
    statement_native_early_masks a epsChk h pc entry alpha length early t y hy pass
  have hl := congrArg ReceivedPublic27.lambda update
  have hc := congrArg ReceivedPublic27.chi update
  change lambda40 (tcReader40 (guarded33 (withCoins50 a.s pc) a.store) tc) = Semantic.sample lambda at hl
  change chi40 (tcReader40 (guarded33 (withCoins50 a.s pc) a.store) tc) = Semantic.sample chi at hc
  have helpers : helperClear23 a.pre a.index a.variant (rep (Semantic.sample lambda))
      (rep (Semantic.sample chi)) := by
    unfold poleTC45 at clear
    rw [hl,hc] at clear
    exact not_not.mp clear
  have helper := statement_fixed_helper a epsChk h pc (Semantic.sample lambda) (Semantic.sample chi) helpers
  obtain ⟨ready,hs,hr,haddr⟩ := selected_mask_row14_native pivot a.g a.base a.words L a.tower
    a.s a.store h.precheck_added pc entry u success masks lambda chi helper
  have callback : (backbone21 (withCoins50 a.s pc)).maskSum (restrictReady ready) hs =
      maskSum23 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant (restrictReady21 ready) hs := by
    rw [h.instance_added]
    change maskSum23 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant
      (restrictReady21 (restrictReady ready)) hs = _
    rw [restrictReady21_twice]
  have value := maskSum_value pivot a.g a.base L a.words a.tower rep a.ext a.pre a.index a.variant
    a.terminal a.queryPoint a.foldPoint
    (unpack_public27 (decodeTC40 (guarded33 (withCoins50 a.s pc) a.store) tc).1)
    h.w26 (restrictReady21 ready) hs masks hr
    (hW42 pivot a.g a.base rep a.ext a.pre a.index a.variant a.queryPoint a.foldPoint
      (withCoins50 a.s pc) a.store h.hpre tc)
  have value' : maskSum23 pivot a.g a.base L a.words a.tower rep a.pre a.index a.variant
      (restrictReady21 ready) hs = rep.symm y.2.2.1.1 := by
    unfold issued42 W42 issued40 at hm
    rw [hm.2.1] at value
    exact value
  intro v
  rw [callback,value'] at haddr
  exact haddr v

end ManySpend.Cover
end
#print axioms ManySpend.Cover.statement_public_mask_address
