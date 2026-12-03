import CoverPublicMask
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
open PTOP.ComposeReadback50P PTOP.ComposeReplayX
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

/-- The actual public publisher's row14 has the supported residual mask
claim, since U contributes zero to this coordinate. -/
theorem public_mask_payload
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (fields : URecord F 22 × V F E 10 64 22) (qs : List Nat)
    (tree : Block33 → Nat → State) (answers : List State) :
    semanticPayload10 ⟨pubOf50 g rep ext qs tree (injectU fields.1+fields.2.2),answers⟩ 14 =
      (3,Semantic.wide (rep.symm fields.2.2.1.1)) := by
  simp only [semanticPayload10,show (14:Nat) ≠ 2 by omega,ite_false,ite_true]
  unfold GamePublication.payload10 pubOf50 recordsOf50
  simp only [List.singleton_append,List.cons_append,List.find?_cons,decide_true,Option.map_some,Option.getD_some]
  change ((3 : Fin 256),(encodeQ23 (fun _ : Fin 1 => rep.symm (injectU fields.1+fields.2.2).1.1)).val) = _
  have mask : (injectU fields.1+fields.2.2).1.1 = fields.2.2.1.1 := by
    change (0 : F)+fields.2.2.1.1 = _
    exact zero_add _
  rw [mask]
  simp only [encodeQ23,List.finRange_succ,List.finRange_zero,List.map_nil,
    List.cons_append,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem statement_public_mask_replay (a : AspisData pivot F E) (epsChk : ℚ)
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
    (qs : List Nat) (tree : Block33 → Nat → State)
    (pass : specPassT pivot a.base (ConcreteSources.aSource a.base 10)
      (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
      (publicIssued a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (publicTCReader t))
      (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))) :

    let pub := pubOf50 a.g (canonicalRep22 a.base a.words a.tower) a.ext qs tree (injectU y.1.val+y.2.2)
    ∀ (answers : List State) v, frameAddress a.s.publicInput (.semantic v 14
      (semanticPayload10 ⟨pub,answers⟩ 14).1 (semanticPayload10 ⟨pub,answers⟩ 14).2) ∈ AD57 a.s a.store := by
  intro pub answers v
  dsimp only [pub]
  rw [public_mask_payload a.g (canonicalRep22 a.base a.words a.tower) a.ext (y.1.val,y.2) qs tree answers]
  exact statement_public_mask_address a epsChk h pc entry alpha length early t y hy u success pass v

end ManySpend.Cover
end
#print axioms ManySpend.Cover.public_mask_payload
#print axioms ManySpend.Cover.statement_public_mask_replay
