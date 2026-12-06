import QuickObligations
import QuickProvider

/-! Bridges `PTOP.QuickObligations.real_layout_guards_NonDegenerate_imply_specPassT`
(all 6 guard obligations discharged on the real compiled layout) directly to
`ManySpend.Quick.QuickSufficient` for any compiled payment universe `U`, reducing
the remaining real-payment gap for the quick model prover to the single A-lane
weight equality `hAWeights : ∀ lane, GuardModel.aLane lane → Native.weights lane =
GuardModel.sourceAWeights lane`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Quick

open PTOP.GuardModel PTOP.QuickObligations PTOP.R2L PTOP.R2L.Compile PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi
open PVSim.Causal FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- Canonical `Q4 ≃ QM31` equivalence used by `CompiledPayment` rows. -/
abbrev realRep : _root_.Equiv Q4 QM31 :=
  PTOP.ComposeArithmetic22P.canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower

/-- Issued guard record for a challenge `ch` on the real compiled-payment template. -/
abbrev realIssued (ch : PublicChallenges7) : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges :=
  sourceIssued (realTemplate Compile.unissuedPublic) realRep PTOP.Satisfier.ext
    Native.queryPoint nativeFoldPoint ch

/-- Model `traceGuard` callback matching `GuardModel.traceGuard` (and emitted Rust
`prover.trace_guard` via `all_five_guards_decision2`). -/
def realModelTraceGuard (ch : PublicChallenges7) : Bool :=
  decide (PTOP.GuardModel.traceGuard (realIssued ch))

/-- Model `guard4` callback matching `GuardModel.guard4Fixed` (and emitted Rust
`prover.guard4.check` via `all_five_guards_decision2`). -/
def realModelGuard4 (ch : PublicChallenges7) : Bool :=
  decide (PTOP.GuardModel.guard4Fixed (realIssued ch))

/-- Model `NonDegenerateCheck` callback matching emitted `client-quick`
`prover.NonDegenerateCheck.accepted` (`kappa.im ≠ 0 ∧ alpha0.im ≠ 0`). -/
def realModelNonDegenerateCheck (ch : PublicChallenges7) : Bool :=
  decide (PTOP.GuardModel.NonDegenerate (realIssued ch))

/-- On `realTemplate Compile.unissuedPublic`, `installSourceLayout` is the identity
provided the 12 A-lane weights `Native.weights` (`I3.publicWeight42`) agree with
`GuardModel.sourceAWeights`. -/
theorem installSourceLayout_realTemplate_eq
    (hAWeights : ∀ lane, PTOP.EarlyRows.aLane lane → Native.weights lane = PTOP.GuardModel.sourceAWeights lane) :
    installSourceLayout (realTemplate Compile.unissuedPublic) = realTemplate Compile.unissuedPublic := by
  have hnodes : PTOP.GuardModel.sourceNodes = PTOP.Satisfier.nodes := by
    funext i
    change algebraMap M31 QM31 (i.val : M31) = (i.val : QM31)
    exact map_natCast (algebraMap M31 QM31) i.val
  have hw : (fun lane => if PTOP.EarlyRows.aLane lane then PTOP.GuardModel.sourceAWeights lane
      else Native.weights lane) = Native.weights := by
    funext lane
    by_cases ha : PTOP.EarlyRows.aLane lane
    · simp only [ha, ↓reduceIte]
      exact (hAWeights lane ha).symm
    · simp only [ha, ↓reduceIte]
      rfl
  unfold installSourceLayout installAWeights sourceLayoutOnly realTemplate publicTemplate
  dsimp only
  congr 1

/-- Discharges `QuickSufficient U realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck`
for EVERY compiled payment universe `U`, given only the A-lane weight equality `hAWeights`. -/
theorem quickSufficient_real (U : List CompiledPayment)
    (hAWeights : ∀ lane, PTOP.EarlyRows.aLane lane → Native.weights lane = PTOP.GuardModel.sourceAWeights lane) :
    QuickSufficient U realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck := by
  intro c _ w x h ch htg hg4 hnd
  have htgP : PTOP.GuardModel.traceGuard (realIssued ch) := of_decide_eq_true htg
  have hg4P : PTOP.GuardModel.guard4Fixed (realIssued ch) := of_decide_eq_true hg4
  have hndP : PTOP.GuardModel.NonDegenerate (realIssued ch) := of_decide_eq_true hnd
  have hspec := real_layout_guards_NonDegenerate_imply_specPassT Compile.unissuedPublic
    realRep PTOP.Satisfier.ext ch hndP htgP hg4P
  have hlay : installSourceLayout (realTemplate Compile.unissuedPublic) =
      realTemplate Compile.unissuedPublic := installSourceLayout_realTemplate_eq hAWeights
  have hbase : PTOP.GuardModel.qmBase = PTOP.Satisfier.base := base_eq_qmBase.symm
  unfold sourceIssued at hspec
  apply decide_eq_true
  generalize hg : installSourceLayout (realTemplate Compile.unissuedPublic) = g' at hspec hlay
  subst hlay
  generalize hb : PTOP.GuardModel.qmBase = b' at hspec hbase
  subst hbase
  exact hspec

#print axioms installSourceLayout_realTemplate_eq
#print axioms quickSufficient_real

end ManySpend.Quick
end
