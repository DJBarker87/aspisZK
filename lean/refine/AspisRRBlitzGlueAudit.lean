import AspisRRBlitzGlueClean

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzGlue
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealSwap
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)

/-- An explicit independent family/coins/carrier product satisfies all four law
properties, without any resampling hypothesis. This does not identify it with
an existing wallet law. -/
theorem product_guard_all
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    [Fintype Seed] [Nonempty Seed]
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Input Bytes State Ctx) (D : Decoder) (pad : Input) (k n : Nat)
    (base : HonestCall.Law (Draw Secrets Bytes State Seed)) (zero : Seed × Seed) :
    let claw := independentCoins base n zero
    let slaw := coinMarginal n zero
    ∃ olaw : HonestCall.Law (Bytes → State),
      OracleResample (prodLaw claw olaw) olaw ∧
      CoinResample (prodLaw claw olaw) slaw ∧
      SwapResample (prodLaw claw olaw) (fun i => pairLaw olaw (slaw i)) ∧
      ∀ d ∈ (prodLaw claw olaw).weights.map Prod.fst,
        RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] []) :=
  joint_guard_law_exists RP E ctx C D pad k (independentCoins base n zero) (coinMarginal n zero)
    (independentCoins_resample base n zero)

/-- Exact unproved law-identification interface needed before reusing an old
wallet-law instance: equality for every REAL visible observation test. -/
def ExistingWalletProductTransport
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (oldLaw productLaw : HonestCall.Law (Draw Secrets Q A Seed)) : Prop :=
  ∀ test : List (Seen Public Request Publication Q A Ctx) → Prop,
    oldLaw.mass (fun d => test (visible (realLog RP E ctx C d))) =
      productLaw.mass (fun d => test (visible (realLog RP E ctx C d)))
end AspisRR.BlitzGlue

#check @AspisRR.BlitzGlue.product_guard_all
#check @AspisRR.BlitzGlue.ExistingWalletProductTransport
#check @AspisRR.BlitzGlue.rr_delivered_generic_final_clean
#print axioms AspisRR.BlitzGlue.product_guard_all
#print axioms AspisRR.BlitzGlue.Hidden.patchFresh_zero
#print axioms AspisRR.BlitzGlue.Hidden.hidden_read_le
#print axioms AspisRR.BlitzGlue.Hidden.b3_le
#print axioms AspisRR.BlitzGlue.h3_of_patchFresh
#print axioms AspisRR.BlitzGlue.requests_of_callsBelow
#print axioms AspisRR.BlitzGlue.budget_submissions
#print axioms AspisRR.BlitzGlue.mapped_reads_of_budget
#print axioms AspisRR.BlitzGlue.patchTargets_length
#print axioms AspisRR.BlitzGlue.targetHitBound_of_patchCap
#print axioms AspisRR.BlitzGlue.arbitrary_targets_counterexample
#print axioms AspisRR.BlitzGlue.swapResample_of
#print axioms AspisRR.BlitzGlue.independentCoins_resample
#print axioms AspisRR.BlitzGlue.rr_delivered_generic_final_clean_for
#print axioms AspisRR.BlitzGlue.rr_delivered_generic_final_clean
end
