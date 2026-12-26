import WalletCaller

/-! # Joint instance for the real withdrawal (`WalletJoint`)

`composed_real_withdrawal_noAcceptedPublication` with `pub_v`, `o` and `caller` instantiated by the
verifier-typed copy of the wallet's own statement. The remaining hypotheses are the named
`HonestDeviceAllocations lo hi` and `VerifierAllocations`; `sv` is a universally quantified digest. -/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std AspisV2Prover AspisV2Prover.f5w24_prover
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term
open aspis_statement.pool_v1.f5w24_types
open AspisV2 AspisV2.aspis_r1_cost_probe AspisV2.aspis_r1_cost_probe.f5w24_one_tx
open AspisV2.aspis_r1_cost_probe.f5w24_verify V2.Refine.Fwd8
open V2.Coupling.Twelve V2.Coupling.Fourteen.Adaptive
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Iff
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling V2.Coupling.Fourteen V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith
open V2.Coupling.R3 V2.Coupling.R3.FieldOrder
open V2.Helper3 V2.MultiRho3
open scoped Classical V2.Sound.Concrete

open V2.ClientProof V2.ClientProof.RealWitness10 V2.Coupling.Fifteen.Client

set_option autoImplicit false
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- **Joint instance.** For the real PIN-5 withdrawal witness, with the wallet's own public
statement (`VPub.pubV realPay`, slices `VPub.slicesV realPay`), the completeness bound holds under
`HonestDeviceAllocations` and `VerifierAllocations` only. -/
theorem composed_real_withdrawal_joint
    (lo hi : SharedLoPoints) (allocP : HonestDeviceAllocations lo hi)
    (allocV : VerifierAllocations) (sv : SolanaDigest) :
    let U := freshTable v2Geometry realPay (walletValid (fun _ _ => realPay) (fun _ _ => realArgs) realHonest ())
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
    Honest.chance (coins U nMax) (fun z =>
      ¬ AcceptedPublication (walletInput (fun _ _ => realPay) (fun _ _ => realArgs) realHonest ())
        (VPub.pubV realPay) (some (VPub.slicesV realPay)) sv (H z) (z.2 0)) ≤
      ((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 + (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211)) +
      620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 179 :=
  composed_real_withdrawal_noAcceptedPublication lo hi allocP allocV _ _ sv (VPub.commonCaller_pubV realPay)

#print axioms composed_real_withdrawal_joint
end V2.Complete
