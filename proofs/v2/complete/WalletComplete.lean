import ComposedComplete
import ClientTenBound15
import RealWithdrawalWitness10

/-!
# Completeness for the honest wallet input (`WalletComplete`)

`composed_noAcceptedPublication_le` quantifies over an arbitrary prover input `u` constrained by
`TransitionOK u.pub`, `hpub_ex` and `hcols`.  Here `u` is the input the honest wallet builds
(`Runtime.input (published a h) (made a h)`) and the payment witness is the one the same build
produces (`Runtime.witness`), under the existing `HonestInputPrecondition10`.  The three premises
become theorems (`transitionOK_published`, `Request.bytes`, `Runtime.cells`), copied from the
private clause `built_clauses_real` of `ClientTenBound15`.
-/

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

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "D₀" => v2Geometry

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual
  V2.Cost2.v2EquivF_comp MultiRho3.logOf Wire.Joint.realArith
  Wire.Attempted.coeffWitness V2.Helper3.rustActOf

def stmtOf (p : Wire.PublicPayment) := (Wire.statement p).statement

section Wallet
variable {I : Type} (pay : Unit → I → Wire.PublicPayment) (args : Unit → I → Args) {r : ℕ}
    (honest : ClientProof.HonestInputPrecondition10 pay args r)

local notation "tr" => (fun x j => Construction.made (args x j) (honest.valid x j))
local notation "st" => (fun x j => Construction.published (args x j) (honest.valid x j))
local notation "families" => (fun x j => ClientProof.Round.madeBlockEquations
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j) D₀)
local notation "links" => (fun x j => ClientProof.Round.madeBlockLinks
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j))
local notation "lanes" => (fun x j => Construction.allFamilies _ (honest.valid x j) _
  (honest.fields_match x j) D₀ (Construction.Auxiliary.families _ (honest.valid x j) _
  (honest.fields_match x j) D₀ (families x j)))
local notation "pairs" => (fun x j => Construction.includeBalance (stmtOf (pay x j)) _
  (honest.valid x j) (Construction.Auxiliary.links _ _ (honest.valid x j) (links x j)))
local notation "relation" => (fun x j => Construction.validTrace (stmtOf (pay x j))
  D₀ (args x j) (honest.valid x j) (lanes x j) (pairs x j))

/-- The payment witness of the honest wallet build. -/
def walletValid (j : I) :
    ValidTrace (Payment.Pin3.relation (Wire.statement (pay () j)).statement D₀) :=
  Runtime.witness (tr ()) D₀ (pay ()) (relation ()) j

/-- The prover input of the honest wallet build. -/
def walletInput (j : I) : InputPair := Runtime.input (st ()) (tr ()) j

theorem wallet_clauses (j : I) :
    TransitionOK (walletInput pay args honest j).pub ∧
    (∃ v, (walletInput pay args honest j).pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement (pay () j)).bytes.bytes) ∧
    ∀ c : Fin 27, (Client.column (walletInput pay args honest j) c).val.length = 1024 ∧
      ∀ rowIdx : Fin 1024, ∃ u, (Client.column (walletInput pay args honest j) c).val[rowIdx.val]? = some u ∧
        u.val < 2147483647 ∧ (u.val : M) = (walletValid pay args honest j).1 c (Payment.number.symm rowIdx) := by
  refine ⟨?_, ?_, ?_⟩
  · exact transitionOK_published (args () j) (honest.valid () j) (pay () j)
      (honest.fields_match () j) (honest.correct_tree () j)
  · obtain ⟨v, hv, hb, _⟩ := Construction.Request.bytes (args () j) (honest.valid () j)
      (pay () j) (honest.fields_match () j) (honest.correct_tree () j)
    refine ⟨v, ?_, hb⟩
    change (ClientProof.statement (Construction.published (args () j) (honest.valid () j))).encode_public_bytes = Result.ok (.Ok v)
    rw [encode]
    exact hv
  · have hcols : Runtime.Columns (Construction.made (args () j) (honest.valid () j)) :=
      (Construction.built (args () j) (honest.valid () j)).2.1
    intro c
    refine ⟨(hcols c).1, fun rowIdx => ?_⟩
    simp only [walletInput, walletValid, Runtime.input, column_eq, Runtime.witness,
      R3.Witness.logical, Equiv.apply_symm_apply]
    exact Runtime.cells _ hcols c rowIdx

/-- **Completeness for the honest wallet input.** `composed_noAcceptedPublication_le` with the prover
input `u` fixed to the one the wallet builds and with `htrans`, `hpub_ex` and `hcols` removed. -/
theorem composed_wallet_noAcceptedPublication (j : I)
    (lo hi : SharedLoPoints) (allocP : HonestDeviceAllocations lo hi)
    (allocV : VerifierAllocations)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (sv : SolanaDigest)
    (caller : CommonCaller pub_v o (pay () j).data (pay () j).envelope) :
    let U := freshTable D₀ (pay () j) (walletValid pay args honest j)
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
    Honest.chance (coins U nMax) (fun z =>
      ¬ AcceptedPublication (walletInput pay args honest j) pub_v o sv (H z) (z.2 0)) ≤
      ((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 + (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211)) +
      620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 179 := by
  obtain ⟨ht, hp, hc⟩ := wallet_clauses pay args honest j
  exact composed_noAcceptedPublication_le (pay () j) (honest.fingerprints () j)
    (walletValid pay args honest j) (walletInput pay args honest j) ht hp hc lo hi allocP allocV
    pub_v o sv caller

end Wallet

/-- The honest-input precondition for the real V2-PIN-5 withdrawal witness. -/
theorem realHonest : ClientProof.HonestInputPrecondition10
    (fun (_ : Unit) (_ : Unit) => realPay) (fun (_ : Unit) (_ : Unit) => realArgs)
    Coupling.Twelve.rMax where
  valid _ _ := realValid
  fields_match _ _ := realFields_eq
  correct_tree _ _ := realCorrectTree
  budget := le_refl _
  fingerprints _ _ := rfl

/-- **Joint instance.** For the real withdrawal witness, the completeness bound holds with `u`,
`hfp`, `htrans`, `hpub_ex` and `hcols` discharged; the remaining premises are the allocation
rows, `VerifierAllocations` and `CommonCaller`. -/
theorem composed_real_withdrawal_noAcceptedPublication
    (lo hi : SharedLoPoints) (allocP : HonestDeviceAllocations lo hi)
    (allocV : VerifierAllocations)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (sv : SolanaDigest)
    (caller : CommonCaller pub_v o realPay.data realPay.envelope) :
    let U := freshTable D₀ realPay (walletValid (fun _ _ => realPay) (fun _ _ => realArgs) realHonest ())
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
    Honest.chance (coins U nMax) (fun z =>
      ¬ AcceptedPublication (walletInput (fun _ _ => realPay) (fun _ _ => realArgs) realHonest ())
        pub_v o sv (H z) (z.2 0)) ≤
      ((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 + (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211)) +
      620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 179 :=
  composed_wallet_noAcceptedPublication (fun _ _ => realPay) (fun _ _ => realArgs) realHonest ()
    lo hi allocP allocV pub_v o sv caller

#print axioms wallet_clauses
#print axioms composed_wallet_noAcceptedPublication
#print axioms composed_real_withdrawal_noAcceptedPublication

end V2.Complete
