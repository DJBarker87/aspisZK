#!/usr/bin/env python3
"""Generate ClientEightBound15.lean: V2.Coupling.Fifteen.clientEight without
CrossTypeParametricity or BitReversalTotal."""
from pathlib import Path
import sys

out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("proof8/src")
text = """import ClientFiveBound15
import WorkerEquivalence
import CopyClasses
import SecretPair7
import BitReversal8
import HonestPremises8
import MonoIso8
noncomputable section
namespace V2.Coupling.Fifteen
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Twelve Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 150000

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual

variable {K I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (args : K → I → Args)
    (honest : ClientProof.HonestInputPrecondition pay args r)

local notation "tr" => (fun x j => Construction.made (args x j) (honest.valid x j))
local notation "st" => (fun x j => Construction.published (args x j) (honest.valid x j))
local notation "families" => (fun x j => ClientProof.Round.madeBlockEquations
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j) D)
local notation "links" => (fun x j => ClientProof.Round.madeBlockLinks
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j))

variable (client : K → Wire.Client I V nMax r) (extra : K → Finset Bytes)
    (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)

local notation "lanes" => (fun x j => Construction.allFamilies _ (honest.valid x j) _
  (honest.fields_match x j) D (Construction.Auxiliary.families _ (honest.valid x j) _
  (honest.fields_match x j) D (families x j)))
local notation "pairs" => (fun x j => Construction.includeBalance (paymentStatement (pay x j)) _
  (honest.valid x j) (Construction.Auxiliary.links _ _ (honest.valid x j) (links x j)))
local notation "relation" => (fun x j => Construction.validTrace (paymentStatement (pay x j))
  D (args x j) (honest.valid x j) (lanes x j) (pairs x j))
local notation "valid" => (fun x => Runtime.witness (tr x) D (pay x) (relation x))
local notation "rust" => (fun x => Runtime.input (st x) (tr x))
local notation "S" => table e traceOrder D pay valid client extra
local notation "H" => Fourteen.Adaptive.oracle S (n := nMax)

variable (w : AspisV2Client.f5w24_prover.WorkerScratch24)
local notation "supply" => (fun (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) => Workspace.fresh w)
variable (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (honest.valid y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (honest.valid y j) (Construction.allFamilies _ (honest.valid y j) _ (honest.fields_match y j) D
          (Construction.Auxiliary.families _ (honest.valid y j) _ (honest.fields_match y j) D
            (ClientProof.Round.madeBlockEquations (args y j) (honest.valid y j) (pay y j)
              (honest.fields_match y j) (honest.correct_tree y j) D)))
        (Construction.includeBalance _ _ (honest.valid y j)
          (Construction.Auxiliary.links _ _ (honest.valid y j)
            (ClientProof.Round.madeBlockLinks (args y j) (honest.valid y j) (pay y j)
              (honest.fields_match y j) (honest.correct_tree y j)))))) client extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))

variable (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
  (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (honest.valid y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (honest.valid y j) (Construction.allFamilies _ (honest.valid y j) _ (honest.fields_match y j) D
          (Construction.Auxiliary.families _ (honest.valid y j) _ (honest.fields_match y j) D
            (ClientProof.Round.madeBlockEquations (args y j) (honest.valid y j) (pay y j)
              (honest.fields_match y j) (honest.correct_tree y j) D)))
        (Construction.includeBalance _ _ (honest.valid y j)
          (Construction.Auxiliary.links _ _ (honest.valid y j)
            (ClientProof.Round.madeBlockLinks (args y j) (honest.valid y j) (pay y j)
              (honest.fields_match y j) (honest.correct_tree y j)))))) client extra x) nMax →
    Runtime.Callbacks I)
local notation "B" => (fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
  supply (plans x z) (cb x z))

/-- Client-to-prover comparison theorem (`clientEight`) with `BitReversalTotal`
proved unconditionally and `CrossTypeParametricity` deleted completely.

Compared to `clientSeven`:
- `reversals : BitReversalTotal` is eliminated (proved from bit-level `reverseBitsBv`
  in `AspisV2Prover/FunsExternal.lean`);
- `param : CrossTypeParametricity` is deleted completely (`Result.is_err` is defined
  by pattern matching in `AspisV2/FunsExternal.lean`; `Vec.try_reserve_exact` at the
  two crate-local element types `Point<M31>` (`256`/`1024` elems, `2,048`/`8,192` B)
  and `PoolV1PairCopyRowLinkV1` (`≤ 127 + 72` elems, `8` B/elem) is moved into
  `HonestDeviceAllocations8`);
- Only three structured premises remain alongside `io : Store.DurableStorage`:
  `honest : HonestInputPrecondition`, `alloc : HonestDeviceAllocations8`, and
  `published : ∀ x z, DurablePublicationContract`. -/
theorem clientEight
    (alloc : ClientProof.HonestDeviceAllocations8 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z)) :
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z) (B x z) other (client x) z.2 []).map fun v => (x,v))
      (simulation e keys pay client)
      (620901/10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  exact clientFive e keys D pay args honest.valid honest.fields_match families links client extra lo hi other io mode w
    plans cb alloc.worker_scratch published honest.correct_tree
    (fun x z j s i => (Workspace.workerIff _ _ alloc.worker_scratch _ _ _).mpr
      (ClientProof.requiredCalls_proved _ _ _ _))
    (fun x z j s i => ClientProof.Seeded.resumeBoth7 _ _ _ _ _ _ _
      (ClientProof.Iso8.reservedSuffix8_of_alloc _ _ _ _ _ _ alloc _))
    alloc.shared_lo_1024 alloc.shared_lo_256 honest.budget

#print axioms clientEight
end V2.Coupling.Fifteen
"""
out.mkdir(parents=True, exist_ok=True)
(out / "ClientEightBound15.lean").write_text(text)
