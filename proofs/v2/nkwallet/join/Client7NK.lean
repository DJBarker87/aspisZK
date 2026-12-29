import nkwallet.join.ArithDecisionBridgeNK
import nkwallet.join.Compare7NK
import nkwallet.join.ClientRealHooksNK
import Transition10

/-!
# End-to-End V2-PIN-8 Split-Key Client Campaign Privacy (`Client7NK`)

Ports `docs/v2-128/closeout7/Client7.lean` to the V2-PIN-8 split-key stack (`AspisV2ProverPin8`
`4c82b27d`, `AspisV2ClientPin8` `d9787e0d`), composing:
1. `ClientRealHooksNK.client_campaign_zero_discrepancy_nk` (real translated PIN-8 wallet driver
   `Runtime.NK.executionNK` + durable publication + workspace readiness + serial equivalence),
2. `Compare7NK.balancedNK` and `Compare7NK.walletTableNK` (split-key NKSPLIT balanced masking
   distance `D_NK n r` under `FieldOrderNK.layoutNK` and `HeaderClosed` query table),
3. `ArithDecisionBridgeNK.decision15_arithmetic_exact_nk` (zero-discrepancy per-live-attempt
   arithmetic agreement from `HonestDeviceAllocations10NK` and `Transition10.transitionOK_builder_pub`).

Yields `client7_nk`: the real translated PIN-8 wallet driver is within `Compare7NK.distanceNK n r`
(`= D_NK n r + R3.cost 0 (8 * n)`) of `Adaptive.simulation e₀ keys pay client`, with zero retained
`KeyTapeMatchingNK` or `drive_close_tape` premises.
-/

noncomputable section
namespace V2.NKWallet.Join.Client7NK

open PMF Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover10
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.MultiRho3 V2.Coupling.Fifteen.Arith
open V2.Coupling.NK V2.Coupling.NK.R3 V2.Coupling.NK.Fourteen V2.Coupling.NK.Fourteen.Adaptive
open V2.Coupling.NK.Fifteen V2.Coupling.NK.Seven
open V2.ClientProof V2.ClientProof.NK V2.ClientProof.Construction.NK
open V2.ClientProof.Construction.Request V2.ClientProof.Construction.Request.NK
open V2.ClientProof.Runtime.NK V2.ClientProof.Iso8 V2.ClientProof.RealHooks.NK
open V2Model.NK V2Model.NK.Privacy
open V2.NKWallet.Arith V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.ArithDecisionBridgeNK
open AspisV2Prover.f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] madeNK publishedNK V2.Sound.IOP.Payment.baseNK
  V2.ClientProof.actual V2.Cost2.v2EquivF_comp V2.NKWallet.Join.ReorderNK.logOfNK V2.Coupling.NK.R3.Stop12.log12
  V2.NKWallet.Join.RealArithInstanceNK.realArithNK Wire.Attempted.coeffWitness
  V2.NKWallet.Join.Helper3NK.rustActOfNK

/-- Honest split-key R16 client input conditions (mirroring `V2.Coupling.Seven.Inputs`),
extending `InputsR16NK` with the pinned V2 domain-fingerprint binding. -/
structure Inputs8NK {K I : Type} (pay : K → I → Wire.PublicPayment)
    (args : K → I → ArgsNK) : Prop
    extends InputsR16NK pay args where
  fingerprints : ∀ x j, (pay x j).fingerprints = pinnedFingerprints

/-- Explicit honest-device allocation premises for the translated V2-PIN-8 client and prover
(mirroring `ClientProof.HonestDeviceAllocations10`). Allocation success is always a named
premise, never an axiom. -/
structure HonestDeviceAllocations10NK
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (lo hi : SharedLoPoints) : Prop
    extends HonestDeviceAllocations8 w lo hi where
  fresh_insert : FreshBTreeSetInsertSpec
  box27 : BoxArray27InitSpec
  reserve_262k : TryReserveExactSpec

/-- Extract `Arith.HonestDeviceAllocationsNK lo hi` from `HonestDeviceAllocations10NK w lo hi`. -/
theorem toArithAllocNK
    {w : AspisV2Client.f5w24_prover.WorkerScratch24}
    {lo hi : SharedLoPoints}
    (alloc : HonestDeviceAllocations10NK w lo hi) :
    V2.NKWallet.Arith.HonestDeviceAllocationsNK lo hi where
  fresh_eq := alloc.fresh_insert
  box_eq := alloc.box27
  reserve_eq := alloc.reserve_262k
  shared_lo_1024 := by
    rw [V2.NKWallet.ProverParityNK.eq_f5w24_prover_SharedLoPoints_new]
    exact alloc.shared_lo_1024
  shared_lo_256 := by
    rw [V2.NKWallet.ProverParityNK.eq_f5w24_prover_SharedLoPoints_new]
    exact alloc.shared_lo_256

section Client7NK

variable {K I V : Type} {n r : ℕ}
  [Fintype K] (keys : PMF K) (D : Geometry M F G)
  (pay : K → I → Wire.PublicPayment)
  (args : K → I → ArgsNK)
  (honest : Inputs8NK pay args)

/-- Valid 139-link `baseNK` trace built by `AspisV2ClientPin8` for payment `(x, j)`. -/
def validOfNK (x : K) (j : I) :
    ValidTrace (V2.Sound.IOP.Payment.baseNK (Wire.statement (pay x j)).statement D) :=
  ⟨V2.Coupling.R3.Witness.logical (actual (trOf pay args honest.toInputsR16NK x j)),
   (valid_air_of_inputs pay args honest.toInputsR16NK D x j).1⟩

/-- Concrete `HeaderClosed` query table for the V2-PIN-8 wallet campaign. -/
def tableOfNK (client : K → Wire.Client I V n r) (extra : K → Finset Bytes) :
    K → Finset Bytes :=
  walletTableNK e₀ layoutNK D pay (validOfNK D pay args honest) client extra

omit [Fintype K] in
private theorem built_clauses_nk (x : K) (j : I) :
    let u := inputOf pay args honest.toInputsR16NK x j
    V2.Prover8.Term.TransitionOK u.pub ∧
    (∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement (pay x j)).bytes.bytes) ∧
    ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ rowIdx : Fin 1024, ∃ y, (V2.Coupling.NK.Fifteen.Client.column u c).val[rowIdx.val]? = some y ∧
        y.val < 2147483647 ∧ (y.val : M) = (validOfNK D pay args honest x j).1 c (Payment.number.symm rowIdx) := by
  intro u
  obtain ⟨v, hv, hb, _⟩ := bytesNK (args x j) (honest.valid x j) (pay x j)
    (honest.fields_match x j) (honest.correct_tree x j)
  have hcols : ColumnsNK (trOf pay args honest.toInputsR16NK x j) :=
    (builtNK (args x j) (honest.valid x j)).2.1
  refine ⟨?_, ⟨v, ?_, hb⟩, ?_⟩
  · change V2.Prover8.Term.TransitionOK (V2.ClientProof.statement (publishedNK (args x j) (honest.valid x j)))
    rw [builtStatementNK (args x j) (honest.valid x j) (pay x j)
      (honest.fields_match x j) (honest.correct_tree x j)]
    exact V2.ClientProof.transitionOK_builder_pub (pay x j)
  · change (V2.ClientProof.statement (publishedNK (args x j) (honest.valid x j))).encode_public_bytes =
      Result.ok (.Ok v)
    rw [encode]
    exact hv
  · intro c
    refine ⟨(hcols c).1, fun rowIdx => ?_⟩
    simp only [u, inputOf, inputNK, validOfNK, V2.Coupling.R3.Witness.logical,
      Equiv.apply_symm_apply]
    exact cellsNK _ hcols c rowIdx

/-- **End-to-end translated V2-PIN-8 wallet privacy theorem (`client7_nk`)**:
for any `n, r`, the real translated PIN-8 client + prover execution (`Runtime.NK.executionNK`)
under `HonestDeviceAllocations10NK w lo hi`, `Inputs8NK pay args`, and `publicationNK` is
within `Compare7NK.distanceNK n r` (`= D_NK n r + R3.cost 0 (8 * n)`) of the ideal
simulation `Adaptive.simulation e₀ keys pay client`. -/
theorem client7_nk
    (client : K → Wire.Client I V n r)
    (extra : K → Finset Bytes)
    (lo hi : SharedLoPoints)
    (other : Retry5.NK.Output → Wire.Result)
    (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (plans : ∀ x, MultiRho3.Randomness (tableOfNK D pay args honest client extra x) n →
      I → Digest → Client.Disk → PMF (Fin 8 → Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOfNK D pay args honest client extra x) n → CallbacksNK I)
    (alloc : HonestDeviceAllocations10NK w lo hi)
    (published : ∀ x z,
      publicationNK (Adaptive.oracle (tableOfNK D pay args honest client extra) (n := n) x z)
        mode (supplyOf w) (cb x z)) :
    Close
      (keys.bind fun x => (coins (tableOfNK D pay args honest client extra x) n).bind fun z =>
        let Hx := Adaptive.oracle (tableOfNK D pay args honest client extra) (n := n) x z
        let exec := executionNK Hx io mode (args x)
          (stOf pay args honest.toInputsR16NK x) (trOf pay args honest.toInputsR16NK x)
          (supplyOf w) (plans x z) (cb x z)
        (Client.drive Hx exec other (client x) z.2 []).map fun v => (x, v))
      (Adaptive.simulation e₀ keys pay client)
      (distanceNK n r) := by
  let valid := validOfNK D pay args honest
  let S := tableOfNK D pay args honest client extra
  let R := reqNK e₀ D pay valid
  have hpub : ∀ x j, (R x j).publicInput = (Wire.statement (pay x j)).bytes := fun _ _ => rfl
  have hbound : Close
      (balanced e₀ layoutNK keys S (fun x => coins (S x) n) R (fun x => mark (client x) True))
      (Adaptive.simulation e₀ keys pay (fun x => mark (client x) True))
      (D_NK n r) :=
    balancedNK e₀ layoutNK keys D pay valid (fun x => mark (client x) True) S
      (walletTableNK_closed e₀ layoutNK D pay valid client extra)
      (walletTableNK_complete e₀ layoutNK D pay valid client extra)
      (walletTableNK_scope e₀ layoutNK D pay valid client extra)
      (walletTableNK_footprint e₀ layoutNK D pay valid client extra)
  have hArith : ∀ x z j s0 i,
      let Hx := Adaptive.oracle S (n := n) x z
      let b := V2.Coupling.NK.Fifteen.bundle Hx s0 e₀ layoutNK (R x j)
      V2.Coupling.NK.R3.Stop12.live12 e₀ b (V2.Coupling.NK.R3.Stop12.log12 e₀ (R x j) b Hx) i →
        arithmetic Hx (inputOf pay args honest.toInputsR16NK x j).pub
          (inputOf pay args honest.toInputsR16NK x j).trace
          s0 lo hi e₀ layoutNK (R x j) i := by
    intro x z j s0 i Hx b hlive
    obtain ⟨htrans, hpub_ex, hcols⟩ := built_clauses_nk D pay args honest x j
    exact decision15_arithmetic_exact_nk D (pay x j) (honest.fingerprints x j)
      (valid x j) (inputOf pay args honest.toInputsR16NK x j)
      htrans hpub_ex hcols lo hi (toArithAllocNK alloc) Hx s0 i hlive
  exact client_campaign_zero_discrepancy_nk pay args honest.toInputsR16NK
    e₀ layoutNK keys R hpub client S w lo hi alloc.toHonestDeviceAllocations8
    other io mode plans cb published
    (walletTableNK_covers e₀ layoutNK D pay valid client extra)
    (D_NK n r) hbound hArith

end Client7NK

#print axioms toArithAllocNK
#print axioms validOfNK
#print axioms client7_nk

end V2.NKWallet.Join.Client7NK
