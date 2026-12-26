import OrderedBound15
import ArithDecision
import StdLib10
import Transition10
import ClientExecution
import ClientPublic
import ClientAllocation
import ClientAttempt
import ClientTasks
import DomainJobs
import EncodedJobs
import SecretChecks
import SecretExit
import SecretPair7
import WorkerEquivalence
import CopyClasses
import BitReversal8
import MonoIso8

noncomputable section
namespace V2.Coupling.Fifteen
open Aeneas Aeneas.Std
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Twelve Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof
open V2.Coupling.Fifteen.Ordered
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual
  V2.Cost2.v2EquivF_comp MultiRho3.logOf Wire.Joint.realArith
  Wire.Attempted.coeffWitness V2.Helper3.rustActOf

private def stmtOf (p : Wire.PublicPayment) := (Wire.statement p).statement

section ClientTen
variable {K I V : Type} {r : ℕ}
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (args : K → I → Args)
    (honest : ClientProof.HonestInputPrecondition10 pay args r)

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
local notation "pairs" => (fun x j => Construction.includeBalance (stmtOf (pay x j)) _
  (honest.valid x j) (Construction.Auxiliary.links _ _ (honest.valid x j) (links x j)))
local notation "relation" => (fun x j => Construction.validTrace (stmtOf (pay x j))
  D (args x j) (honest.valid x j) (lanes x j) (pairs x j))
local notation "valid" => (fun x => Runtime.witness (tr x) D (pay x) (relation x))
local notation "rust" => (fun x => Runtime.input (st x) (tr x))
local notation "S" => table e₀ R3.FieldOrder.layout D pay valid client extra
local notation "H" => Fourteen.Adaptive.oracle S (n := nMax)

variable (w : AspisV2Client.f5w24_prover.WorkerScratch24)
local notation "supply" => (fun (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) => Workspace.fresh w)

omit [Fintype K] in
private theorem built_clauses_real (x : K) (j : I) :
    (∃ v, (rust x j).pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement (pay x j)).bytes.bytes) ∧
    ∀ c, (Client.column (rust x j) c).val.length = 1024 ∧
      ∀ rowIdx : Fin 1024, ∃ u, (Client.column (rust x j) c).val[rowIdx.val]? = some u ∧
        u.val < 2147483647 ∧ (u.val : M) = (valid x j).1 c (Payment.number.symm rowIdx) := by
  obtain ⟨v, hv, hb, _⟩ := Construction.Request.bytes (args x j) (honest.valid x j)
    (pay x j) (honest.fields_match x j) (honest.correct_tree x j)
  have hcols : Runtime.Columns (tr x j) := (Construction.built (args x j) (honest.valid x j)).2.1
  refine ⟨⟨v, ?_, hb⟩, ?_⟩
  · change (ClientProof.statement (st x j)).encode_public_bytes = Result.ok (.Ok v)
    rw [encode]
    exact hv
  · intro c
    refine ⟨(hcols c).1, fun rowIdx => ?_⟩
    simp only [Runtime.input, column_eq, Runtime.witness, R3.Witness.logical, Equiv.apply_symm_apply]
    exact Runtime.cells (tr x j) hcols c rowIdx

omit [Fintype K] in
/-- Unconditional deterministic attempt alignment (`Ordered.aligned`) under `R3.FieldOrder.layout`
for the real split browser-worker wallet, discharging `haligned` for every key `x`, oracle `h`,
client tree `t`, and seed tuple `s`. -/
theorem ordered_aligned_real_wallet {n k : ℕ}
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (x : K) (h : MultiRho3.Hash) (t : Wire.Client I V n k) (s : Fin n → Digest) :
    Ordered.aligned e₀ lo hi h
      (requests (pay x) (Twelve.payment e₀ D pay valid x))
      (rust x) t s := by
  induction t with
  | done v => trivial
  | ask key f ih => exact ih (h key) s
  | pay j f ih =>
    unfold Ordered.aligned
    refine ⟨fun i hlive12 => ?_, ih _ (Fin.tail s)⟩
    have hreq : requests (pay x) (Twelve.payment e₀ D pay valid x) j =
        ⟨(Wire.statement (pay x j)).bytes,
          Wire.Joint.realArith e₀ (Wire.statement (pay x j))
            (Wire.Attempted.coeffWitness (R3.Witness.logical (R3.Witness.clean
              (fun c r => (valid x j).1 c (Payment.number.symm r)))))
            (V2.Helper3.rustActOf (Wire.statement (pay x j)).statement
              (Wire.Attempted.coeffWitness (R3.Witness.logical (R3.Witness.clean
                (fun c r => (valid x j).1 c (Payment.number.symm r))))))⟩ := by
      unfold requests Online.request Twelve.payment Twelve.rows; rfl
    rw [hreq] at hlive12 ⊢
    have htrans : V2.Prover8.Term.TransitionOK (rust x j).pub :=
      transitionOK_published (args x j) (honest.valid x j) (pay x j)
        (honest.fields_match x j) (honest.correct_tree x j)
    have hbuilt := built_clauses_real D pay args honest x j
    exact Arith.decision15_arithmetic_exact D (pay x j) (honest.fingerprints x j)
      (valid x j) (rust x j) htrans hbuilt.1 hbuilt.2 lo hi
      (arithAlloc_of_alloc10 alloc) h (s 0) i hlive12

/-- `Ordered.discrepancy = 0` for the real split browser-worker wallet under
`R3.FieldOrder.layout`, with zero remaining alignment hypotheses. -/
theorem ordered_discrepancy_eq_zero
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi) :
    Ordered.discrepancy e₀ keys D pay valid client extra rust lo hi = 0 := by
  unfold Ordered.discrepancy
  have hzero : ∀ x, Honest.chance (coins (S x) nMax)
      (fun z => Fourteen.Adaptive.sampled e₀ R3.FieldOrder.layout (H x z)
          (requests (pay x) (Twelve.payment e₀ D pay valid x)) (client x) z.2 ∧
        ¬ Ordered.aligned e₀ lo hi (H x z)
          (requests (pay x) (Twelve.payment e₀ D pay valid x)) (rust x) (client x) z.2) = 0 := by
    intro x
    have hal : ∀ z, Ordered.aligned e₀ lo hi (H x z)
        (requests (pay x) (Twelve.payment e₀ D pay valid x)) (rust x) (client x) z.2 := fun z =>
      ordered_aligned_real_wallet D pay args honest lo hi w alloc x (H x z) (client x) z.2
    simp [Honest.chance, avg, hal]
  simp [hzero, avg]

/-- Complete client-to-model comparison theorem (`clientTen`) under the pinned prover's
exact expansion order `R3.FieldOrder.layout` with `discrepancy = 0` proved unconditionally.
Removes the unquantified `discrepancy` term, `haligned`, `TransitionOK`, and all 13
value-only Rust standard-library contracts. -/
theorem clientTen
    (plans : ∀ x, MultiRho3.Randomness (S x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (S x) nMax → Runtime.Callbacks I)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z)) :
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z)
        (Runtime.execution (H x z) io mode (args x) (st x) (tr x) supply (plans x z) (cb x z))
        other (client x) z.2 []).map fun v => (x, v))
      (simulation e₀ keys pay client)
      (620901 / 10 ^ 45 + 1 / 2 ^ 211) := by
  have hready : ∀ x z j s d i, ClientProof.Dispatch.prepared (H x z) (supply j s d i)
      (st x j) (tr x j) (block (attemptSeed (H x z) s i)) := fun x z j s _ i =>
    (Workspace.preparedIff _ _ alloc.worker_scratch _ _ _).mpr
      (Workspace.ready (H x z) w alloc.worker_scratch _ _ _
        (Workspace.submitted (H x z) w _ _ _
          (Workspace.scheduled (H x z) w alloc.worker_scratch _ _ _
            ((Workspace.enough (H x z) w alloc.worker_scratch _ _ _).mp
              ((Workspace.workerIff _ _ alloc.worker_scratch _ _ _).mpr
                (ClientProof.requiredCalls_proved _ _ _ _))))))
  have hserial : ∀ x z j s d i, Fourteen.Worker.serial
      (Runtime.scheduleAt (H x z) (st x) (tr x) supply false j s d i) =
      trial (H x z) (ClientProof.statement (st x j)) (ClientProof.trace (tr x j)) s lo hi i := by
    intro x z j s _ i
    obtain ⟨v, enc, _⟩ := Construction.Request.bytes (args x j) (honest.valid x j)
      (pay x j) (honest.fields_match x j) (honest.correct_tree x j)
    exact ClientProof.Seeded.attempt (H x z) w _ _ lo hi s i v enc
      (ClientProof.Seeded.includeErrors _ _ _ _ _ _ _
        (ClientProof.Seeded.checked _ _ _ _ _ _ _
          (ClientProof.Seeded.resumeBoth7 _ _ _ _ _ _ _
            (ClientProof.Iso8.reservedSuffix8_of_alloc _ _ _ _ _ _ alloc.toHonestDeviceAllocations8 _))))
  let A := fun x z => Runtime.hooks (H x z) io mode (args x) (st x) (tr x) supply (plans x z)
  have hsame : ∀ x z, Runtime.execution (H x z) io mode (args x) (st x) (tr x) supply (plans x z) (cb x z) = A x z :=
    fun x z => Runtime.executionEq (H x z) io mode (args x) (st x) (tr x) supply (plans x z) (cb x z)
      (published x z) (hready x z)
  simp only [hsame]
  have hcmp := Ordered.comparison e₀ keys D pay valid client extra rust lo hi other A
    (fun x z => by
      refine ⟨Runtime.scheduleAt (H x z) (st x) (tr x) supply false, Store.Valid (H x z), ?_, ?_, ?_⟩
      · exact Runtime.built (H x z) io mode (args x) (st x) (tr x) supply (plans x z) D (pay x) (relation x)
          (fun j => (Construction.built (args x j) (honest.valid x j)).1)
          (fun j => by
            obtain ⟨v, hv, hb, _⟩ := Construction.Request.bytes (args x j) (honest.valid x j)
              (pay x j) (honest.fields_match x j) (honest.correct_tree x j)
            exact ⟨v, hv, hb⟩)
          (fun j => (Construction.built (args x j) (honest.valid x j)).2.1)
      · exact Runtime.linked (H x z) io mode (args x) (st x) (tr x) supply (plans x z) lo hi
          (hready x z) (hserial x z)
      · exact Runtime.stored (H x z) io mode (args x) (st x) (tr x) supply (plans x z))
    alloc.shared_lo_1024 alloc.shared_lo_256 honest.budget
  have hdisc := ordered_discrepancy_eq_zero keys D pay args honest client extra lo hi w alloc
  rw [hdisc, add_zero] at hcmp
  exact hcmp

end ClientTen

#print axioms ordered_aligned_real_wallet
#print axioms ordered_discrepancy_eq_zero
#print axioms clientTen
end V2.Coupling.Fifteen
