import Compare7
noncomputable section
namespace V2.Coupling.Seven
open Fifteen
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Twelve Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {K I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (valid : ∀ x j, ValidTrace (Payment.Pin3.relation (Wire.statement (pay x j)).statement D))
    (client : K → Wire.Client I V n r) (extra : K → Finset Bytes)
    (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result)
local notation "W" => Twelve.payment e D pay valid
local notation "R" => (fun x => requests (pay x) (W x))
local notation "S" => walletTable e R3.FieldOrder.layout D pay valid client extra
local notation "H" => Fourteen.Adaptive.oracle S (n := n)

theorem drive (a : ∀ x, MultiRho3.Randomness (S x) n → Client.Hooks I)
    (calls : ∀ x z, ∃ jobs ok,
      Client.built (a x z) (pay x) (Twelve.rows D pay valid x) (rust x) ∧
      Client.linked (H x z) (a x z) (rust x) lo hi jobs ∧
      Client.stored (H x z) (a x z) ok)
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    Close (keys.bind fun x => (coins (S x) n).bind fun z =>
      (Client.drive (H x z) (a x z) other (client x) z.2 []).map fun v => (x,v))
      (simulation e keys pay client)
      (campaignBound n r 0 0 + (R3.cost 0 (8*n) + Fourteen.Adaptive.mismatch keys e R3.FieldOrder.layout lo hi S R rust client)) := by
  choose jobs ok build link store using calls
  let pool : ∀ x z, Pool (H x z) (rust x) lo hi :=
    fun x z => ⟨jobs x z, (a x z).plans, fun j s d i => (link x z j s d i).2⟩
  have h := Seven.comparison e R3.FieldOrder.layout keys D pay valid client extra rust lo hi other pool large small
  unfold threaded at h
  simp only [Fourteen.Adaptive.serialise] at h
  have eq : ∀ x z, Client.drive (H x z) (a x z) other (client x) z.2 [] =
      Fourteen.Adaptive.wallet (H x z) (R x) (rust x) lo hi other (client x) z.2 [] :=
    fun x z => Client.adapt _ _ _ (W x) _ _ _ _ _ _ _ (build x z) (link x z) (store x z)
      _ _ _ (store x z).1
  simp only [eq]
  exact h
end V2.Coupling.Seven

namespace V2.Coupling.Seven
open Fifteen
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

/-- Conditions on the input bytes, independent of the number of requests. -/
structure Inputs {K I : Type} (pay : K → I → Wire.PublicPayment) (args : K → I → Args) : Prop where
  valid : ∀ x j, Construction.ValidInput (args x j)
  fields_match : ∀ x j, Construction.Request.fields (args x j) = Construction.Request.inputs (pay x j)
  correct_tree : ∀ x j, Construction.Request.correctTree (pay x j)
  fingerprints : ∀ x j, (pay x j).fingerprints = ProverRefine2.pinnedFingerprints

theorem Inputs.base {K I : Type} {pay : K → I → Wire.PublicPayment} {args : K → I → Args}
    (h : Inputs pay args) : HonestInputPrecondition10 pay args 0 where
  valid := h.valid
  fields_match := h.fields_match
  correct_tree := h.correct_tree
  fingerprints := h.fingerprints
  budget := Nat.zero_le _

variable {K I V : Type} {n r : ℕ}
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (args : K → I → Args)
    (honest : Inputs pay args)

local notation "tr" => (fun x j => Construction.made (args x j) (honest.valid x j))
local notation "st" => (fun x j => Construction.published (args x j) (honest.valid x j))
local notation "families" => (fun x j => ClientProof.Round.madeBlockEquations
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j) D)
local notation "links" => (fun x j => ClientProof.Round.madeBlockLinks
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j))

variable (client : K → Wire.Client I V n r) (extra : K → Finset Bytes)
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
local notation "S" => walletTable e₀ R3.FieldOrder.layout D pay valid client extra
local notation "H" => Fourteen.Adaptive.oracle S (n := n)

variable (w : AspisV2Client.f5w24_prover.WorkerScratch24)
local notation "supply" => (fun (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) => Workspace.fresh w)

theorem client7
    (plans : ∀ x, MultiRho3.Randomness (S x) n →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (S x) n → Runtime.Callbacks I)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z)) :
    Close (keys.bind fun x => (coins (S x) n).bind fun z =>
      (Client.drive (H x z)
        (Runtime.execution (H x z) io mode (args x) (st x) (tr x) supply (plans x z) (cb x z))
        other (client x) z.2 []).map fun v => (x, v))
      (simulation e₀ keys pay client)
      (distance n r) := by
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
  have hcmp := Seven.drive e₀ keys D pay valid client extra rust lo hi other A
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
    alloc.shared_lo_1024 alloc.shared_lo_256

  have hz : Fourteen.Adaptive.mismatch keys e₀ R3.FieldOrder.layout lo hi S
      (fun x => requests (pay x) (Twelve.payment e₀ D pay valid x)) rust client = 0 := by
    unfold Fourteen.Adaptive.mismatch
    have fit (x : K) (z : MultiRho3.Randomness (S x) n)
        (good : sampled e₀ R3.FieldOrder.layout (H x z)
          (requests (pay x) (Twelve.payment e₀ D pay valid x)) (client x) z.2) :
        accurate e₀ R3.FieldOrder.layout (H x z)
          (requests (pay x) (Twelve.payment e₀ D pay valid x)) (rust x) lo hi (client x) z.2 :=
      Ordered.agree _ _ _ _ _ _ _ _ good
        (ordered_aligned_real_wallet D pay args honest.base lo hi w alloc x (H x z) (client x) z.2)
    simp [Honest.chance, avg, fun x z => not_and.mpr (fun hs => not_not.mpr (fit x z hs))]
  rw [hz, add_zero] at hcmp
  exact hcmp

#print axioms client7
end V2.Coupling.Seven
