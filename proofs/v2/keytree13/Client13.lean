import Order13
import Adaptive13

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
set_option linter.concreteInstances false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual
  V2.Cost2.v2EquivF_comp

private def stmtOf13 (p : Wire.PublicPayment) := (Wire.statement p).statement

open V2.KeysProof.R13
open V2.KeysProof.R13.Split
open V2.KeysProof (B32)

section Client13
variable {R Dg I V : Type} {r : ℕ}
    [Fintype R] (keys : PMF (B32 × R)) (D : Geometry M F G)
    (pay : (B32 × R) → I → Wire.PublicPayment)
    (args : (B32 × R) → I → Args)
    (honest : ClientProof.HonestInputPrecondition10 pay args r)

local notation "tr" => (fun x j => Construction.made (args x j) (honest.valid x j))
local notation "st" => (fun x j => Construction.published (args x j) (honest.valid x j))
local notation "families" => (fun x j => ClientProof.Round.madeBlockEquations
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j) D)
local notation "links" => (fun x j => ClientProof.Round.madeBlockLinks
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j))

variable (hash : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Dg) (own : Dg → Dg) (encodeSalt : Dg → V2.KeysProof.Bytes)
    (program : R → Script Dg I (Report V) nMax r) (extra : (B32 × R) → Finset Bytes)
    (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)

local notation "client" => (fun x : B32 × R =>
  V2.KeysProof.R13.compile (translated hash dk own encodeSalt (Prod.fst x)) (program (Prod.snd x)))
local notation "idealClient" => (fun x : B32 × R =>
  V2.KeysProof.R13.compile (model hash dk own encodeSalt (Prod.fst x)) (program (Prod.snd x)))
local notation "lanes" => (fun x j => Construction.allFamilies _ (honest.valid x j) _
  (honest.fields_match x j) D (Construction.Auxiliary.families _ (honest.valid x j) _
  (honest.fields_match x j) D (families x j)))
local notation "pairs" => (fun x j => Construction.includeBalance (stmtOf13 (pay x j)) _
  (honest.valid x j) (Construction.Auxiliary.links _ _ (honest.valid x j) (links x j)))
local notation "relation" => (fun x j => Construction.validTrace (stmtOf13 (pay x j))
  D (args x j) (honest.valid x j) (lanes x j) (pairs x j))
local notation "valid" => (fun x => Runtime.witness (tr x) D (pay x) (relation x))
local notation "S" => table e₀ R3.FieldOrder.layout D pay valid client extra
local notation "H" => Fourteen.Adaptive.oracle S (n := nMax)

variable (w : AspisV2Client.f5w24_prover.WorkerScratch24)
local notation "supply" => (fun (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) => Workspace.fresh w)

local notation "observe13" => (fun z : (B32 × R) × Report V => disclosure hash (Prod.fst (Prod.fst z), Prod.snd z))

theorem client13
    (plans : ∀ x, MultiRho3.Randomness (S x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (S x) nMax → Runtime.Callbacks I)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z)) :
    Close (((keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z)
        (Runtime.execution (H x z) io mode (args x) (st x) (tr x) supply (plans x z) (cb x z))
        other (client x) z.2 []).map fun v => (x, v))).map observe13)
      ((simulation e₀ keys pay idealClient).map observe13)
      (620901 / 10 ^ 45 + 1 / 2 ^ 211) := by
  have clients : client = idealClient := by
    funext x
    exact adaptive hash dk own encodeSalt x.1 (program x.2)
  have h := clientTen keys D pay args honest client extra lo hi other io mode w plans cb alloc published
  rw [← clients]
  intro k
  rw [PMF.bind_map, PMF.bind_map]
  exact h (k ∘ observe13)

open V2.KeysProof (Out AdvLe Cls HkdfPrf TreeClosure branches spendRoot tag24 tagKey
  prkS iTag epsTree realLaw idealLaw tree_indist advLe_of_close epsTree_op)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι → V2.KeysProof.Bytes)
    (coinsR : PMF R) (publicPay : Out ι → R → I → Wire.PublicPayment)
    {W : Cls} {t : Nat} {c : Fin 7 → Nat}

abbrev Observation13 (V : Type) := V × (Nat × Nat × Nat) × List (Fin 24 → Fin 256)

def simulated13 (z : Out ι) : PMF (Observation13 V) :=
  coinsR.bind fun a =>
    (Fourteen.Adaptive.ideal e₀ (publicPay z a)
      (V2.KeysProof.R13.compile (Order.reply dk own encodeSalt l z) (program a)) start).map
      fun v => (v.output, Split.observe v.parts v.outcomes,
        v.inputs.map (tag24 hash (Order.lookup l z iTag)))

local notation "sim13" => simulated13 hash dk own encodeSalt program l coinsR publicPay

/-- This experiment replaces the table of derived seeds, the viewing material and
the tag key. Repeated requests read the same entry on both sides. -/
theorem wallet13
    (plans : ∀ x, MultiRho3.Randomness (S x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (S x) nMax → Runtime.Callbacks I)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z))
    (master : keys = (V2.ZK.uniformOfFintype B32).bind fun m => coinsR.map fun a => (m,a))
    (payments : ∀ m a, pay (m,a) = publicPay (V2.KeysProof.branches hash l (spendRoot hash m)) a)
    (tag : ∃ j, l j = iTag) (labels : ∀ a, Order.covered encodeSalt l (program a))
    (hk : HkdfPrf W hash) (inj : Function.Injective l) (cl : TreeClosure hash l W t c)
    (tests : Set (Observation13 V → PMF Bool))
    (paid : ∀ k ∈ tests, (fun z => (sim13 z).bind k) ∈ W t (Out ι)) :
    AdvLe tests (((keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z)
        (Runtime.execution (H x z) io mode (args x) (st x) (tr x) supply (plans x z) (cb x z))
        other (client x) z.2 []).map fun v => (x, v))).map observe13)
      ((idealLaw (ι := ι)).bind sim13)
      (620901 / 10 ^ 45 + 1 / 2 ^ 211 + epsTree t c (Fintype.card ι)) := by
  have h := client13 keys D pay args honest hash dk own encodeSalt program extra lo hi other io mode
    w plans cb alloc published
  refine (advLe_of_close tests h).trans ?_
  have eq : (simulation e₀ keys pay idealClient).map observe13 =
      (realLaw hash l).bind sim13 := by
    rw [simulation, master, realLaw, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext m
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext a
    have step := Order.order hash dk own encodeSalt l m (program a) (labels a)
    rw [V2.KeysProof.R13.adaptive] at step
    simp only [PMF.map_comp, Function.comp_def, payments, step, disclosure,
      Order.read hash l m iTag tag, tagKey]
  rw [eq]
  exact AdvLe.bind sim13 paid (tree_indist hash l hk inj cl)

theorem walletWork (cost : Fin 7 → Nat) (hc : ∀ i, cost i ≤ 2^40) :
    2^156 * (620901 / 10^45 + 1 / 2^211 + epsTree (2^96) cost (2^21+1)) < 2^96 := by
  have h := epsTree_op cost hc
  norm_num at h ⊢
  linarith

theorem decimal13 :
    ((620901 / 10 ^ 45 + 1 / 2 ^ 211 : ℝ) * 2 ^ 130) ^ 25 * 64 < 1 := by
  norm_num

#print axioms client13
#print axioms decimal13
#print axioms wallet13
#print axioms walletWork
end Client13
end V2.Coupling.Fifteen
