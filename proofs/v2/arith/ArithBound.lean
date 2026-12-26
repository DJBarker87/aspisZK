import ArithDecision
import OrderedBound15
import ArithPoolRollback

noncomputable section

namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover f5w24_prover
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling.Twelve V2.Coupling.Fourteen.Adaptive V2.Coupling.Fifteen
open V2.Coupling.Fifteen.Ordered V2.Coupling.R3 V2.MultiRho3
open aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] V2.Cost2.v2EquivF_comp MultiRho3.logOf Wire.Joint.realArith
  Wire.Attempted.coeffWitness V2.Helper3.rustActOf

/-- For every fixed key `x`, oracle `h`, and seed tuple `s`, the translated prover
agrees with the balanced model at every `.pay` node along `t`, discharging `Ordered.aligned`. -/
theorem aligned_exact {I V : Type} {n k : ℕ}
    (D : Geometry M F G)
    (pay : I → Wire.PublicPayment)
    (valid : ∀ j, ValidTrace (Payment.Pin3.relation (Wire.statement (pay j)).statement D))
    (rust : I → InputPair)
    (lo hi : SharedLoPoints)
    (alloc : HonestDeviceAllocations lo hi)
    (hfp : ∀ j, (pay j).fingerprints = pinnedFingerprints)
    (htrans : ∀ j, TransitionOK (rust j).pub)
    (hbuilt : ∀ j,
      (∃ v, (rust j).pub.encode_public_bytes = Result.ok (.Ok v) ∧
        ProverRefine2.bytes v.val = List.ofFn (Wire.statement (pay j)).bytes.bytes) ∧
      ∀ c, (Client.column (rust j) c).val.length = 1024 ∧
        ∀ r : Fin 1024, ∃ x, (Client.column (rust j) c).val[r.val]? = some x ∧
          x.val < 2147483647 ∧ (x.val : M) = (valid j).1 c (Payment.number.symm r))
    (h : MultiRho3.Hash)
    (t : Wire.Client I V n k) (s : Fin n → Digest) :
    Ordered.aligned e₀ lo hi h
      (requests pay (Twelve.payment e₀ D (fun _ : Unit => pay) (fun _ => valid) ()))
      rust t s := by
  induction t with
  | done v => trivial
  | ask key f ih => exact ih (h key) s
  | pay j f ih =>
    unfold Ordered.aligned
    refine ⟨fun i hlive12 => ?_, ih _ (Fin.tail s)⟩
    have hreq : requests pay (Twelve.payment e₀ D (fun _ : Unit => pay) (fun _ => valid) ()) j =
        ⟨(Wire.statement (pay j)).bytes,
          Wire.Joint.realArith e₀ (Wire.statement (pay j))
            (Wire.Attempted.coeffWitness (R3.Witness.logical (R3.Witness.clean (fun c r => (valid j).1 c (Payment.number.symm r)))))
            (V2.Helper3.rustActOf (Wire.statement (pay j)).statement
              (Wire.Attempted.coeffWitness (R3.Witness.logical (R3.Witness.clean (fun c r => (valid j).1 c (Payment.number.symm r))))))⟩ := by
      unfold requests Online.request Twelve.payment Twelve.rows; rfl
    rw [hreq] at hlive12 ⊢
    exact decision15_arithmetic_exact D (pay j) (hfp j) (valid j) (rust j)
      (htrans j) (hbuilt j).1 (hbuilt j).2 lo hi alloc h (s 0) i hlive12

/-- `Pr(E) = 0`: the arithmetic discrepancy term in `COUPLING15.md` (`Ordered.discrepancy`)
vanishes identically under `R3.FieldOrder.layout` given `HonestDeviceAllocations lo hi`
(the three heap-allocation contracts `FreshInsert`, `Box27`, and the 262,144-byte
`ReserveElemSize`-restricted `Reserve`, plus `SharedLoPoints.new`), `valid`,
`Client.built`, `TransitionOK`, and `pinnedFingerprints`. All 13 value-only Rust
standard-library contracts are discharged by `ArithStdLib.lean`. -/
theorem discrepancy_eq_zero {K I V : Type} {r : ℕ}
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (valid : ∀ x j, ValidTrace (Payment.Pin3.relation (Wire.statement (pay x j)).statement D))
    (client : K → Wire.Client I V nMax r) (extra : K → Finset Bytes)
    (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (alloc : HonestDeviceAllocations lo hi)
    (hbuilt : ∀ x, MultiRho3.Randomness (table e₀ R3.FieldOrder.layout D pay valid client extra x) nMax →
      ∃ a : Client.Hooks I, Client.built a (pay x) (Twelve.rows D pay valid x) (rust x))
    (hfp : ∀ x j, (pay x j).fingerprints = pinnedFingerprints)
    (htrans : ∀ x j, TransitionOK (rust x j).pub) :
    Ordered.discrepancy e₀ keys D pay valid client extra rust lo hi = 0 := by
  unfold Ordered.discrepancy
  have hzero : ∀ x, Honest.chance (coins (table e₀ R3.FieldOrder.layout D pay valid client extra x) nMax)
      (fun z => sampled e₀ R3.FieldOrder.layout
          (Fourteen.Adaptive.oracle (table e₀ R3.FieldOrder.layout D pay valid client extra) x z)
          (requests (pay x) (Twelve.payment e₀ D pay valid x)) (client x) z.2 ∧
        ¬ Ordered.aligned e₀ lo hi
          (Fourteen.Adaptive.oracle (table e₀ R3.FieldOrder.layout D pay valid client extra) x z)
          (requests (pay x) (Twelve.payment e₀ D pay valid x)) (rust x) (client x) z.2) = 0 := by
    intro x
    have hal : ∀ z, Ordered.aligned e₀ lo hi
        (Fourteen.Adaptive.oracle (table e₀ R3.FieldOrder.layout D pay valid client extra) x z)
        (requests (pay x) (Twelve.payment e₀ D pay valid x)) (rust x) (client x) z.2 := fun z => by
      obtain ⟨a, hb⟩ := hbuilt x z
      exact aligned_exact D (pay x) (valid x) (rust x) lo hi alloc (hfp x) (htrans x)
        (fun j => ⟨(hb j).2.1, (hb j).2.2⟩) _ (client x) z.2
    simp [Honest.chance, avg, hal]
  simp [hzero, avg]

/-- Restated `Bound15.comparison` under `R3.FieldOrder.layout` with `Pr(E) = 0`:
total-variation distance between the translated seeded prover driven by `Client.drive`
and the balanced public simulator is bounded by `620901 / 10^45 + 1 / 2^211`
(`-log2(620901 / 10^45 + 2^-211) = 130.2427605402452` bits). -/
theorem comparison_zero {K I V : Type} {r : ℕ}
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (valid : ∀ x j, ValidTrace (Payment.Pin3.relation (Wire.statement (pay x j)).statement D))
    (client : K → Wire.Client I V nMax r) (extra : K → Finset Bytes)
    (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result)
    (alloc : HonestDeviceAllocations lo hi)
    (a : ∀ x, MultiRho3.Randomness (table e₀ R3.FieldOrder.layout D pay valid client extra x) nMax → Client.Hooks I)
    (calls : ∀ x z, ∃ jobs ok,
      Client.built (a x z) (pay x) (Twelve.rows D pay valid x) (rust x) ∧
      Client.linked (Fourteen.Adaptive.oracle (table e₀ R3.FieldOrder.layout D pay valid client extra) x z)
        (a x z) (rust x) lo hi jobs ∧
      Client.stored (Fourteen.Adaptive.oracle (table e₀ R3.FieldOrder.layout D pay valid client extra) x z)
        (a x z) ok)
    (hfp : ∀ x j, (pay x j).fingerprints = pinnedFingerprints)
    (htrans : ∀ x j, TransitionOK (rust x j).pub)
    (budget : r ≤ rMax) :
    Close (keys.bind fun x =>
      (coins (table e₀ R3.FieldOrder.layout D pay valid client extra x) nMax).bind fun z =>
        (Client.drive (Fourteen.Adaptive.oracle (table e₀ R3.FieldOrder.layout D pay valid client extra) x z)
          (a x z) other (client x) z.2 []).map fun v => (x, v))
      (simulation e₀ keys pay client)
      (620901 / 10 ^ 45 + 1 / 2 ^ 211) := by
  have hcmp := Ordered.comparison e₀ keys D pay valid client extra rust lo hi other a calls
    alloc.shared_lo_1024 alloc.shared_lo_256 budget
  have hzero := discrepancy_eq_zero keys D pay valid client extra rust lo hi alloc
    (fun x z => let ⟨_, _, hb, _, _⟩ := calls x z; ⟨a x z, hb⟩) hfp htrans
  rw [hzero, add_zero] at hcmp
  exact hcmp

#print axioms aligned_exact
#print axioms discrepancy_eq_zero
#print axioms comparison_zero
#print axioms V2.Coupling.Fifteen.Pool.Arith.actualHistory_replay

end V2.Coupling.Fifteen.Arith
