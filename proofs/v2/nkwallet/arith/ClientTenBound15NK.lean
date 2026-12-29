import nkwallet.arith.OrderedBound15NK
import nkwallet.arith.ProverLeafNK

/-!
# V2-PIN-8 Real Wallet Ordered Privacy Bound (`ClientTenBound15NK`)

Ports `clientproof10/ClientTenBound15.lean` onto `OrderedBound15NK`, `AspisV2ProverPin8`
(`4c82b27d`), and the NKSPLIT privacy ceiling `V2Model.NK.Privacy.D_NK`:

1. `ordered_aligned_real_wallet_nk`: proves `Ordered.alignedNK` unconditionally by induction
   on any `Wire.Client I V n k` tree from a per-attempt arithmetic agreement theorem
   (`hArith : ∀ x j h s0 i, M.live12NK h s0 (M.reqNK x j) i → J.arithmeticNK ...`).
2. `ordered_discrepancy_eq_zero_nk`: deduces `Ordered.discrepancyNK = 0` unconditionally.
3. `clientTenNK`: eliminates the discrepancy term from `Ordered.comparisonNK`, yielding
   `Close realDriver (M.simulationNK keys client) (D_NK nMax r + seedCollisionLossNK)`.
4. `clientTenNK_single`: specializes to a single payment (`nMax = 1`, `r ≤ 1369`) via
   `V2Model.NK.Privacy.privacy_single_nk`, obtaining
   `Close realDriver (M.simulationNK keys client) (620901 / 10 ^ 45 + 1 / 2 ^ 211)`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open PMF Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.MultiRho3 V2.Coupling V2.Coupling.Twelve V2.Coupling.Fourteen V2.Coupling.Fourteen.Adaptive
open V2.Coupling.R3 V2.Coupling.Fifteen
open V2Model.NK V2Model.NK.Privacy
open V2.NKWallet.Arith.Ordered
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

section ClientTenNK

variable {I V K : Type} [Fintype K] {r : ℕ}
  (M : MaskInterfaceNK I V K r) (J : JoinInterfaceNK M)

/-- Unconditional deterministic attempt alignment (`Ordered.alignedNK`) under
`R3.FieldOrder.layout` for any split-key client tree `t : Wire.Client I V n k`,
given per-payment arithmetic agreement `hArith`. -/
theorem ordered_aligned_real_wallet_nk
    (lo hi : SharedLoPoints) (rust : K → I → J.InputPairNK)
    (hArith : ∀ (x : K) (j : I) (h : MultiRho3.Hash) (s0 : Digest) (i : Fin 8),
      M.live12NK h s0 (M.reqNK x j) i →
      J.arithmeticNK h (rust x j) s0 lo hi (M.reqNK x j) i)
    {n k : ℕ} (x : K) (h : MultiRho3.Hash) (t : Wire.Client I V n k) (s : Fin n → Digest) :
    alignedNK M J lo hi h (M.reqNK x) (rust x) t s := by
  induction t with
  | done _ => trivial
  | ask key f ih => exact ih (h key) s
  | pay j f ih =>
    unfold alignedNK
    exact ⟨fun i hlive => hArith x j h (s 0) i hlive, ih _ (Fin.tail s)⟩

/-- `Ordered.discrepancyNK = 0` unconditionally for the V2-PIN-8 split-key wallet under
`R3.FieldOrder.layout`, with zero remaining alignment hypotheses. -/
theorem ordered_discrepancy_eq_zero_nk
    (keys : PMF K) (lo hi : SharedLoPoints)
    (rust : K → I → J.InputPairNK) (client : K → Wire.Client I V nMax r)
    (hArith : ∀ (x : K) (j : I) (h : MultiRho3.Hash) (s0 : Digest) (i : Fin 8),
      M.live12NK h s0 (M.reqNK x j) i →
      J.arithmeticNK h (rust x j) s0 lo hi (M.reqNK x j) i) :
    discrepancyNK M J keys lo hi rust client = 0 :=
  discrepancyNK_eq_zero_of_aligned M J keys lo hi rust client fun x z =>
    ordered_aligned_real_wallet_nk M J lo hi rust hArith x
      (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (client x) z.2

/-- Complete V2-PIN-8 client-to-model comparison theorem (`clientTenNK`) under
`R3.FieldOrder.layout` with `discrepancyNK = 0` proved unconditionally and allocation
success passed as the named premise `HonestDeviceAllocationsProverNK lo hi`. -/
theorem clientTenNK
    (keys : PMF K) (rust : K → I → J.InputPairNK) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result) (client : K → Wire.Client I V nMax r)
    (a : ∀ x, MultiRho3.Randomness (M.tableNK x) nMax → J.HooksNK)
    (hbound : J.ClientBoundaryNK rust lo hi a)
    (halloc : HonestDeviceAllocationsProverNK lo hi)
    (budget : r ≤ rMax)
    (hArith : ∀ (x : K) (j : I) (h : MultiRho3.Hash) (s0 : Digest) (i : Fin 8),
      M.live12NK h s0 (M.reqNK x j) i →
      J.arithmeticNK h (rust x j) s0 lo hi (M.reqNK x j) i) :
    Close
      (keys.bind fun x => (coins (M.tableNK x) nMax).bind fun z =>
        (J.driveNK (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (a x z) other (client x) z.2 []).map
          fun v => (x, v))
      (M.simulationNK keys client)
      (D_NK nMax r + seedCollisionLossNK) := by
  have hlarge : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo) := by
    rw [eq_f5w24_prover_SharedLoPoints_new]
    exact halloc.shared_lo_1024
  have hsmall : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi) := by
    rw [eq_f5w24_prover_SharedLoPoints_new]
    exact halloc.shared_lo_256
  exact comparisonNK_zero M J keys rust lo hi other client a hbound hlarge hsmall budget fun x z =>
    ordered_aligned_real_wallet_nk M J lo hi rust hArith x
      (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (client x) z.2

/-- Explicit numeric ceiling specialization of `clientTenNK`: for `nMax = 1` and `r ≤ 1369`,
`D_NK 1 r + seedCollisionLossNK ≤ 620901 / 10 ^ 45 + 1 / 2 ^ 211`. -/
theorem clientTenNK_le_ceiling
    (keys : PMF K) (rust : K → I → J.InputPairNK) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result) (client : K → Wire.Client I V nMax r)
    (a : ∀ x, MultiRho3.Randomness (M.tableNK x) nMax → J.HooksNK)
    (hbound : J.ClientBoundaryNK rust lo hi a)
    (halloc : HonestDeviceAllocationsProverNK lo hi)
    (budget : r ≤ rMax)
    (hArith : ∀ (x : K) (j : I) (h : MultiRho3.Hash) (s0 : Digest) (i : Fin 8),
      M.live12NK h s0 (M.reqNK x j) i →
      J.arithmeticNK h (rust x j) s0 lo hi (M.reqNK x j) i)
    (hn1 : nMax = 1) (hr1369 : r ≤ 1369) :
    Close
      (keys.bind fun x => (coins (M.tableNK x) nMax).bind fun z =>
        (J.driveNK (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (a x z) other (client x) z.2 []).map
          fun v => (x, v))
      (M.simulationNK keys client)
      (620901 / 10 ^ 45 + 1 / 2 ^ 211) := by
  have hbase := clientTenNK M J keys rust lo hi other client a hbound halloc budget hArith
  intro test
  refine (hbase test).trans ?_
  rw [hn1]
  have hd := privacy_single_nk hr1369
  unfold privacyLimitWithSeedNK privacyLimitNK seedCollisionLossNK at hd
  exact hd

end ClientTenNK

#print axioms ordered_aligned_real_wallet_nk
#print axioms ordered_discrepancy_eq_zero_nk
#print axioms clientTenNK
#print axioms clientTenNK_le_ceiling

end V2.NKWallet.Arith
