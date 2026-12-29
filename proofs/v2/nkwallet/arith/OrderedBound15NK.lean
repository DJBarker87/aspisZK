import nkwallet.arith.ArithInterfaceNK

/-!
# V2-PIN-8 Ordered Campaign Alignment and Discrepancy Bound (`OrderedBound15NK`)

Ports `OrderedCampaign15` and `OrderedBound15` (`coupling15/Campaign15.lean` and
`coupling15/Bound15.lean` under `R3.FieldOrder.layout`) to the V2-PIN-8 split-key
prover (`AspisV2ProverPin8`, raw SHA-256 `4c82b27d`) and NKSPLIT privacy bound
(`V2Model.NK.Privacy.D_NK`):

1. `alignedNK`: recursive client-tree alignment predicate requiring `J.arithmeticNK`
   on every live attempt `i : Fin 8` (`M.live12NK`).
2. `agreeNK`: `M.sampledNK ∧ alignedNK → J.accurateNK`.
3. `discrepancyNK` and `estimateNK`: `J.mismatchNK ≤ discrepancyNK`.
4. `comparisonNK`: bounds the real translated PIN-8 wallet driver against `M.simulationNK`
   by `D_NK nMax r + (seedCollisionLossNK + discrepancyNK)`.
-/

noncomputable section
namespace V2.NKWallet.Arith.Ordered

open PMF Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.MultiRho3 V2.Coupling V2.Coupling.Twelve V2.Coupling.Fourteen V2.Coupling.Fourteen.Adaptive
open V2.Coupling.R3 V2.Coupling.Fifteen
open V2Model.NK V2Model.NK.Privacy
open AspisV2Prover.f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

section OrderedNK

variable {I V K : Type} [Fintype K] {r : ℕ}
  (M : MaskInterfaceNK I V K r) (J : JoinInterfaceNK M)

/-- Recursive deterministic alignment predicate over a `Wire.Client` tree under `R3.FieldOrder.layout`
for the V2-PIN-8 prover: every live attempt `i : Fin 8` at every payment node satisfies `J.arithmeticNK`. -/
def alignedNK (lo hi : SharedLoPoints) (h : MultiRho3.Hash)
    (q : I → Online.Request) (u : I → J.InputPairNK) :
    {n k : ℕ} → Wire.Client I V n k → (Fin n → Digest) → Prop
  | _, _, .done _, _ => True
  | _, _, .ask key f, s => alignedNK lo hi h q u (f (h key)) s
  | _, _, .pay j f, s =>
    (∀ i : Fin 8, M.live12NK h (s 0) (q j) i → J.arithmeticNK h (u j) (s 0) lo hi (q j) i) ∧
    alignedNK lo hi h q u (f (M.modelOutNK h q j (s 0))) (Fin.tail s)

/-- Whenever the adaptive sample is good (`M.sampledNK`) and deterministic alignment holds
(`alignedNK`), the client execution is accurate (`J.accurateNK`). -/
theorem agreeNK (lo hi : SharedLoPoints) (h : MultiRho3.Hash)
    (q : I → Online.Request) (u : I → J.InputPairNK)
    {n k : ℕ} (t : Wire.Client I V n k) (s : Fin n → Digest)
    (good : M.sampledNK h q t s) (eq : alignedNK M J lo hi h q u t s) :
    J.accurateNK h q u lo hi t s := by
  induction t with
  | done v => exact J.accurateNK_done h q u lo hi v s
  | ask key f ih =>
    exact J.accurateNK_ask h q u lo hi key f s
      (ih (h key) s (M.sampledNK_ask h q key f s good) eq)
  | pay j f ih =>
    rw [alignedNK] at eq
    exact J.accurateNK_pay h q u lo hi j f s good
      (J.decision_stagesNK h (u j) (s 0) lo hi (q j) eq.1)
      (ih _ (Fin.tail s) (M.sampledNK_pay h q j f s good) eq.2)

/-- Discrepancy probability under `R3.FieldOrder.layout` for V2-PIN-8: probability that the
adaptive sample is good (`M.sampledNK`) yet deterministic alignment (`alignedNK`) fails. -/
def discrepancyNK (keys : PMF K) (lo hi : SharedLoPoints)
    (rust : K → I → J.InputPairNK) (client : K → Wire.Client I V nMax r) : ℝ :=
  avg keys fun x => Honest.chance (coins (M.tableNK x) nMax) fun z =>
    let H := Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z
    M.sampledNK H (M.reqNK x) (client x) z.2 ∧
      ¬ alignedNK M J lo hi H (M.reqNK x) (rust x) (client x) z.2

/-- `J.mismatchNK` is bounded above by `discrepancyNK`. -/
theorem estimateNK (keys : PMF K) (lo hi : SharedLoPoints)
    (rust : K → I → J.InputPairNK) (client : K → Wire.Client I V nMax r) :
    J.mismatchNK keys lo hi rust client ≤ discrepancyNK M J keys lo hi rust client := by
  refine (J.mismatchNK_le keys lo hi rust client).trans ?_
  unfold discrepancyNK
  apply Wire.meanMono
  intro x
  unfold Honest.chance
  apply Wire.meanMono
  intro z
  split
  · next bad =>
      have hbad : M.sampledNK (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (M.reqNK x) (client x) z.2 ∧
          ¬ alignedNK M J lo hi (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z)
              (M.reqNK x) (rust x) (client x) z.2 :=
        ⟨bad.1, fun ha => bad.2 (agreeNK M J lo hi _ _ _ (client x) z.2 bad.1 ha)⟩
      exact le_of_eq (ite_eq_left hbad).symm
  · split <;> norm_num

/-- Complete V2-PIN-8 ordered campaign comparison theorem under `R3.FieldOrder.layout`:
bounds the translated PIN-8 wallet driver against `M.simulationNK` by
`D_NK nMax r + (seedCollisionLossNK + discrepancyNK)`. -/
theorem comparisonNK (keys : PMF K) (rust : K → I → J.InputPairNK) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result) (client : K → Wire.Client I V nMax r)
    (a : ∀ x, MultiRho3.Randomness (M.tableNK x) nMax → J.HooksNK)
    (hbound : J.ClientBoundaryNK rust lo hi a)
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax) :
    Close
      (keys.bind fun x => (coins (M.tableNK x) nMax).bind fun z =>
        (J.driveNK (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (a x z) other (client x) z.2 []).map
          fun v => (x, v))
      (M.simulationNK keys client)
      (D_NK nMax r + (seedCollisionLossNK + discrepancyNK M J keys lo hi rust client)) := by
  intro test
  have hcamp := J.campaignNK keys rust lo hi other client a hbound large small budget test
  have hest := estimateNK M J keys lo hi rust client
  linarith

/-- When `alignedNK` holds unconditionally for every key `x`, oracle `h`, client tree `t`,
and seed tuple `s`, the discrepancy vanishes (`discrepancyNK = 0`). -/
theorem discrepancyNK_eq_zero_of_aligned (keys : PMF K) (lo hi : SharedLoPoints)
    (rust : K → I → J.InputPairNK) (client : K → Wire.Client I V nMax r)
    (haligned : ∀ x z,
      alignedNK M J lo hi (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z)
        (M.reqNK x) (rust x) (client x) z.2) :
    discrepancyNK M J keys lo hi rust client = 0 := by
  unfold discrepancyNK
  have hzero : ∀ x, Honest.chance (coins (M.tableNK x) nMax) (fun z =>
      let H := Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z
      M.sampledNK H (M.reqNK x) (client x) z.2 ∧
        ¬ alignedNK M J lo hi H (M.reqNK x) (rust x) (client x) z.2) = 0 := by
    intro x
    simp [Honest.chance, avg, haligned x]
  simp [hzero, avg]

/-- Zero-discrepancy comparison corollary: unconditional `alignedNK` eliminates `discrepancyNK`
and yields `Close real (M.simulationNK keys client) (D_NK nMax r + seedCollisionLossNK)`. -/
theorem comparisonNK_zero (keys : PMF K) (rust : K → I → J.InputPairNK) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result) (client : K → Wire.Client I V nMax r)
    (a : ∀ x, MultiRho3.Randomness (M.tableNK x) nMax → J.HooksNK)
    (hbound : J.ClientBoundaryNK rust lo hi a)
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax)
    (haligned : ∀ x z,
      alignedNK M J lo hi (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z)
        (M.reqNK x) (rust x) (client x) z.2) :
    Close
      (keys.bind fun x => (coins (M.tableNK x) nMax).bind fun z =>
        (J.driveNK (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (a x z) other (client x) z.2 []).map
          fun v => (x, v))
      (M.simulationNK keys client)
      (D_NK nMax r + seedCollisionLossNK) := by
  have hcmp := comparisonNK M J keys rust lo hi other client a hbound large small budget
  rw [discrepancyNK_eq_zero_of_aligned M J keys lo hi rust client haligned, add_zero] at hcmp
  exact hcmp

end OrderedNK

#print axioms agreeNK
#print axioms estimateNK
#print axioms comparisonNK
#print axioms discrepancyNK_eq_zero_of_aligned
#print axioms comparisonNK_zero

end V2.NKWallet.Arith.Ordered
