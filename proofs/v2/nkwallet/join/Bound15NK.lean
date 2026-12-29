import nkwallet.join.Campaign15NK
import nkwallet.join.Decision15NK

noncomputable section
namespace V2.Coupling.NK.Fifteen
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {K I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (π : Equiv.Perm Observer.Expansion)
    [Fintype K] (keys : PMF K)
    (pay : K → I → Wire.PublicPayment)
    (req : K → I → Online.Request)
    (hpub : ∀ x j, (req x j).publicInput = (Wire.statement (pay x j)).bytes)
    (rows : K → I → Coupling.R3.Witness.Rows)
    (client : K → Wire.Client I V n r)
    (S : K → Finset Bytes)
    (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (other : Retry5.NK.Output → Wire.Result)
local notation "R" => req
local notation "H" => Fourteen.Adaptive.oracle S (n := n)
local notation "C" => (fun x => coins (S x) n)
local notation "T" => (fun x => mark (client x) True)

section Aligned
variable (h : MultiRho3.Hash) (q : I → Request) (u : I → InputPair)
local notation "B" => (fun j s => bundle h s e π (q j))

def aligned : {n k : ℕ} → Wire.Client I V n k → (Fin n → Digest) → Prop
  | _, _, .done _, _ => True
  | _, _, .ask key f, s => aligned (f (h key)) s
  | _, _, .pay j f, s =>
    let b := B j (s 0)
    (∀ i, R3.Stop12.live12 e b (R3.Stop12.log12 e (q j) b h) i →
       arithmetic h (u j).pub (u j).trace (s 0) lo hi e π (q j) i) ∧
    aligned (f (Fourteen.Adaptive.model e π h q j (s 0))) (Fin.tail s)

theorem agree {n k : ℕ} (t : Wire.Client I V n k) (s : Fin n → Digest)
    (good : sampled e π h q t s) (eq : aligned e π lo hi h q u t s) :
    accurate e π h q u lo hi t s := by
  induction t with
  | done => trivial
  | ask key f ih => exact ih _ _ good eq
  | pay j f ih =>
    rw [aligned] at eq
    rw [Fourteen.Adaptive.sampled] at good
    rw [accurate]
    exact ⟨good.1, (atRequest e π lo hi h (u j) (q j) (s 0)).mpr
      (decision _ _ _ _ _ _ _ _ _ eq.1), ih _ _ good.2 eq.2⟩

end Aligned

def discrepancy := avg keys fun x => Honest.chance (coins (S x) n) fun z =>
  sampled e π (H x z) (R x) (client x) z.2 ∧
    ¬aligned e π lo hi (H x z) (R x) (rust x) (client x) z.2

theorem estimate :
    Fourteen.Adaptive.mismatch keys e π lo hi S R rust client ≤
    discrepancy e π keys req client S rust lo hi := by
  unfold Fourteen.Adaptive.mismatch discrepancy
  apply Wire.meanMono
  intro x
  unfold Honest.chance
  apply Wire.meanMono
  intro z
  split
  · next bad =>
      exact le_of_eq (ite_eq_left ⟨bad.1, fun a => bad.2 (agree e π lo hi _ _ _ _ _ bad.1 a)⟩).symm
  · split <;> norm_num

theorem discrepancy_eq_zero
    (hArith : ∀ x z j s0 i,
      let Hx := H x z
      let b := bundle Hx s0 e π (R x j)
      R3.Stop12.live12 e b (R3.Stop12.log12 e (R x j) b Hx) i →
        arithmetic Hx (rust x j).pub (rust x j).trace s0 lo hi e π (R x j) i) :
    discrepancy e π keys req client S rust lo hi = 0 := by
  have hal : ∀ x z {n' k'} (t : Wire.Client I V n' k') (s : Fin n' → Digest),
      aligned e π lo hi (H x z) (R x) (rust x) t s := by
    intro x z n' k' t s
    induction t with
    | done => trivial
    | ask key f ih => exact ih _ _
    | pay j f ih =>
      unfold aligned
      exact ⟨fun i hlive => hArith x z j (s 0) i hlive, ih _ _⟩
  unfold discrepancy Honest.chance avg
  apply Finset.sum_eq_zero
  intro x _
  have hinner :
      (∑ z : MultiRho3.Randomness (S x) n,
        (coins (S x) n z).toReal *
          if sampled e π (H x z) (R x) (client x) z.2 ∧
              ¬aligned e π lo hi (H x z) (R x) (rust x) (client x) z.2
          then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    simp [hal x z (client x) z.2]
  simp only [mul_ite, mul_one, mul_zero] at hinner ⊢
  rw [hinner, mul_zero]

include hpub in
theorem comparison (a : ∀ x, MultiRho3.Randomness (S x) n → Client.Hooks I)
    (calls : ∀ x z, ∃ jobs ok,
      Client.built (a x z) (pay x) (rows x) (rust x) ∧
      Client.linked (H x z) (a x z) (rust x) lo hi jobs ∧
      Client.stored (H x z) (a x z) ok)
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (inc : ∀ x, Covers (S x)) (size : n = 2^20)
    (d : ℝ)
    (bound : Close (balanced e π keys S C R T) (simulation e keys pay T) d) :
    Close (keys.bind fun x => (coins (S x) n).bind fun z =>
      (Client.drive (H x z) (a x z) other (client x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (d + (1 / 2^211 + discrepancy e π keys req client S rust lo hi)) := by
  intro test
  exact (campaign e π keys pay req hpub rows client S rust lo hi other a calls large small inc size d bound test).trans
    (add_le_add_right (add_le_add_right (estimate e π keys req client S rust lo hi) _) _)

#print axioms agree
#print axioms estimate
#print axioms discrepancy_eq_zero
#print axioms comparison
end V2.Coupling.NK.Fifteen
