import P13.Client
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000

theorem larger (S : Finset Bytes) (h : Store) (o : Outcome) (past : coversStore S h) :
    coversStore (S ∪ disclosed o) (publish h o) ∧ (S ∪ disclosed o).card ≤ S.card + 2^27 := by
  constructor
  · intro k no
    rw [Finset.mem_union,not_or] at no
    exact emptyAt h _ k (past _ no.1) no.2
  · have bd : Fintype.card Event ≤ 2^27 := by
      rw [Fintype.card_congr order,Fintype.card_fin,count.1]
      decide
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans (Finset.card_univ.le.trans bd)) _)

variable (R : Bucket → Finset Bytes) (e : Fin orderF ≃ F) (a : Online.Input) (w : Witness a)
local notation "fee" => fun b => extra (R b) e (fun _ : Unit => a) (renderPayment e) (fun _ => w)
local notation "exec" => instantiate (fun _ : Unit => a) (fun _ => w)
local notation "μ" => uniformOfFintype AllWords
attribute [local irreducible] report risk visited
theorem tailCost (b : Bucket) (r : ℕ) (f : Fin r → Bytes) (h : Store) :
    (fee) b (client (batchQueries r f)) h = 0 := by
  induction r generalizing h with
  | zero => simp only [batchQueries,client,extra]
  | succ r ih =>
    simp only [batchQueries,client,extra,ih,constantMean]

theorem accumulated (n : ℕ) (h : Store) (S : Finset Bytes) (past : coversStore S h)
    (cap : S.card + n*2^27 ≤ 2^50) (mem : ∀ d, blank d ∈ R (bucket d)) :
    (n : ℝ)*707054 ≤ ∑ b, (fee) b (client (fixedClient n b)) h := by
  induction n generalizing S h with
  | zero =>
    simp only [fixedClient,repeatPay,tailCost,Nat.cast_zero,zero_mul,Finset.sum_const_zero]
    exact le_rfl
  | succ n ih =>
    let t := fun b => client (fixedClient n b)
    let g := fun b x => (fee) b (t b) (publish h (report e (renderPayment e a) w x))
    have now := paymentCost R e w (fun b _ => exec (t b)) h S (by omega) past mem
      (fun d _ => (completeQueries e a w n d).2)
    have later : (n : ℝ)*707054 ≤ ∑ b, avg μ (g b) := by
      rw [sumMean]
      apply le_trans (constantMean μ ((n : ℝ)*707054)).symm.le
      apply meanMono
      intro x
      obtain ⟨cov,sz⟩ := larger S h (report e (renderPayment e a) w x) past
      exact ih _ _ cov (by omega)
    have step (b : Bucket) :
        (fee) b (client (fixedClient (n+1) b)) h =
        risk (R b) e w (renderPayment e a) (fun _ => exec (t b)) h + avg μ (g b) := by
      simp only [fixedClient,repeatPay,client,extra]
      rfl
    simp only [step,Finset.sum_add_distrib,Nat.cast_succ,add_mul,one_mul]
    exact (add_comm ..).le.trans (add_le_add now later)

variable (p : PublicPayment) (u : Witness (statement p))
def bill (n : ℕ) (b : Bucket) :=
  exposureCost e (fun _ : Unit => p) (fun _ => u) (fixedClient n b)

attribute [local irreducible] fixedClient gather
theorem obstruction (n : ℕ) (cap : n ≤ 2^23) :
    ∃ b, (n : ℝ) * 707054 / 2^160 ≤ bill e p u n b := by
  let D := fun b => domain e (fun _ : Unit => p) (fun _ => u) (fixedClient n b)
  have mem (d : Digest) : blank d ∈ D (bucket d) :=
    Finset.mem_union_left _ (completeQueries e (statement p) u n d).1
  have total : (n : ℝ)*707054 ≤ ∑ b, bill e p u n b :=
    accumulated D e (statement p) u n start ∅ (fun _ _ => rfl) (by rw [Finset.card_empty]; omega) mem
  have l : (∑ _ : Bucket, (n : ℝ) * 707054 / 2^160) = (n : ℝ) * 707054 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  obtain ⟨b,_,hb⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (l.le.trans total)
  exact ⟨b,hb⟩
#print axioms larger
#print axioms tailCost
#print axioms accumulated
#print axioms obstruction
end V2.ZK.Campaign.Seeded.Online.Wire
