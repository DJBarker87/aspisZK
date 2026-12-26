import P13.Limit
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

theorem nonnegative {A : Type} [Fintype A] (p : PMF A) {f : A → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ avg p f :=
  (constantMean p 0).symm.le.trans (meanMono p h)

variable (R : Bucket → Finset Bytes) (e : Fin orderF ≃ F) (a : Online.Input) (w : Witness a)
local notation "fee" => fun b => extra (R b) e (fun _ : Unit => a) (renderPayment e) (fun _ => w)
local notation "exec" => instantiate (fun _ : Unit => a) (fun _ => w)
local notation "μ" => uniformOfFintype AllWords
attribute [local irreducible] report risk visited
theorem remaining (n : ℕ) (h : Store) (b : Bucket) :
    0 ≤ (fee) b (client (fixedClient n b)) h := by
  induction n generalizing h with
  | zero =>
    unfold fixedClient
    rw [repeatPay,tailCost]
  | succ n ih =>
    simp only [fixedClient,repeatPay,client,extra]
    apply add_nonneg
    · unfold risk
      apply nonnegative
      intro x
      apply nonnegative
      intro y
      split <;> norm_num
    exact nonnegative μ fun _ => ih _

theorem prefixCost (m n : ℕ) (h : Store) (S : Finset Bytes) (past : coversStore S h)
    (cap : S.card + n*2^27 ≤ 2^50) (mem : ∀ d, blank d ∈ R (bucket d)) :
    (n : ℝ)*707054 ≤ ∑ b, (fee) b (client (fixedClient (m+n) b)) h := by
  induction n generalizing S h with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact Finset.sum_nonneg (fun b _ => remaining R e a w m h b)
  | succ n ih =>
    let t := fun b => client (fixedClient (m+n) b)
    let g := fun b x => (fee) b (t b) (publish h (report e (renderPayment e a) w x))
    have now := paymentCost R e w (fun b _ => exec (t b)) h S (by omega) past mem
      (fun d _ => (completeQueries e a w (m+n) d).2)
    have later : (n : ℝ)*707054 ≤ ∑ b, avg μ (g b) := by
      rw [sumMean]
      apply le_trans (constantMean μ ((n : ℝ)*707054)).symm.le
      apply meanMono
      intro x
      obtain ⟨cov,sz⟩ := larger S h (report e (renderPayment e a) w x) past
      exact ih _ _ cov (by omega)
    have step (b : Bucket) :
        (fee) b (client (fixedClient (m+(n+1)) b)) h =
        risk (R b) e w (renderPayment e a) (fun _ => exec (t b)) h + avg μ (g b) := by
      simp only [fixedClient,repeatPay,client,extra]
      rfl
    simp only [step,Finset.sum_add_distrib,Nat.cast_succ,add_mul,one_mul]
    exact (add_comm ..).le.trans (add_le_add now later)

variable (p : PublicPayment) (u : Witness (statement p))

attribute [local irreducible] fixedClient gather
theorem prefixObstruction (m n : ℕ) (cap : n ≤ 2^23) :
    ∃ b, (n : ℝ) * 707054 / 2^160 ≤ bill e p u (m+n) b := by
  let D := fun b => domain e (fun _ : Unit => p) (fun _ => u) (fixedClient (m+n) b)
  have mem (d : Digest) : blank d ∈ D (bucket d) :=
    Finset.mem_union_left _ (completeQueries e (statement p) u (m+n) d).1
  have total : (n : ℝ)*707054 ≤ ∑ b, bill e p u (m+n) b :=
    prefixCost D e (statement p) u m n start ∅ (fun _ _ => rfl) (by rw [Finset.card_empty]; omega) mem
  have l : (∑ _ : Bucket, (n : ℝ) * 707054 / 2^160) = (n : ℝ) * 707054 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  obtain ⟨b,_,hb⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (l.le.trans total)
  exact ⟨b,hb⟩

theorem ceiling (n : ℕ) (more : 6073 ≤ n) :
    ∃ t : Client Unit Bool n (2^96),
      dy 128 < min 1 (Strict.total n (2^96) (2^20) (2^20) +
        exposureCost e (fun _ => p) (fun _ => u) t) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' more
  obtain ⟨b,h⟩ := prefixObstruction e p u m 6073 (by decide)
  refine ⟨fixedClient _ b,lt_min (by norm_num [dy]) ?_⟩
  exact crossing.2.trans_le (add_le_add (Strict.monotone _ _ _ (Nat.le_add_left _ m)) h)

#print axioms remaining
#print axioms prefixCost
#print axioms prefixObstruction
#print axioms ceiling
end V2.ZK.Campaign.Seeded.Online.Wire
