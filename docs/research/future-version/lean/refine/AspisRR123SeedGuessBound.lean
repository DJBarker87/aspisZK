import AspisRR123SeedHop

/-! Unconditioned first-guess charge in the seed-blind ideal experiment.
Attempts and secret coins remain separate budgets; a is bounded by 16*S_h.
No posterior salt entropy assertion is made. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round123
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

/-- A byte query can guess at most one seed PER attempt, irrespective of the
number of trees or leaves. This is the reason the loss is A, not leaf count. -/
def seedSuffix (q : Bytes) : Bytes := q.drop (q.length-32)

theorem salt_suffix (a n s : State) (tag : Fin 256) (i : Fin (2^32)) :
    seedSuffix (Round121.saltFrame a n tag i s) = bytes s := by
  simp [seedSuffix,Round121.saltFrame,salt_domain,Round84.privateTag,Round121.le32,
    List.append_assoc,bytes_length,List.drop_append]

def SaltShaped (q : Bytes) : Prop :=
  ∃ a n s tag i, q = Round121.saltFrame a n tag i s

def candidates {c : Nat} (log : List (Sum (Fin c) Bytes × State)) : List Bytes :=
  log.filterMap fun av => match av.1 with
    | .inl _ => none
    | .inr q => if SaltShaped q then some q else none

/-- E3 at successive seed cuts becomes this product mean in the authored
experiment. The program itself is seed-blind; it can observe arbitrary salt
answers, shared-oracle history, retries and aborts. Source attachment is open. -/
def SeedGuessIdeal {a c : Nat} {O : Type} (binding nonce : Fin a → State)
    (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (p : Program (Sum (Fin c) Bytes) State O) : ℚ :=
  mean (fun seed : Fin a → State => lazyMean p (fun _ => none) (fun r =>
    if SeedGuessTrace (fun i => Round121.saltFrame (binding (owner i))
        (nonce (owner i)) (tag i) (index i) (seed (owner i))) r.1
      then 1 else 0))

theorem mean_coordinate {a : Nat} (i : Fin a) (f : State → ℚ) :
    mean (fun seed : Fin a → State => f (seed i)) = mean f := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    rw [Round102.mean_fin_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.cons,mean_const]
    · simp only [Fin.cons_succ]
      rw [ih j,mean_const]

theorem uniform_seed_guess (q : Bytes) :
    mean (fun s : State => if bytes s = q then (1 : ℚ) else 0) ≤ 1/(2:ℚ)^256 := by
  have card : Fintype.card State = 2^256 := by
    simp [State,AspisV8R19.DuplexFrames.Byte]
  by_cases hit : ∃ s, bytes s = q
  · obtain ⟨s,eq⟩ := hit
    have iff : ∀ t, bytes t = q ↔ t = s := fun t => by
      rw [← eq]
      exact ReadScope.bytes_injective.eq_iff
    simp_rw [iff]
    norm_num [mean,card]
  · have no : ∀ s, bytes s ≠ q := fun s h => hit ⟨s,h⟩
    simp only [if_neg (no _),mean_const]
    positivity

private theorem mean_add {T : Type} [Fintype T] [Nonempty T] (f g : T → ℚ) :
    mean (fun t => f t + g t) = mean f + mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]

/-- A union over a finite carrier, without conditioning or independence. -/
theorem finite_union {T U : Type} [Fintype T] [Nonempty T] [Fintype U]
    (P : T → U → Prop) :
    mean (fun t => if ∃ u, P t u then (1 : ℚ) else 0) ≤
      ∑ u, mean (fun t => if P t u then (1 : ℚ) else 0) := by
  calc
    _ ≤ mean (fun t => ∑ u, if P t u then (1 : ℚ) else 0) := by
      apply FS.mean_mono
      intro t
      by_cases h : ∃ u, P t u
      · obtain ⟨u,hu⟩ := h
        rw [if_pos (show ∃ u, P t u from ⟨u,hu⟩)]
        have one : (if P t u then (1:ℚ) else 0) ≤
            ∑ v, if P t v then (1:ℚ) else 0 :=
          Finset.single_le_sum (f := fun v : U => if P t v then (1:ℚ) else 0)
            (fun v _ => by split <;> norm_num) (Finset.mem_univ u)
        simpa only [if_pos hu] using one
      · simp only [if_neg h]
        exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    _ = _ := by
      simp only [mean,Finset.sum_div]
      rw [Finset.sum_comm]

/-- For one attempt, any fixed list of queries guesses its seed with mass at
most list-length / 2^256. Repeated query addresses remain in the count. -/
theorem list_seed_guess (qs : List Bytes) :
    mean (fun s : State => if ∃ q ∈ qs, bytes s = seedSuffix q then (1 : ℚ) else 0) ≤
      (qs.length : ℚ)/(2:ℚ)^256 := by
  induction qs with
  | nil => simp [mean_const]
  | cons q qs ih =>
    have point : ∀ s : State,
        (if ∃ r ∈ q::qs, bytes s = seedSuffix r then (1 : ℚ) else 0) ≤
        (if bytes s = seedSuffix q then 1 else 0) +
          (if ∃ r ∈ qs, bytes s = seedSuffix r then 1 else 0) := by
      intro s
      by_cases h : bytes s = seedSuffix q
      · have all : ∃ r ∈ q::qs, bytes s = seedSuffix r := ⟨q,by simp,h⟩
        rw [if_pos all,if_pos h]
        split <;> norm_num
      · by_cases k : ∃ r ∈ qs, bytes s = seedSuffix r
        · obtain ⟨r,mem,eq⟩ := k
          have all : ∃ r ∈ q::qs, bytes s = seedSuffix r := ⟨r,by simp [mem],eq⟩
          rw [if_pos all,if_neg h,if_pos ⟨r,mem,eq⟩]
          norm_num
        · have no : ¬ ∃ r ∈ q::qs, bytes s = seedSuffix r := by
            rintro ⟨r,mem,eq⟩
            rcases List.mem_cons.mp mem with eqr | tail
            · subst r; exact h eq
            · exact k ⟨r,tail,eq⟩
          simp only [if_neg no,if_neg h,if_neg k]
          norm_num
    calc
      _ ≤ _ := FS.mean_mono point
      _ = _ := mean_add _ _
      _ ≤ 1/(2:ℚ)^256 + (qs.length:ℚ)/(2:ℚ)^256 :=
        add_le_add (uniform_seed_guess _) ih
      _ = _ := by simp [List.length_cons,Nat.cast_add]; ring

theorem campaign_seed_guess {a : Nat} (qs : List Bytes) :
    mean (fun seed : Fin a → State =>
      if ∃ attempt q, q ∈ qs ∧ bytes (seed attempt) = seedSuffix q then (1:ℚ) else 0) ≤
      (qs.length : ℚ)*a/(2:ℚ)^256 := by
  have union := finite_union (fun (seed : Fin a → State) (attempt : Fin a) =>
    ∃ q ∈ qs, bytes (seed attempt) = seedSuffix q)
  have first : mean (fun seed : Fin a → State =>
      if ∃ attempt q, q ∈ qs ∧ bytes (seed attempt) = seedSuffix q then (1:ℚ) else 0) ≤
      ∑ i : Fin a, mean (fun seed : Fin a → State =>
        if ∃ q ∈ qs, bytes (seed i) = seedSuffix q then (1:ℚ) else 0) := by
    convert union using 1
    · apply mean_congr
      intro seed
      by_cases h : ∃ attempt q, q ∈ qs ∧ bytes (seed attempt) = seedSuffix q <;> simp [h]
    · apply Finset.sum_congr rfl
      intro i _
      apply mean_congr
      intro seed
      by_cases h : ∃ q ∈ qs, bytes (seed i) = seedSuffix q <;> simp [h]
  apply le_trans first
  calc
    _ = ∑ _i : Fin a, mean (fun s : State =>
        if ∃ q ∈ qs, bytes s = seedSuffix q then (1:ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      convert mean_coordinate i (fun s : State =>
        if ∃ q ∈ qs, bytes s = seedSuffix q then (1:ℚ) else 0) using 1 <;> congr 1
    _ ≤ ∑ _i : Fin a, (qs.length : ℚ)/(2:ℚ)^256 :=
      Finset.sum_le_sum (fun _ _ => list_seed_guess qs)
    _ = _ := by simp; ring

/-- Swapping the independent seed mean and an adaptive lazy run is proved by
recursion, rather than assuming the observed transcript has a uniform seed. -/
theorem mean_lazy_comm {T I A O : Type} [Fintype T] [Nonempty T]
    [DecidableEq I] [Fintype A] [Nonempty A] (p : Program I A O)
    (t : Table I A) (score : T → View I A O → ℚ) :
    mean (fun s => lazyMean p t (score s)) = lazyMean p t (fun r => mean (fun s => score s r)) := by
  induction p generalizing t score with
  | done o => rfl
  | ask i next ih =>
    cases hit : t i with
    | some a => simp only [lazyMean,hit]; exact ih a t _
    | none =>
      simp only [lazyMean,hit]
      rw [mean_comm]
      apply mean_congr
      intro a
      exact ih a (put t i a) _

/-- Count only shared queries with the salt domain/shape. Other honest read
kinds cannot be candidates by round84 separation. This budget is independent
of the seeds, and includes preprocessing, sampler reads and aborted branches. -/
def CandidateBudget {c : Nat} {O : Type}
    (p : Program (Sum (Fin c) Bytes) State O) (Q : Nat) : Prop :=
  ∀ H, (candidates (eval H p).1).length ≤ Q

theorem guess_implies_seed {a c : Nat} (binding nonce seed : Fin a → State)
    (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (log : List (Sum (Fin c) Bytes × State))
    (guess : SeedGuessTrace (fun i => Round121.saltFrame (binding (owner i))
      (nonce (owner i)) (tag i) (index i) (seed (owner i))) log) :
    ∃ attempt q, q ∈ candidates log ∧ bytes (seed attempt) = seedSuffix q := by
  obtain ⟨i,salt,q,answer,_,mem,eq⟩ := guess
  refine ⟨owner i,q,?_,?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨(.inr q,answer),mem,?_⟩
    simp only [if_pos (show SaltShaped q from ⟨_,_,_,_,_,eq.symm⟩)]
  · rw [← eq,salt_suffix]

/-- The advertised adaptive unconditioned mass bound in the authored ideal
experiment. It does not assert a law for the returned rejection-sampled seed. -/
theorem seedGuess_bound {a c : Nat} {O : Type} (binding nonce : Fin a → State)
    (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (p : Program (Sum (Fin c) Bytes) State O) (Q_H Q_S S_h : Nat)
    (budget : CandidateBudget p (Q_H+Q_S)) (attempts : a ≤ 16*S_h) :
    SeedGuessIdeal binding nonce owner tag index p ≤
      ((Q_H+Q_S : Nat) : ℚ)*16*S_h/(2:ℚ)^256 := by
  unfold SeedGuessIdeal
  rw [mean_lazy_comm]
  apply Round102.lazyMean_bound
  intro H
  have point : ∀ seed : Fin a → State,
      (if SeedGuessTrace (fun i => Round121.saltFrame (binding (owner i)) (nonce (owner i))
          (tag i) (index i) (seed (owner i))) (eval (complete (fun _ => none) H) p).1 then (1:ℚ) else 0) ≤
      (if ∃ attempt q, q ∈ candidates (eval (complete (fun _ => none) H) p).1 ∧
        bytes (seed attempt) = seedSuffix q then (1:ℚ) else 0) := by
    intro seed
    split
    · rename_i hit
      rw [if_pos (guess_implies_seed binding nonce seed owner tag index _ hit)]
    · split <;> norm_num
  apply le_trans (FS.mean_mono point)
  apply le_trans (campaign_seed_guess _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb : ((candidates (eval (complete (fun _ => none) H) p).1).length : ℚ) ≤ Q_H+Q_S :=
    by exact_mod_cast budget (complete (fun _ => none) H)
  have ha : (a : ℚ) ≤ 16*S_h := by exact_mod_cast attempts
  calc
    _ ≤ (Q_H+Q_S : ℚ) * (16*S_h) := mul_le_mul hb ha (by positivity) (by positivity)
    _ = _ := by push_cast; ring

/-- EXACT real-game bad mass on the complete executed origin ledger. -/
def SeedGuessReal {a c : Nat} {O : Type} (binding nonce : Fin a → State)
    (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (p : Program (Sum (Fin c) Bytes) State O) : ℚ :=
  mean (fun seed : Fin a → State =>
    let address := fun i => Round121.saltFrame (binding (owner i)) (nonce (owner i))
      (tag i) (index i) (seed (owner i))
    mappedMean (physical address) p (fun _ => none)
      (fun r => if SeedGuessTrace address r.1 then 1 else 0))

/-- Transfer of full bad mass through the proved stopping-game coupling. -/
theorem seedGuess_real_eq_ideal {a c : Nat} {O : Type} (x : Public)
    (binding nonce : Fin a → State) (owner : Fin c → Fin a)
    (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (inventory : CoordinateInventory owner tag index) (reserved : Function.Injective nonce)
    (otherReads : List Bytes) (frames : OtherHonestFrames x otherReads)
    (p : Program (Sum (Fin c) Bytes) State O) :
    SeedGuessReal binding nonce owner tag index p = SeedGuessIdeal binding nonce owner tag index p := by
  unfold SeedGuessReal SeedGuessIdeal
  apply mean_congr
  intro seed
  exact actual_bad_eq_ideal_bad _ (salt_inputs_distinct x binding nonce seed owner tag index
    inventory reserved otherReads frames).1 p

theorem real_seedGuess_bound {a c : Nat} {O : Type} (x : Public)
    (binding nonce : Fin a → State) (owner : Fin c → Fin a)
    (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (inventory : CoordinateInventory owner tag index) (reserved : Function.Injective nonce)
    (otherReads : List Bytes) (frames : OtherHonestFrames x otherReads)
    (p : Program (Sum (Fin c) Bytes) State O) (Q_H Q_S S_h : Nat)
    (budget : CandidateBudget p (Q_H+Q_S)) (attempts : a ≤ 16*S_h) :
    SeedGuessReal binding nonce owner tag index p ≤
      ((Q_H+Q_S : Nat) : ℚ)*16*S_h/(2:ℚ)^256 := by
  rw [seedGuess_real_eq_ideal x binding nonce owner tag index inventory reserved otherReads frames]
  exact seedGuess_bound binding nonce owner tag index p Q_H Q_S S_h budget attempts

/-- Named remaining source attachment: the source program must be the
seed-blind logical program lowered at the audited byte frames. This is a
program equality, not an independence or probability-law conclusion. -/
def SeedBlindCode {a c : Nat} {O : Type}
    (code : (Fin a → State) → Program Bytes State O)
    (binding nonce : Fin a → State) (owner : Fin c → Fin a)
    (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (p : Program (Sum (Fin c) Bytes) State O) : Prop :=
  ∀ seed, code seed = lower (physical (fun i => Round121.saltFrame (binding (owner i))
    (nonce (owner i)) (tag i) (index i) (seed (owner i)))) p

theorem seed_blind_satisfier {a c : Nat} {O : Type}
    (binding nonce : Fin a → State) (owner : Fin c → Fin a)
    (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (p : Program (Sum (Fin c) Bytes) State O) :
    SeedBlindCode (fun seed => lower (physical (fun i => Round121.saltFrame
      (binding (owner i)) (nonce (owner i)) (tag i) (index i) (seed (owner i)))) p)
      binding nonce owner tag index p := by
  intro seed; rfl

/-- Returning a secret seed directly is outside the permitted source shape. -/
theorem seed_blind_violator :
    ¬ SeedBlindCode (fun seed : Fin 1 → State => .done (seed 0))
      (fun _ => fun _ => 0) (fun _ => fun _ => 0)
      (fun i : Fin 0 => Fin.elim0 i) (fun _ => 0) (fun _ => 0)
      (.done (fun _ => 0)) := by
  intro h
  have bad := h (fun _ _ => 1)
  have eq : (fun _ : Fin 32 => (1 : Fin 256)) = (fun _ => 0) := Program.done.inj bad
  have point := congrArg (fun s => (s 0).val) eq
  norm_num at point

theorem candidate_budget_satisfier {c : Nat} {O : Type} (o : O) (Q : Nat) :
    CandidateBudget (.done o : Program (Sum (Fin c) Bytes) State O) Q := by
  intro H
  simp [eval,candidates]

theorem candidate_budget_violator (a n s : State) (tag : Fin 256) (i : Fin (2^32)) :
    ¬ CandidateBudget (.ask (.inr (Round121.saltFrame a n tag i s))
      (fun _ => .done ()) : Program (Sum (Fin 0) Bytes) State Unit) 0 := by
  intro h
  have bad := h (fun _ _ => 0)
  have shape : SaltShaped (Round121.saltFrame a n tag i s) := ⟨a,n,s,tag,i,rfl⟩
  simpa [eval,candidates,shape] using bad

#print axioms seedGuess_real_eq_ideal
#print axioms real_seedGuess_bound
#print axioms seed_blind_satisfier
#print axioms seed_blind_violator
#print axioms candidate_budget_satisfier
#print axioms candidate_budget_violator
#print axioms salt_suffix
#print axioms mean_coordinate
#print axioms uniform_seed_guess
#print axioms finite_union
#print axioms list_seed_guess
#print axioms campaign_seed_guess
#print axioms mean_lazy_comm
#print axioms guess_implies_seed
#print axioms seedGuess_bound
end AspisRR.Round123
end
