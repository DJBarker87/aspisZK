import E2ECampaignConservation

/-!
# E2ECostKArith — one `k` and the zero-query condition (job cost-k, tasks 2 and 3)

**Task 3 (zero-query condition).**  The absorbed soundness term `(Q + k)/2^100` hides slack: in its
proof (`AspisE2E.Verifier.rust_campaign_soundness_strict_d4`) the mass is first bounded by
`(0.061 Q + 0.304 k + 0.1)/2^100` whenever `Q + k < 2^100`, and only then rounded up to
`(Q + k)/2^100` using `1 ≤ k`.  `epsSoundSlack` keeps that form.  With it

`e2eBoundSlack Q Q_P k = epsSoundSlack Q k + epsP2Coll (Q_P + 8064 k) + epsZeroPreimage (Q_P + 8064 k)`

satisfies `e2eBoundSlack 0 0 1 ≤ (405/1000) · 2^-100 ≤ 2^-100` (`e2eBoundSlack_zero_query`), and in
the regime `Q + k < 2^100`, `Q_P ≤ 2^100`, `1 ≤ k` it is at most `(Q + Q_P + k)/2^100`
(`e2eBoundSlack_le_D4`).  The soundness theorem in that form is in `E2ECostKBound`.

**Task 2 (one `k`).**  `CampaignTrace` is the list of instructions the adversary submits in the
campaign (each either a Pool instruction or a direct verifier instruction, with its outcome).  The
end-to-end `k` is its length.  The component counts are functions of the trace and are bounded by it:
verifier executions (M-F1-3's `k`), committed terminal events (M-F1-6), extractor instances and Pool
instructions (M-F1-7), instructions per transaction (M-F1-9).  All bounds are monotone in their `k`,
so each component bound can be stated at the one `k`.
-/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.CostK

open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.MerkleForest

/-! ## 1. Soundness term with its slack -/

/-- The verifier soundness term with its internal slack (`rust_campaign_soundness_strict_d4` before
absorption): `(0.061 Q + 0.304 k + 0.1)/2^100` when `Q + k < 2^100`, else `(Q + k)/2^100`
(which is then `≥ 1`). -/
def epsSoundSlack (Q k : Nat) : ℚ :=
  if Q + k < 2 ^ 100 then ((61 / 1000 : ℚ) * Q + (304 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100
  else ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100

theorem epsSoundSlack_small {Q k : Nat} (h : Q + k < 2 ^ 100) :
    epsSoundSlack Q k = ((61 / 1000 : ℚ) * Q + (304 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 := by
  unfold epsSoundSlack; rw [if_pos h]

theorem epsSoundSlack_big {Q k : Nat} (h : ¬ Q + k < 2 ^ 100) :
    epsSoundSlack Q k = ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  unfold epsSoundSlack; rw [if_neg h]

/-- The slack form refines the absorbed form (`1 ≤ k`). -/
theorem epsSoundSlack_le_absorbed (Q k : Nat) (hk : 1 ≤ k) :
    epsSoundSlack Q k ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  by_cases h : Q + k < 2 ^ 100
  · rw [epsSoundSlack_small h]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hq : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
    have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  · rw [epsSoundSlack_big h]

/-- Monotone in `k` (for `1 ≤ K`). -/
theorem epsSoundSlack_mono_k (Q : Nat) {k K : Nat} (hkK : k ≤ K) (hK : 1 ≤ K) :
    epsSoundSlack Q k ≤ epsSoundSlack Q K := by
  have hq : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hkK' : (k : ℚ) ≤ K := by exact_mod_cast hkK
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have hK1 : (1 : ℚ) ≤ K := by exact_mod_cast hK
  by_cases hs : Q + K < 2 ^ 100
  · have hs' : Q + k < 2 ^ 100 := by omega
    rw [epsSoundSlack_small hs, epsSoundSlack_small hs']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  · rw [epsSoundSlack_big hs]
    by_cases hs' : Q + k < 2 ^ 100
    · rw [epsSoundSlack_small hs']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith
    · rw [epsSoundSlack_big hs']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith

theorem epsSoundSlack_mono_Q {Q Q' : Nat} (k : Nat) (hQ : Q ≤ Q') (hk : 1 ≤ k) :
    epsSoundSlack Q k ≤ epsSoundSlack Q' k := by
  have hQ' : (Q : ℚ) ≤ Q' := by exact_mod_cast hQ
  have hq : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  by_cases hs : Q' + k < 2 ^ 100
  · have hs' : Q + k < 2 ^ 100 := by omega
    rw [epsSoundSlack_small hs, epsSoundSlack_small hs']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  · rw [epsSoundSlack_big hs]
    by_cases hs' : Q + k < 2 ^ 100
    · rw [epsSoundSlack_small hs']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith
    · rw [epsSoundSlack_big hs']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith

/-! ## 2. The end-to-end bound with slack -/

/-- The tier-U end-to-end bound with the soundness slack kept. -/
def e2eBoundSlack (Q Q_P k : Nat) : ℚ :=
  epsSoundSlack Q k + epsP2Coll (Q_P + 8064 * k) + epsZeroPreimage (Q_P + 8064 * k)

theorem e2eBoundSlack_mono_k (Q Q_P : Nat) {k K : Nat} (hkK : k ≤ K) (hK : 1 ≤ K) :
    e2eBoundSlack Q Q_P k ≤ e2eBoundSlack Q Q_P K := by
  unfold e2eBoundSlack
  have h1 := epsSoundSlack_mono_k Q hkK hK
  have h2 := epsP2Coll_mono (Q1 := Q_P + 8064 * k) (Q2 := Q_P + 8064 * K) (by omega)
  have h3 := epsZeroPreimage_mono (Q1 := Q_P + 8064 * k) (Q2 := Q_P + 8064 * K) (by omega)
  linarith

/-- `epsP2Coll N ≤ 3 N^2 / 2^248` (digest space `(2^31-1)^8 ≥ 2^247`). -/
theorem epsP2Coll_le_pow248 (N : Nat) : epsP2Coll N ≤ 3 * (N : ℚ) ^ 2 / (2 : ℚ) ^ 248 := by
  unfold epsP2Coll
  have h := poseidon2BirthdayBound_le_pow248 N
  have : 3 * ((N : ℚ) ^ 2 / (2 : ℚ) ^ 248) = 3 * (N : ℚ) ^ 2 / (2 : ℚ) ^ 248 := by ring
  linarith

theorem epsZeroPreimage_le_pow247 (N : Nat) : epsZeroPreimage N ≤ (N : ℚ) / (2 : ℚ) ^ 247 := by
  unfold epsZeroPreimage
  exact poseidon2PreimageBound_le_pow247 N

/-- **Zero-query condition (task 3).**  At `(Q, Q_P, k) = (0, 0, 1)` the bound is at most
`0.405 · 2^-100`, in particular at most `2^-100`. -/
theorem e2eBoundSlack_zero_query :
    e2eBoundSlack 0 0 1 ≤ (405 / 1000 : ℚ) / (2 : ℚ) ^ 100 := by
  unfold e2eBoundSlack
  rw [epsSoundSlack_small (by norm_num)]
  have h1 := epsP2Coll_le_pow248 (0 + 8064 * 1)
  have h2 := epsZeroPreimage_le_pow247 (0 + 8064 * 1)
  have hc1 : 3 * (((0 + 8064 * 1 : Nat) : ℚ)) ^ 2 / (2 : ℚ) ^ 248 ≤ (1 / 2000 : ℚ) / (2 : ℚ) ^ 100 := by
    norm_num
  have hc2 : (((0 + 8064 * 1 : Nat) : ℚ)) / (2 : ℚ) ^ 247 ≤ (1 / 2000 : ℚ) / (2 : ℚ) ^ 100 := by
    norm_num
  have hs : ((61 / 1000 : ℚ) * ((0 : Nat) : ℚ) + (304 / 1000 : ℚ) * ((1 : Nat) : ℚ) + 1 / 10) / (2 : ℚ) ^ 100
      = (404 / 1000 : ℚ) / (2 : ℚ) ^ 100 := by norm_num
  have he : (404 / 1000 : ℚ) / (2 : ℚ) ^ 100 + (1 / 2000 : ℚ) / (2 : ℚ) ^ 100 +
      (1 / 2000 : ℚ) / (2 : ℚ) ^ 100 = (405 / 1000 : ℚ) / (2 : ℚ) ^ 100 := by ring
  linarith

theorem e2eBoundSlack_zero_query_le_2pow100 : e2eBoundSlack 0 0 1 ≤ 1 / (2 : ℚ) ^ 100 := by
  have h := e2eBoundSlack_zero_query
  have : (405 / 1000 : ℚ) / (2 : ℚ) ^ 100 ≤ 1 / (2 : ℚ) ^ 100 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- The soundness term alone at `(0, 1)`: exactly `0.404 · 2^-100`. -/
theorem epsSoundSlack_zero_one : epsSoundSlack 0 1 = (101 / 250 : ℚ) / (2 : ℚ) ^ 100 := by
  rw [epsSoundSlack_small (by norm_num)]
  norm_num

/-- **D4 form.**  In the regime `Q + k < 2^100`, `Q_P ≤ 2^100`, `1 ≤ k`, the slack bound is at most
`(Q + Q_P + k)/2^100`: work (`Q` SHA-256 queries, `Q_P` Poseidon2 queries) plus submissions, over
`2^100`.  (Outside this regime `(Q + Q_P + k)/2^100 ≥ 1`.) -/
theorem e2eBoundSlack_le_D4 (Q Q_P k : Nat) (hs : Q + k < 2 ^ 100) (hQP : Q_P ≤ 2 ^ 100)
    (hk : 1 ≤ k) :
    e2eBoundSlack Q Q_P k ≤ ((Q : ℚ) + (Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  unfold e2eBoundSlack
  rw [epsSoundSlack_small hs]
  have hk100 : k ≤ 2 ^ 100 := by omega
  have hC := epsP2Coll_with_extractor_overhead_le_2pow100 Q_P k hQP hk100
  have hZ := epsZero_with_extractor_overhead_as_2pow100 Q_P k
  have hq : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hqp : (0 : ℚ) ≤ Q_P := Nat.cast_nonneg _
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have e1 : ((1 / (2 : ℚ) ^ 20) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) =
      ((1 / (2 : ℚ) ^ 20) * ((Q_P : ℚ) + (k : ℚ))) / (2 : ℚ) ^ 100 := by ring
  have e2 : ((1 / (2 : ℚ) ^ 134) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) =
      ((1 / (2 : ℚ) ^ 134) * ((Q_P : ℚ) + (k : ℚ))) / (2 : ℚ) ^ 100 := by ring
  rw [e1] at hC
  rw [e2] at hZ
  have hsum : ((61 / 1000 : ℚ) * Q + (304 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 +
      ((1 / (2 : ℚ) ^ 20) * ((Q_P : ℚ) + (k : ℚ))) / (2 : ℚ) ^ 100 +
      ((1 / (2 : ℚ) ^ 134) * ((Q_P : ℚ) + (k : ℚ))) / (2 : ℚ) ^ 100 ≤
      ((Q : ℚ) + (Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hp)
    have c1 : (1 / (2 : ℚ) ^ 20) ≤ 1 / 1000 := by norm_num
    have c2 : (1 / (2 : ℚ) ^ 134) ≤ 1 / 1000 := by norm_num
    have hqk : (0 : ℚ) ≤ (Q_P : ℚ) + (k : ℚ) := by positivity
    have m1 := mul_le_mul_of_nonneg_right c1 hqk
    have m2 := mul_le_mul_of_nonneg_right c2 hqk
    nlinarith
  linarith

/-! ## 3. One `k`: the campaign trace and the bridging inequalities -/

/-- Kind of an instruction submitted by the adversary. -/
inductive SubKind where
  /-- a Pool instruction whose handler is a terminal spend (it calls the verifier) -/
  | poolTerminal
  /-- any other Pool instruction (deposit, checkpoint, initialise, …) -/
  | poolOther
  /-- an instruction sent directly to the verifier program -/
  | verifierDirect
  deriving DecidableEq

/-- One adversary-submitted instruction with its outcome, as recorded by the experiment.
`verifierExecs` is the number of executions of the verifier (`AspisX1`) that the instruction
causes; `committed` means the instruction was accepted and its effects committed. -/
structure SubRecord where
  kind : SubKind
  verifierExecs : Nat
  accepted : Bool
  committed : Bool

/-- The campaign: every instruction the adversary submits, accepted or not, in order. -/
abbrev CampaignTrace := List SubRecord

/-- **The one end-to-end `k`**: the number of instructions the adversary submits in the campaign
(Pool instructions and direct verifier instructions, every outcome). -/
def kE2E (t : CampaignTrace) : Nat := t.length

/-- M-F1-3's `k` (`campaignRuns … k`): the number of verifier executions in the campaign. -/
def kVerifier (t : CampaignTrace) : Nat := (t.map SubRecord.verifierExecs).sum

def isPool (x : SubRecord) : Bool := x.kind != SubKind.verifierDirect

def isCommittedTerminal (x : SubRecord) : Bool :=
  x.kind == SubKind.poolTerminal && x.committed

/-- M-F1-7's `k` (`CampaignRun k`, `QueryAccountAll`): Pool instructions submitted, every outcome. -/
def kPool (t : CampaignTrace) : Nat := t.countP isPool

/-- M-F1-6's terminal events (`ctxs H`, `.terminal` events of `projectF16Seq`) and M-F1-7's
extractor instances: committed terminal spends. -/
def kCommittedTerminals (t : CampaignTrace) : Nat := t.countP isCommittedTerminal

/-- Experiment facts used by the bridges (named, not proved from the code here):
(V1) every instruction causes at most one verifier execution; (V2) a committed terminal spend
executed the verifier (once). -/
structure TraceFacts (t : CampaignTrace) : Prop where
  execs_le_one : ∀ x ∈ t, x.verifierExecs ≤ 1
  committed_terminal_exec : ∀ x ∈ t, isCommittedTerminal x = true → x.verifierExecs = 1

theorem kPool_le (t : CampaignTrace) : kPool t ≤ kE2E t := List.countP_le_length

theorem kCommittedTerminals_le_kPool (t : CampaignTrace) : kCommittedTerminals t ≤ kPool t := by
  unfold kCommittedTerminals kPool
  refine List.countP_mono_left ?_
  intro x _ hx
  unfold isCommittedTerminal at hx
  unfold isPool
  cases hk : x.kind <;> simp_all

theorem kVerifier_le (t : CampaignTrace) (hF : TraceFacts t) : kVerifier t ≤ kE2E t := by
  unfold kVerifier kE2E
  induction t with
  | nil => simp
  | cons x t ih =>
    have hx := hF.execs_le_one x (by simp)
    have hF' : TraceFacts t :=
      ⟨fun y hy => hF.execs_le_one y (by simp [hy]),
       fun y hy h => hF.committed_terminal_exec y (by simp [hy]) h⟩
    have := ih hF'
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem kCommittedTerminals_le_kVerifier (t : CampaignTrace) (hF : TraceFacts t) :
    kCommittedTerminals t ≤ kVerifier t := by
  unfold kCommittedTerminals kVerifier
  induction t with
  | nil => simp
  | cons x t ih =>
    have hF' : TraceFacts t :=
      ⟨fun y hy => hF.execs_le_one y (by simp [hy]),
       fun y hy h => hF.committed_terminal_exec y (by simp [hy]) h⟩
    have := ih hF'
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    split_ifs with hc
    · have := hF.committed_terminal_exec x (by simp) hc
      omega
    · omega

/-- M-F1-9's per-transaction instruction counts: a campaign split into transactions. -/
def kOfTransactions (txs : List CampaignTrace) : Nat := (txs.map List.length).sum

theorem kE2E_join (txs : List CampaignTrace) : kE2E txs.flatten = kOfTransactions txs := by
  unfold kE2E kOfTransactions
  simp [List.length_flatten]

theorem tx_length_le (txs : List CampaignTrace) (tx : CampaignTrace) (h : tx ∈ txs) :
    tx.length ≤ kE2E txs.flatten := by
  rw [kE2E_join]
  unfold kOfTransactions
  exact List.le_sum_of_mem (List.mem_map_of_mem h)

/-- **Bridges, collected.**  For every campaign trace satisfying (V1), (V2): M-F1-6's committed
terminals `≤` M-F1-3's verifier executions `≤ kE2E`, and M-F1-7's Pool instructions `≤ kE2E`. -/
theorem k_bridges (t : CampaignTrace) (hF : TraceFacts t) :
    kCommittedTerminals t ≤ kVerifier t ∧ kVerifier t ≤ kE2E t ∧ kPool t ≤ kE2E t ∧
    kCommittedTerminals t ≤ kPool t :=
  ⟨kCommittedTerminals_le_kVerifier t hF, kVerifier_le t hF, kPool_le t,
   kCommittedTerminals_le_kPool t⟩

/-- Non-vacuity of (V1), (V2): a one-instruction campaign (a committed terminal spend). -/
theorem traceFacts_nonvacuous :
    TraceFacts [⟨SubKind.poolTerminal, 1, true, true⟩] ∧
    kE2E [⟨SubKind.poolTerminal, 1, true, true⟩] = 1 := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · intro x hx; simp at hx; subst hx; simp
  · intro x hx _; simp at hx; subst hx; rfl

end AspisE2E.CostK
