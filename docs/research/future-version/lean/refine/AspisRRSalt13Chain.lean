import AspisRRSalt12Salt
import AspisRRSalt10Collide

/-! RR-SALT round 13, item 1 (first part): the salt law along the sampled chain of one call.

The two salt-level events of round 12 are chains of indicators over the stages of one call.
This module proves the probability half over a uniform salt matrix: for an arbitrary cache log
`vl` that does not depend on the salts, the mean over independent uniform salts of the leaf-cache
chain `ChainL` (the chain of `SaltHit`) is at most
`Bk |vl| k = sum_{j<k} (|vl| + j * 2^19 + 1) * 2^18 / 2^256`.
The count is exact in the growth of the cache inside the call: every stage appends at most one
read of the stage program and the `2^19 - 1` entries of its tree log.

* `salS s0 ω`: the salt matrix of stages `s0 ..` read from `ω : Fin k → (Fin 2^18 → State)`.
* `addrS`, `ChainL`: the call's leaf address function and the chain of `SaltHit`, with the salts a
  parameter `σ`; `addrC_eq_addrS`, `LeafS_eq_ChainL` identify them with round 12's `addrC`, `LeafS`.
* `chain_mass`: for every `k`, offset `s0`, state `y` with `y.s = s0`, cache `vl` with `|vl| ≤ n`:
  `mean_ω ChainL D m (salS s0 ω) k y vl ≤ Bk n k`.
Nothing restricts the cache log beyond its length. That the cache log of a real call does not
depend on the call's own derivation answers is NOT proved here: it is the staged-oracle bridge. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt13
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11 AspisRR.RoundSalt12
attribute [local instance] Classical.propDecidable

/-- The salts of the `2^18` leaves of one stage. -/
abbrev Om1 : Type := Fin 262144 → State

/-- The salt matrix of the stages `s0, s0 + 1, ..` from the vector `ω`: stage `s0 + i` carries
`ω i`; every other entry is `0`. -/
def salS (s0 : Nat) {k : Nat} (ω : Fin k → Om1) (s p : Nat) : State :=
  if h : s0 ≤ s ∧ s - s0 < k then
    (if hp : p < 262144 then ω ⟨s - s0, h.2⟩ ⟨p, hp⟩ else 0) else 0

theorem salS_head (s0 : Nat) {k : Nat} (ω0 : Om1) (ω' : Fin k → Om1) (p : Nat) :
    salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1) s0 p =
      (if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0) := by
  unfold salS
  have h : s0 ≤ s0 ∧ s0 - s0 < k + 1 := ⟨le_refl _, by omega⟩
  rw [dif_pos h]
  have : (⟨s0 - s0, h.2⟩ : Fin (k + 1)) = 0 := by apply Fin.ext; simp
  rw [this]
  simp

theorem salS_tail (s0 : Nat) {k : Nat} (ω0 : Om1) (ω' : Fin k → Om1) (s p : Nat)
    (hs : s0 + 1 ≤ s) :
    salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1) s p = salS (s0 + 1) ω' s p := by
  unfold salS
  by_cases h : s0 + 1 ≤ s ∧ s - (s0 + 1) < k
  · have h2 : s0 ≤ s ∧ s - s0 < k + 1 := ⟨by omega, by omega⟩
    rw [dif_pos h, dif_pos h2]
    by_cases hp : p < 262144
    · rw [dif_pos hp, dif_pos hp]
      have : (⟨s - s0, h2.2⟩ : Fin (k + 1)) = Fin.succ ⟨s - (s0 + 1), h.2⟩ := by
        apply Fin.ext; simp; omega
      rw [this, Fin.cons_succ]
    · rw [dif_neg hp, dif_neg hp]
  · have h2 : ¬ (s0 ≤ s ∧ s - s0 < k + 1) := by omega
    rw [dif_neg h, dif_neg h2]

/-! ### The call's address function and chain with the salts a parameter -/

/-- `addrC` with the salts of stage `y.s` read from a matrix `σ`. -/
def addrS (D : R3Data) (m : Nat) (σ : Nat → Nat → State) (y : Yc) (c : State) : Nat → Bytes :=
  if y.s % 3 = 0 then famAddr 0 (D.payW m (y.s / 3) 0 []) (σ y.s)
  else if y.s % 3 = 1 then famAddr 1 (D.payW m (y.s / 3) 1 [y.r0]) (σ y.s)
  else famAddr 2 (D.payW m (y.s / 3) 2 [y.r0, y.r1, c]) (σ y.s)

/-- The salts of the stages of the call under the table of the history `h`. -/
def stSal (D : R3Data) (tape : RTape) (h : History) (m : Nat) (s : Nat) : Nat → State :=
  stageSalt D tape h m ⟨s, 0, 0, []⟩

theorem addrC_eq_addrS (D : R3Data) (tape : RTape) (h : History) (m : Nat) :
    addrC D tape h m = addrS D m (stSal D tape h m) := by
  funext y c
  unfold addrC addrS stSal stageSalt
  by_cases h0 : y.s % 3 = 0
  · simp only [if_pos h0]
  · by_cases h1 : y.s % 3 = 1
    · simp only [if_neg h0, if_pos h1]
    · simp only [if_neg h0, if_neg h1]

theorem addrS_congr (D : R3Data) (m : Nat) (σ σ' : Nat → Nat → State) (y : Yc) (c : State)
    (h : σ y.s = σ' y.s) : addrS D m σ y c = addrS D m σ' y c := by
  unfold addrS
  rw [h]

/-- The indicator of `SaltHit` at a stage, with the salts a parameter. -/
def hitJ (σ : Nat → Nat → State) (y : Yc) (m' : View Bytes State State)
    (vl' : List (Bytes × State)) : ℚ :=
  if SaltHit TT3 (σ y.s) ((vl' ++ m'.1).map Prod.fst) then 1 else 0

/-- The chain of the leaf-cache indicator of `R3_call_nodehit_salt`, with the salts a parameter. -/
def ChainL (D : R3Data) (m : Nat) (σ : Nat → Nat → State) (k : Nat) (y : Yc)
    (vl : List (Bytes × State)) : ℚ :=
  IndC D.tag TT3 (midC D m) (addrS D m σ) updC (hitJ σ) k y vl

theorem LeafS_eq_ChainL (D : R3Data) (tape : RTape) (h : History) (m k : Nat) (y : Yc)
    (vl : List (Bytes × State)) :
    LeafS D tape h m k y vl = ChainL D m (stSal D tape h m) k y vl := by
  unfold LeafS ChainL
  rw [addrC_eq_addrS]
  rfl

/-! ### Tools -/

/-- Rewriting the address of the sample space of a stage. -/
theorem mean_samples_rw (T : Round176.HashTree) (A a0 : Nat → Bytes) (h : A = a0)
    (g : ∀ a : Nat → Bytes, PartialTree.Samples a emptyT T → ℚ) :
    mean (fun s : PartialTree.Samples A emptyT T => g A s) =
      mean (fun s : PartialTree.Samples a0 emptyT T => g a0 s) := by
  subst h; rfl

theorem midC_log_le (D : R3Data) (m : Nat) (y : Yc) (t : Table Bytes State) (H : Bytes → State) :
    (eval (complete t H) (midC D m y)).1.length ≤ 1 := by
  by_cases h : y.s % 3 = 2
  · rw [midC_ask D m y h]
    simp [eval]
  · rw [midC_done D m y h]
    simp [eval]

theorem lazyMean_mono_len (D : R3Data) (m : Nat) (y : Yc) (t : Table Bytes State)
    (F G : View Bytes State State → ℚ) (h : ∀ v, v.1.length ≤ 1 → F v ≤ G v) :
    lazyMean (midC D m y) t F ≤ lazyMean (midC D m y) t G := by
  apply lazyMean_mono_eval
  intro H
  exact h _ (midC_log_le D m y t H)

theorem TT3_leaves_lt : ∀ p ∈ TT3.leaves, p < 262144 := by
  intro p hp
  have := Round176.HashTree.perfect_leaf_bounds 18 0 p hp
  unfold TT3 at hp
  norm_num at this
  omega

theorem ind_nonneg13 (P : Prop) [Decidable P] : (0 : ℚ) ≤ if P then 1 else 0 := by
  split <;> norm_num

theorem mean_add13 {T : Type} [Fintype T] [Nonempty T] (f g : T → ℚ) :
    mean (fun t => f t + g t) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_finsum13 {X ι : Type} [Fintype X] [Nonempty X] (s : Finset ι) (f : ι → X → ℚ) :
    mean (fun t : X => ∑ i ∈ s, f i t) = ∑ i ∈ s, mean (f i) := by
  simp only [mean, Finset.sum_div]
  rw [Finset.sum_comm]

theorem coord_guess (i : Fin 262144) (q : Bytes) :
    mean (fun ω0 : Om1 => if bytes (ω0 i) = q then (1 : ℚ) else 0) ≤ 1 / (2 : ℚ) ^ 256 := by
  have split := AspisRR.Round196.mean_split_coord (A := State) i (fun _ : Om1 => ())
    (fun t s => rfl) (fun _ s => if bytes s = q then (1 : ℚ) else 0)
  refine le_trans (le_of_eq split) ?_
  simp only [mean_const]
  exact AspisRR.Round123.uniform_seed_guess q

attribute [local irreducible] TT3

/-- One stage: the mass that some salt of the stage is the 32-byte suffix of one of `K` fixed
keys is at most `K * 2^18 / 2^256`. -/
theorem one_stage (keys : List Bytes) :
    mean (fun ω0 : Om1 =>
      if SaltHit TT3 (fun p => if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0) keys then (1 : ℚ) else 0) ≤
      ((keys.length : ℚ) * 262144) / (2 : ℚ) ^ 256 := by
  have pt : ∀ ω0 : Om1,
      (if SaltHit TT3 (fun p => if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0) keys then (1 : ℚ) else 0) ≤
      ∑ x ∈ keys.toFinset, ∑ p ∈ TT3.leaves.toFinset,
        (if bytes (if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0) = AspisRR.Round123.seedSuffix x
          then (1 : ℚ) else 0) := by
    intro ω0
    by_cases h : SaltHit TT3 (fun p => if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0) keys
    · rw [if_pos h]
      obtain ⟨x, hx, p, hp, hxp⟩ := h
      have h1 : (1 : ℚ) ≤ ∑ p' ∈ TT3.leaves.toFinset,
          (if bytes (if hp : p' < 262144 then ω0 ⟨p', hp⟩ else 0) = AspisRR.Round123.seedSuffix x
            then (1 : ℚ) else 0) := by
        have := Finset.single_le_sum (f := fun p' : Nat =>
          (if bytes (if hp : p' < 262144 then ω0 ⟨p', hp⟩ else 0) = AspisRR.Round123.seedSuffix x
            then (1 : ℚ) else 0)) (fun _ _ => ind_nonneg13 _) (List.mem_toFinset.mpr hp)
        have hxp' : bytes (if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0) = AspisRR.Round123.seedSuffix x :=
          hxp.symm
        simpa only [if_pos hxp'] using this
      have := Finset.single_le_sum (f := fun x' : Bytes => ∑ p' ∈ TT3.leaves.toFinset,
          (if bytes (if hp : p' < 262144 then ω0 ⟨p', hp⟩ else 0) = AspisRR.Round123.seedSuffix x'
            then (1 : ℚ) else 0))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => ind_nonneg13 _)) (List.mem_toFinset.mpr hx)
      exact le_trans h1 this
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ind_nonneg13 _))
  calc _ ≤ mean (fun ω0 : Om1 => ∑ x ∈ keys.toFinset, ∑ p ∈ TT3.leaves.toFinset,
        (if bytes (if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0) = AspisRR.Round123.seedSuffix x
          then (1 : ℚ) else 0)) := FS.mean_mono pt
    _ = ∑ x ∈ keys.toFinset, ∑ p ∈ TT3.leaves.toFinset, mean (fun ω0 : Om1 =>
        (if bytes (if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0) = AspisRR.Round123.seedSuffix x
          then (1 : ℚ) else 0)) := by
        rw [mean_finsum13]
        apply Finset.sum_congr rfl
        intro x _
        exact mean_finsum13 _ _
    _ ≤ ∑ x ∈ keys.toFinset, ∑ p ∈ TT3.leaves.toFinset, 1 / (2 : ℚ) ^ 256 := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro p hp
        have hlt := TT3_leaves_lt p (List.mem_toFinset.mp hp)
        simp only [dif_pos hlt]
        exact coord_guess ⟨p, hlt⟩ _
    _ ≤ ((keys.length : ℚ) * 262144) / (2 : ℚ) ^ 256 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have c1 : ((keys.toFinset.card : ℚ)) ≤ keys.length :=
          Nat.cast_le.mpr (List.toFinset_card_le _)
        have c2 : ((TT3.leaves.toFinset.card : ℚ)) ≤ 262144 := by
          have := List.toFinset_card_le TT3.leaves
          rw [TT3_leaves_length] at this
          exact_mod_cast this
        have h2 : (0 : ℚ) < (2 : ℚ) ^ 256 := by positivity
        have e : (keys.toFinset.card : ℚ) * ((TT3.leaves.toFinset.card : ℚ) * (1 / 2 ^ 256)) =
            ((keys.toFinset.card : ℚ) * TT3.leaves.toFinset.card) / 2 ^ 256 := by ring
        rw [e]
        apply div_le_div_of_nonneg_right _ h2.le
        exact mul_le_mul c1 c2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-! ### The chain depends on the salts only at its own stages -/

theorem ChainL_congr (D : R3Data) (m : Nat) (σ σ' : Nat → Nat → State) :
    ∀ (k : Nat) (y : Yc) (vl : List (Bytes × State)),
      (∀ s, y.s ≤ s → s < y.s + k → σ s = σ' s) →
      ChainL D m σ k y vl = ChainL D m σ' k y vl := by
  intro k
  induction k with
  | zero => intro y vl _; simp [ChainL, IndC]
  | succ k ih =>
    intro y vl h
    have hy : σ y.s = σ' y.s := h y.s le_rfl (by omega)
    simp only [ChainL, IndC]
    refine congrArg (lazyMean _ _) (funext fun m' => ?_)
    have e := addrS_congr D m σ σ' y m'.2 hy
    have hh : hitJ σ y m' vl = hitJ σ' y m' vl := by unfold hitJ; rw [hy]
    rw [hh]
    congr 1
    have := mean_samples_rw TT3 (addrS D m σ y m'.2) (addrS D m σ' y m'.2) e
      (fun a s => IndC D.tag TT3 (midC D m) (addrS D m σ) updC (hitJ σ) k
        (updC y m' (logT D.tag a emptyT TT3 s, PartialTree.root a emptyT TT3 s))
        (vl ++ m'.1 ++ logT D.tag a emptyT TT3 s))
    refine this.trans ?_
    apply mean_congr
    intro s
    have hs : ∀ l, (updC y m' l).s = y.s + 1 := fun l => rfl
    exact ih _ _ (fun s' h1 h2 => by
      rw [hs] at h1 h2
      exact h s' (by omega) (by omega))

/-! ### The bound -/

/-- `Bk n k`: the sum over the `k` stages of `(n + j * 2^19 + 1) * 2^18 / 2^256`. -/
def Bk (n : Nat) : Nat → ℚ
  | 0 => 0
  | k + 1 => (((n : ℚ) + 1) * 262144) / (2 : ℚ) ^ 256 + Bk (n + 524288) k

theorem Bk_nonneg (k : Nat) : ∀ n, 0 ≤ Bk n k := by
  induction k with
  | zero => intro n; simp [Bk]
  | succ k ih =>
    intro n
    simp only [Bk]
    have := ih (n + 524288)
    positivity

theorem Bk_mono (k : Nat) : ∀ {n n' : Nat}, n ≤ n' → Bk n k ≤ Bk n' k := by
  induction k with
  | zero => intro n n' _; simp [Bk]
  | succ k ih =>
    intro n n' h
    simp only [Bk]
    have h1 : (((n : ℚ) + 1) * 262144) / (2 : ℚ) ^ 256 ≤ (((n' : ℚ) + 1) * 262144) / (2 : ℚ) ^ 256 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (n : ℚ) ≤ n' := by exact_mod_cast h
      nlinarith
    exact add_le_add h1 (ih (by omega))

theorem cache_len (vl : List (Bytes × State)) (n : Nat) (hn : vl.length ≤ n)
    (m1 : List (Bytes × State)) (hm : m1.length ≤ 1) (a : Nat → Bytes)
    (s : PartialTree.Samples a emptyT TT3) (τ : Fin 256) :
    (vl ++ m1 ++ logT τ a emptyT TT3 s).length ≤ n + 524288 := by
  rw [List.length_append, List.length_append, logT_length, TT3_cells]
  omega

/-- The mass of the leaf-cache chain over uniform independent salts. -/
theorem chain_mass (D : R3Data) (m : Nat) :
    ∀ (k s0 : Nat) (y : Yc) (vl : List (Bytes × State)) (n : Nat),
      y.s = s0 → vl.length ≤ n →
      mean (fun ω : Fin k → Om1 => ChainL D m (salS s0 ω) k y vl) ≤ Bk n k := by
  intro k
  induction k with
  | zero =>
    intro s0 y vl n _ _
    simp [ChainL, IndC, Bk, mean_const]
  | succ k ih =>
    intro s0 y vl n hy hn
    rw [AspisRR.Round102.mean_fin_succ]
    let ωr : Fin k → Om1 := fun _ _ => 0
    have key : ∀ ω0 : Om1,
        mean (fun ω' : Fin k → Om1 =>
          ChainL D m (salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1)) (k + 1) y vl) ≤
        lazyMean (midC D m y) (Round167.cacheWrites vl emptyT) (fun m' =>
          hitJ (salS s0 (Fin.cons ω0 ωr : Fin (k + 1) → Om1)) y m' vl + Bk (n + 524288) k) := by
      intro ω0
      obtain ⟨σ0, hσ0⟩ : ∃ σ0 : Nat → Nat → State, σ0 = salS s0 (Fin.cons ω0 ωr : Fin (k + 1) → Om1) :=
        ⟨_, rfl⟩
      rw [← hσ0]
      have step1 : ∀ ω' : Fin k → Om1,
          ChainL D m (salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1)) (k + 1) y vl =
          lazyMean (midC D m y) (Round167.cacheWrites vl emptyT) (fun m' =>
            hitJ σ0 y m' vl +
            mean (fun s : PartialTree.Samples (addrS D m σ0 y m'.2) emptyT TT3 =>
              ChainL D m (salS (s0 + 1) ω')  k
                (updC y m' (logT D.tag (addrS D m σ0 y m'.2) emptyT TT3 s,
                  PartialTree.root (addrS D m σ0 y m'.2) emptyT TT3 s))
                (vl ++ m'.1 ++ logT D.tag (addrS D m σ0 y m'.2) emptyT TT3 s))) := by
        intro ω'
        simp only [ChainL, IndC]
        refine congrArg (lazyMean _ _) (funext fun m' => ?_)
        have hσ : salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1) y.s = σ0 y.s := by
          funext p
          rw [hσ0, hy, salS_head, salS_head]
        have e := addrS_congr D m _ _ y m'.2 hσ
        have hh : hitJ (salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1)) y m' vl = hitJ σ0 y m' vl := by
          unfold hitJ; rw [hσ]
        rw [hh]
        congr 1
        have := mean_samples_rw TT3 _ _ e
          (fun a s => IndC D.tag TT3 (midC D m)
            (addrS D m (salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1))) updC
            (hitJ (salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1))) k
            (updC y m' (logT D.tag a emptyT TT3 s, PartialTree.root a emptyT TT3 s))
            (vl ++ m'.1 ++ logT D.tag a emptyT TT3 s))
        refine this.trans ?_
        apply mean_congr
        intro s
        have hs : ∀ l, (updC y m' l).s = y.s + 1 := fun l => rfl
        exact ChainL_congr D m _ _ k _ _ (fun s' h1 h2 => by
          rw [hs] at h1 h2
          funext p
          exact salS_tail s0 ω0 ω' s' p (by omega))
      calc mean (fun ω' : Fin k → Om1 =>
            ChainL D m (salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1)) (k + 1) y vl)
          = mean (fun ω' : Fin k → Om1 =>
              lazyMean (midC D m y) (Round167.cacheWrites vl emptyT) (fun m' =>
                hitJ σ0 y m' vl +
                mean (fun s : PartialTree.Samples (addrS D m σ0 y m'.2) emptyT TT3 =>
                  ChainL D m (salS (s0 + 1) ω') k
                    (updC y m' (logT D.tag (addrS D m σ0 y m'.2) emptyT TT3 s,
                      PartialTree.root (addrS D m σ0 y m'.2) emptyT TT3 s))
                    (vl ++ m'.1 ++ logT D.tag (addrS D m σ0 y m'.2) emptyT TT3 s)))) :=
            mean_congr (fun ω' => step1 ω')
        _ = lazyMean (midC D m y) (Round167.cacheWrites vl emptyT) (fun m' =>
              mean (fun ω' : Fin k → Om1 =>
                hitJ σ0 y m' vl +
                mean (fun s : PartialTree.Samples (addrS D m σ0 y m'.2) emptyT TT3 =>
                  ChainL D m (salS (s0 + 1) ω') k
                    (updC y m' (logT D.tag (addrS D m σ0 y m'.2) emptyT TT3 s,
                      PartialTree.root (addrS D m σ0 y m'.2) emptyT TT3 s))
                    (vl ++ m'.1 ++ logT D.tag (addrS D m σ0 y m'.2) emptyT TT3 s)))) :=
            (lazyMean_mean (midC D m y) (Round167.cacheWrites vl emptyT)
              (fun (ω' : Fin k → Om1) (m' : View Bytes State State) =>
                hitJ σ0 y m' vl +
                mean (fun s : PartialTree.Samples (addrS D m σ0 y m'.2) emptyT TT3 =>
                  ChainL D m (salS (s0 + 1) ω') k
                    (updC y m' (logT D.tag (addrS D m σ0 y m'.2) emptyT TT3 s,
                      PartialTree.root (addrS D m σ0 y m'.2) emptyT TT3 s))
                    (vl ++ m'.1 ++ logT D.tag (addrS D m σ0 y m'.2) emptyT TT3 s)))).symm
        _ ≤ _ := by
          apply lazyMean_mono_len
          intro v hv
          rw [mean_add13, mean_const]
          have hcomm := mean_comm (fun (ω' : Fin k → Om1)
              (s : PartialTree.Samples (addrS D m σ0 y v.2) emptyT TT3) =>
            ChainL D m (salS (s0 + 1) ω') k
              (updC y v (logT D.tag (addrS D m σ0 y v.2) emptyT TT3 s,
                PartialTree.root (addrS D m σ0 y v.2) emptyT TT3 s))
              (vl ++ v.1 ++ logT D.tag (addrS D m σ0 y v.2) emptyT TT3 s))
          have inner : mean (fun ω' : Fin k → Om1 =>
              mean (fun s : PartialTree.Samples (addrS D m σ0 y v.2) emptyT TT3 =>
                ChainL D m (salS (s0 + 1) ω') k
                  (updC y v (logT D.tag (addrS D m σ0 y v.2) emptyT TT3 s,
                    PartialTree.root (addrS D m σ0 y v.2) emptyT TT3 s))
                  (vl ++ v.1 ++ logT D.tag (addrS D m σ0 y v.2) emptyT TT3 s))) ≤
              Bk (n + 524288) k := by
            rw [hcomm]
            calc _ ≤ mean (fun _ : PartialTree.Samples (addrS D m σ0 y v.2) emptyT TT3 =>
                  Bk (n + 524288) k) := by
                  apply FS.mean_mono
                  intro s
                  exact ih (s0 + 1) _ _ (n + 524288) (by simp [updC, hy])
                    (cache_len vl n hn v.1 hv _ s D.tag)
              _ = _ := mean_const _
          linarith
    calc mean (fun ω0 : Om1 => mean (fun ω' : Fin k → Om1 =>
          ChainL D m (salS s0 (Fin.cons ω0 ω' : Fin (k + 1) → Om1)) (k + 1) y vl))
        ≤ mean (fun ω0 : Om1 =>
            lazyMean (midC D m y) (Round167.cacheWrites vl emptyT) (fun m' =>
              hitJ (salS s0 (Fin.cons ω0 ωr : Fin (k + 1) → Om1)) y m' vl + Bk (n + 524288) k)) :=
          FS.mean_mono key
      _ = lazyMean (midC D m y) (Round167.cacheWrites vl emptyT) (fun m' =>
            mean (fun ω0 : Om1 =>
              hitJ (salS s0 (Fin.cons ω0 ωr : Fin (k + 1) → Om1)) y m' vl + Bk (n + 524288) k)) :=
          (lazyMean_mean (midC D m y) (Round167.cacheWrites vl emptyT)
            (fun (ω0 : Om1) (m' : View Bytes State State) =>
              hitJ (salS s0 (Fin.cons ω0 ωr : Fin (k + 1) → Om1)) y m' vl + Bk (n + 524288) k)).symm
      _ ≤ lazyMean (midC D m y) (Round167.cacheWrites vl emptyT) (fun _ =>
            (((n : ℚ) + 1) * 262144) / (2 : ℚ) ^ 256 + Bk (n + 524288) k) := by
          apply lazyMean_mono_len
          intro v hv
          rw [mean_add13, mean_const]
          have hf : ∀ ω0 : Om1, salS s0 (Fin.cons ω0 ωr : Fin (k + 1) → Om1) y.s =
              (fun p => if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0) := by
            intro ω0
            rw [hy]
            funext p
            exact salS_head s0 ω0 ωr p
          have h1 : mean (fun ω0 : Om1 => hitJ (salS s0 (Fin.cons ω0 ωr : Fin (k + 1) → Om1)) y v vl) ≤
              (((n : ℚ) + 1) * 262144) / (2 : ℚ) ^ 256 := by
            have e : (fun ω0 : Om1 => hitJ (salS s0 (Fin.cons ω0 ωr : Fin (k + 1) → Om1)) y v vl) =
                fun ω0 : Om1 => if SaltHit TT3 (fun p => if hp : p < 262144 then ω0 ⟨p, hp⟩ else 0)
                  ((vl ++ v.1).map Prod.fst) then (1 : ℚ) else 0 := by
              funext ω0
              unfold hitJ
              rw [hf ω0]
            rw [e]
            refine le_trans (one_stage _) ?_
            apply div_le_div_of_nonneg_right _ (by positivity)
            have : ((vl ++ v.1).map Prod.fst).length ≤ n + 1 := by
              rw [List.length_map, List.length_append]; omega
            have h2 : (((vl ++ v.1).map Prod.fst).length : ℚ) ≤ (n : ℚ) + 1 := by exact_mod_cast this
            nlinarith
          linarith
      _ = _ := FS.lazyMean_const _ _ _

#print axioms ChainL_congr
#print axioms one_stage
#print axioms chain_mass
#print axioms salS_head
end AspisRR.RoundSalt13
end
