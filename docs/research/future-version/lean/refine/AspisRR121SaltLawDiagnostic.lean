import AspisRR120AliasDesign
import AspisRR102ReservedSampling

/-! Round 121: the requested pointwise conditional conclusion does not follow
from a fresh seed at the attempt cut. This file does not replace that target
by an averaged or good-history statement. All probability kernels are finite. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round121
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

/-- PE:349-357 and 391-397: a 32-byte seed, hence 256 bits. -/
def seedWidth : Nat := 8 * 32
abbrev Seed := Fin (2 ^ seedWidth)
/-- P includes all earlier draws, attempts, calls and secrets at the SEED cut.
This is E3' of HW-SPEC section 13, not the note-salt premise K2. -/
def CoinLawE3 {P : Type} (law : P → (Seed → ℚ) → ℚ) : Prop :=
  ∀ context score, law context score = mean score

theorem coinLawE3_satisfier {P : Type} :
    CoinLawE3 (fun (_ : P) score => mean score) := by
  intro _ _; rfl

theorem coinLawE3_violator :
    ¬ CoinLawE3 (fun (_ : Unit) score => score 0) := by
  intro h
  have bad := h () (fun s => if s = 0 then (1 : ℚ) else 0)
  norm_num [mean, seedWidth] at bad

/-- Source-shape mirror; no dependency on the privacy lane's retired objects.
Cross references: HonestPrelude at 48fc248ffae:59-81,257,260;
CarrierFacts at 4c8cb2045cb:salt_seed_injective (line 95 at that revision).
The index is a Rust u32 and the seed is exactly 32 bytes. -/
def ascii (s : String) : Bytes := s.toUTF8.toList.map fun b =>
  ⟨b.toNat % 256, Nat.mod_lt _ (by omega)⟩
def le32 (i : Fin (2^32)) : Bytes := (List.range 4).map fun j =>
  ⟨i.val / 256^j % 256, Nat.mod_lt _ (by omega)⟩
def bindingFrame (precommit digest nonce : State) : Bytes :=
  ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" ++ bytes precommit ++
  AspisRR.Fixed.contextBytes digest nonce ++
  ascii "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203"
def saltFrame (binding nonce : State) (tag : Fin 256) (i : Fin (2^32))
    (seed : State) : Bytes :=
  ascii "aspis:state-only:private-leaf-salt:v1" ++ bytes binding ++ bytes nonce ++
  [tag] ++ le32 i ++ bytes seed
/-- Each salt iteration re-reads the attempt binding, including cached hits. -/
def saltDraw (precommit digest nonce seed : State) (tag : Fin 256)
    (i : Fin (2^32)) : Program Bytes State State :=
  .ask (bindingFrame precommit digest nonce) fun binding =>
    .ask (saltFrame binding nonce tag i seed) fun salt => .done salt

/-- The valid fresh-cell application of round 102. Its freshness premise is
not established by E3' at every later conditioned salt history. -/
theorem fresh_salt_presample (p : Program Bytes State State)
    (t : Table Bytes State) (binding nonce seed : State) (tag : Fin 256)
    (i : Fin (2^32)) (fresh : t (saltFrame binding nonce tag i seed) = none)
    (score : View Bytes State State → ℚ) :
    lazyMean p t score = mean (fun a =>
      lazyMean p (put t (saltFrame binding nonce tag i seed) a) score) :=
  Round102.presample_cell p t _ fresh score

/-- One distinguished seed has two cached outputs, both equal to zero.
For every other seed the two distinct salt cells have independent uniform
answers x,y. All three arguments are sampled independently and uniformly.
This is the exact lazy-oracle kernel after fixing the two cached answers. -/
def outputs {N : Nat} [NeZero N] (s x y : Fin N) : Fin N × Fin N :=
  if s = 0 then (0,0) else (x,y)
def historyMass {N : Nat} [NeZero N] : ℚ :=
  mean (fun s : Fin N => mean (fun x : Fin N => mean (fun y : Fin N =>
    if (outputs s x y).1 = 0 then (1 : ℚ) else 0)))
def jointMass {N : Nat} [NeZero N] : ℚ :=
  mean (fun s : Fin N => mean (fun x : Fin N => mean (fun y : Fin N =>
    if (outputs s x y).1 = 0 ∧ (outputs s x y).2 = 0 then (1 : ℚ) else 0)))

private theorem branch_mean {N : Nat} [NeZero N] (a b : ℚ) :
    mean (fun s : Fin N => if s = 0 then a else b) = b + (a-b)/(N : ℚ) := by
  have eq : (fun s : Fin N => if s = 0 then a else b) =
      (fun s => b + if s = 0 then a-b else 0) := by
    funext s; split <;> simp_all
  rw [eq]
  simp [mean, Finset.sum_add_distrib]
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hn]

theorem history_mass {N : Nat} [NeZero N] :
    historyMass (N := N) = 1/(N:ℚ) + (1-1/(N:ℚ))/(N:ℚ) := by
  unfold historyMass
  have eq : ∀ s x y : Fin N, (outputs s x y).1 = 0 ↔ s = 0 ∨ x = 0 := by
    intro s x y; by_cases h : s = 0 <;> simp [outputs,h]
  simp_rw [eq]
  have eq2 : ∀ s : Fin N,
      mean (fun x : Fin N => mean (fun _y : Fin N =>
        if s = 0 ∨ x = 0 then (1:ℚ) else 0)) =
      if s = 0 then 1 else 1/(N:ℚ) := by
    intro s; by_cases h : s = 0
    · simp [h,mean_const]
    · simp only [h, false_or, mean_const, ite_false]
      simp [mean]
  simp_rw [eq2]
  exact branch_mean _ _

theorem joint_mass {N : Nat} [NeZero N] :
    jointMass (N := N) = 1/(N:ℚ)^2 + (1-1/(N:ℚ)^2)/(N:ℚ) := by
  unfold jointMass
  have eq : ∀ s x y : Fin N,
      ((outputs s x y).1 = 0 ∧ (outputs s x y).2 = 0) ↔
      s = 0 ∨ (x = 0 ∧ y = 0) := by
    intro s x y; by_cases h : s = 0 <;> simp [outputs,h]
  simp_rw [eq]
  have eq2 : ∀ s : Fin N,
      mean (fun x : Fin N => mean (fun y : Fin N =>
        if s = 0 ∨ (x = 0 ∧ y = 0) then (1:ℚ) else 0)) =
      if s = 0 then 1 else 1/(N:ℚ)^2 := by
    intro s; by_cases h : s = 0
    · simp [h,mean_const]
    · simp only [h, false_or, ite_false]
      have inner : ∀ x : Fin N,
          mean (fun y : Fin N => if x = 0 ∧ y = 0 then (1:ℚ) else 0) =
          if x = 0 then 1/(N:ℚ) else 0 := by
        intro x; by_cases hx : x = 0
        · simp [hx,mean]
        · simp [hx,mean_const]
      simp_rw [inner]
      simp [mean]
      ring
  simp_rw [eq2]
  exact branch_mean _ _

/-- Positive-probability history, so this is ordinary conditioning, not a
zero-mass counterexample. The seed was uniform before the first output. -/
theorem history_positive {N : Nat} [NeZero N] : 0 < historyMass (N := N) := by
  rw [history_mass]
  have hn : (1:ℚ) ≤ N := by exact_mod_cast NeZero.pos N
  have hp : (0:ℚ) < N := lt_of_lt_of_le (by norm_num) hn
  have hi : 1/(N:ℚ) ≤ 1 := (div_le_one hp).2 hn
  positivity

/-- Even allowing eight counted reads, the pointwise conditional bound
1/N + reads/N fails. This uses a symbolic N, never a huge oracle table. -/
theorem conditional_bound_fails {N : Nat} [NeZero N] (large : 32 ≤ N) :
    1/(N:ℚ) + 8/(N:ℚ) < jointMass (N := N) / historyMass (N := N) := by
  apply (lt_div_iff₀ history_positive).2
  rw [history_mass,joint_mass]
  have hn : (32:ℚ) ≤ N := by exact_mod_cast large
  have hp : (0:ℚ) < N := by linarith
  field_simp
  nlinarith [sq_nonneg ((N:ℚ)-16)]

theorem actual_width_conditional_failure :
    1/(2:ℚ)^seedWidth + 8/(2:ℚ)^seedWidth <
      jointMass (N := 2^seedWidth) / historyMass (N := 2^seedWidth) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (conditional_bound_fails (N := 2^seedWidth) (by norm_num [seedWidth]))

/-- Conditional expectation after observing the first output equal to zero. -/
def conditionalLaw {N : Nat} [NeZero N] (_ : Unit) (score : Fin N → ℚ) : ℚ :=
  mean (fun s : Fin N => mean (fun x : Fin N => mean (fun y : Fin N =>
    if (outputs s x y).1 = 0 then score (outputs s x y).2 else 0))) /
      historyMass (N := N)

theorem conditional_at_zero {N : Nat} [NeZero N] :
    conditionalLaw (N := N) () (fun b => if (0 : Fin N) = b then 1 else 0) =
      jointMass (N := N) / historyMass (N := N) := by
  unfold conditionalLaw jointMass
  congr 1
  apply mean_congr; intro s
  apply mean_congr; intro x
  apply mean_congr; intro y
  by_cases h : (outputs s x y).1 = 0 <;> simp [h, eq_comm]

theorem adaptive_minEntropy_failure :
    ¬ Round120.AdaptiveSaltMinEntropy (conditionalLaw (N := 2^seedWidth))
      (1/(2:ℚ)^seedWidth + 8/(2:ℚ)^seedWidth) := by
  intro bound
  have atZero := bound () 0
  rw [conditional_at_zero] at atZero
  exact (not_le_of_gt actual_width_conditional_failure) atZero

#print axioms coinLawE3_satisfier
#print axioms coinLawE3_violator
#print axioms fresh_salt_presample
#print axioms history_mass
#print axioms joint_mass
#print axioms history_positive
#print axioms conditional_bound_fails
#print axioms actual_width_conditional_failure
#print axioms conditional_at_zero
#print axioms adaptive_minEntropy_failure
end AspisRR.Round121
end
