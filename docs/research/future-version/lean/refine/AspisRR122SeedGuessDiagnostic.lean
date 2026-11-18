import AspisRR121SaltLawDiagnostic

/-! Round 122 statement audit. Non-honest avoidance is weaker than table
freshness: two independently seeded honest attempts can share an address.
No conclusion about the pinned client's global nonce discipline is made. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round122
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

inductive ReadOrigin where
  | honest | adversary | sampler
  deriving DecidableEq

/-- Includes non-honest reads before OR after the honest derivation, and
all attempts (including ones later aborted). No conditioning is performed. -/
def SeedGuess {I : Type} (reads : List (ReadOrigin × I))
    (honestInputs : List I) : Prop :=
  ∃ origin input, (origin,input) ∈ reads ∧ origin ≠ .honest ∧ input ∈ honestInputs

theorem no_nonhonest_no_guess {I : Type} (inputs : List I) (targets : List I) :
    ¬ SeedGuess (inputs.map (fun i => (ReadOrigin.honest,i))) targets := by
  rintro ⟨origin,input,mem,nonhonest,_⟩
  obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
  cases eq
  exact nonhonest rfl

/-- The two reads are in DIFFERENT attempts; s and t below are independent
uniform seeds. Their public salt-frame prefix is fixed and shared. Using the
seed itself as the address is an injective encoding of that fixed prefix. -/
def honestPair {N : Nat} (s t : Fin N) : Program (Fin N) (Fin N) (Fin N × Fin N) :=
  .ask s (fun x => .ask t (fun y => .done (x,y)))

def realMass {N : Nat} [NeZero N] : ℚ :=
  mean (fun s : Fin N => mean (fun t : Fin N =>
    lazyMean (honestPair s t) (fun _ => none)
      (fun r => if r.2.1 = r.2.2 then 1 else 0)))

def idealMass {N : Nat} [NeZero N] : ℚ :=
  mean (fun x : Fin N => mean (fun y : Fin N =>
    if x = y then 1 else 0))

/-- Exact memoized semantics, not an assumed coupling kernel. -/
theorem pair_mass {N : Nat} [NeZero N] (s t : Fin N) :
    lazyMean (honestPair s t) (fun _ => none)
      (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) =
      if s = t then 1 else 1 / (N : ℚ) := by
  by_cases eq : s = t
  · subst t
    simp [honestPair,lazyMean,put,mean_const]
  · simp [honestPair,lazyMean,put,eq,Ne.symm eq,mean]

theorem real_mass {N : Nat} [NeZero N] :
    realMass (N := N) = 1/(N : ℚ) + (1-1/(N : ℚ))/(N : ℚ) := by
  unfold realMass
  simp_rw [pair_mass]
  have inner : ∀ s : Fin N, mean (fun t : Fin N =>
      if s = t then (1 : ℚ) else 1/(N : ℚ)) =
      1/(N : ℚ) + (1-1/(N : ℚ))/(N : ℚ) := by
    intro s
    have eq : (fun t : Fin N => if s = t then (1 : ℚ) else 1/(N : ℚ)) =
        (fun t => 1/(N : ℚ) + if s = t then 1-1/(N : ℚ) else 0) := by
      funext t; split <;> simp_all
    rw [eq]
    simp [mean,Finset.sum_add_distrib]
    field_simp
  simp only [inner,mean_const]

theorem ideal_mass {N : Nat} [NeZero N] :
    idealMass (N := N) = 1/(N : ℚ) := by
  simp [idealMass,mean]

/-- Strict UNCONDITIONED law separation. No posterior is used. -/
theorem hop_fails {N : Nat} [NeZero N] (large : 2 ≤ N) :
    idealMass (N := N) < realMass (N := N) := by
  rw [ideal_mass,real_mass]
  have hn : (1 : ℚ) < N := by exact_mod_cast large
  have hp : (0 : ℚ) < N := lt_trans (by norm_num) hn
  have hi : 1/(N : ℚ) < 1 := (div_lt_one hp).2 hn
  have : 0 < (1-1/(N : ℚ))/(N : ℚ) := div_pos (sub_pos.mpr hi) hp
  linarith

theorem actual_width_hop_fails :
    idealMass (N := 2^Round121.seedWidth) < realMass (N := 2^Round121.seedWidth) :=
  hop_fails (by norm_num [Round121.seedWidth])

/-- Both draws in realMass have exactly E3's conditional seed law: the
second context may include the first seed and all of the first attempt. -/
theorem e3_at_both_cuts :
    Round121.CoinLawE3 (fun (_ : Unit) score => mean score) ∧
    Round121.CoinLawE3 (fun (_ : Round121.Seed × Round121.Seed) score => mean score) :=
  ⟨Round121.coinLawE3_satisfier,Round121.coinLawE3_satisfier⟩

/-- Even a table containing an earlier HONEST answer violates the exact
fresh-cell premise of round 102. Non-honest avoidance does not fix this. -/
theorem honest_cache_not_fresh {N : Nat} (s x : Fin N) :
    put (fun _ : Fin N => none) s x s ≠ none := by
  simp [put]

/-- The bad event has ZERO mass in the counterexample. In particular its
requested bound holds at Q_H=Q_S=0 and A=2, yet the hop still fails. -/
theorem seedGuess_mass_zero {N : Nat} [NeZero N] :
    mean (fun s : Fin N => mean (fun t : Fin N =>
      if SeedGuess ([s,t].map (fun i => (ReadOrigin.honest,i))) [s,t]
        then (1 : ℚ) else 0)) = 0 := by
  simp only [if_neg (no_nonhonest_no_guess _ _),mean_const]

#print axioms no_nonhonest_no_guess
#print axioms pair_mass
#print axioms real_mass
#print axioms ideal_mass
#print axioms hop_fails
#print axioms actual_width_hop_fails
#print axioms e3_at_both_cuts
#print axioms honest_cache_not_fresh
#print axioms seedGuess_mass_zero
end AspisRR.Round122
end
