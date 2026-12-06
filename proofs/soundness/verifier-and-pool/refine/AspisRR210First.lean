import AspisRR210Dict

/-! Round 210, item 2 (generic part and the first stage): the first-danger coupling.

Round 167's `firstUnsafe`, `firstUnsafe_lazyMean_eq` and `firstUnsafe_detect_law` give, for
two tables that agree off a set of inputs `danger`, the same law of the stopped program. This
module states the consequence for the mass of the danger event itself and instantiates the
set `danger` with `DangerN` of round 210's dictionary:

* `danger_mass_agree`: for every program `p` and tables `t`, `u` that agree off `danger`, the
  mass of "some query of the log is a danger input" is the same on `t` and on `u`;
* `lazy_le_danger_mass`: a score between `0` and the danger indicator of the log is at most
  the danger mass on the other table;
* `agree_cacheWrites_both`, `agree_cacheWrites_danger`: agreement off `danger` is kept when
  the same entries are written into both tables, and when entries whose addresses are all
  danger inputs are written into one;
* `staged_none_off_danger`: the staged table `stagedTau (tauX x) x.2.2.1` has no entry at a
  key that is not a danger input of `x` (the census of the staged table: derivation addresses
  by `dict_derivation`, hidden leaf addresses by `dict_hidden`);
* `first_stage_danger_agree`: for every program `p`, the danger mass of `p` on the staged table
  equals its danger mass on the empty table;
* `terminal_first_bad_danger`: a terminal read that supplies a hidden label is a danger input.

Not covered: the programs of the chain (the honest sampler reads derivation addresses and the
published code reads the leaf addresses at positions 0 and 1, both private keys) are not
erased here, and the tree logs written into the cache are not yet shown to have danger
addresses. Nothing here constrains what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round210
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The mass of the danger event of the log is the same on two tables that agree off `danger`. -/
theorem danger_mass_agree {O : Type} (danger : Bytes → Prop) (p : Program Bytes State O)
    (t u : Table Bytes State) (agree : ∀ input, ¬ danger input → t input = u input) :
    lazyMean p t (fun r => if ∃ input answer, (input, answer) ∈ r.1 ∧ danger input
      then (1 : ℚ) else 0) =
    lazyMean p u (fun r => if ∃ input answer, (input, answer) ∈ r.1 ∧ danger input
      then (1 : ℚ) else 0) := by
  rw [Round167.firstUnsafe_detect_law, Round167.firstUnsafe_detect_law]
  exact Round167.firstUnsafe_lazyMean_eq danger p t u agree _

/-- A score that is nonnegative and at most the danger indicator of the log has mass at most
the danger mass on any table that agrees with the first off `danger`. -/
theorem lazy_le_danger_mass {O : Type} (danger : Bytes → Prop) (p : Program Bytes State O)
    (t u : Table Bytes State) (agree : ∀ input, ¬ danger input → t input = u input)
    (F : View Bytes State O → ℚ)
    (hF : ∀ r, F r ≤ if ∃ input answer, (input, answer) ∈ r.1 ∧ danger input
      then (1 : ℚ) else 0) :
    lazyMean p t F ≤
      lazyMean p u (fun r => if ∃ input answer, (input, answer) ∈ r.1 ∧ danger input
        then (1 : ℚ) else 0) := by
  rw [← danger_mass_agree danger p t u agree]
  exact FS.lazyMean_mono _ _ hF

theorem agree_cacheWrites_both (danger : Bytes → Prop) (L : List (Bytes × State))
    (t u : Table Bytes State) (agree : ∀ input, ¬ danger input → t input = u input) :
    ∀ input, ¬ danger input →
      Round167.cacheWrites L t input = Round167.cacheWrites L u input := by
  induction L generalizing t u with
  | nil => exact agree
  | cons e L ih =>
    refine ih _ _ (fun input safe => ?_)
    by_cases same : input = e.1
    · simp only [put, if_pos same]
    · simp only [put, if_neg same, agree input safe]

theorem agree_cacheWrites_danger (danger : Bytes → Prop) (L : List (Bytes × State))
    (hL : ∀ e ∈ L, danger e.1) (t u : Table Bytes State)
    (agree : ∀ input, ¬ danger input → t input = u input) :
    ∀ input, ¬ danger input → Round167.cacheWrites L t input = u input := by
  intro input safe
  rw [Round167.cacheWrites_safe danger L t hL input safe, agree input safe]

/-- The staged table has no entry outside the danger inputs of `x`. -/
theorem staged_none_off_danger {n : Nat} {T : Round176.HashTree} (x : XN n T) (k : Bytes)
    (hk : ¬ DangerN T x k) : stagedTau (tauX x) x.2.2.1 k = none := by
  unfold stagedTau stagedT
  rw [Round102.install_outside _ _ _ _ (fun j h => hk (by rw [← h]; exact dict_hidden x j))]
  rw [Round102.install_outside _ _ _ _ (fun c h => hk (by
    rw [← h]; exact dict_derivation x (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2.val))]
  rfl

theorem staged_agree_empty {n : Nat} {T : Round176.HashTree} (x : XN n T) :
    ∀ input, ¬ DangerN T x input →
      stagedTau (tauX x) x.2.2.1 input = (emptyTable : Table Bytes State) input :=
  fun input hk => staged_none_off_danger x input hk

/-- First stage: the danger mass of any program on the staged table is its danger mass on the
empty table. -/
theorem first_stage_danger_agree {O : Type} {n : Nat} {T : Round176.HashTree} (x : XN n T)
    (p : Program Bytes State O) :
    lazyMean p (stagedTau (tauX x) x.2.2.1) (fun r =>
      if ∃ input answer, (input, answer) ∈ r.1 ∧ DangerN T x input then (1 : ℚ) else 0) =
    lazyMean p emptyTable (fun r =>
      if ∃ input answer, (input, answer) ∈ r.1 ∧ DangerN T x input then (1 : ℚ) else 0) :=
  danger_mass_agree (DangerN T x) p _ _ (staged_agree_empty x)

/-- A terminal read that supplies a hidden label of `x` is a danger input of `x`. -/
theorem terminal_first_bad_danger {n : Nat} {T : Round176.HashTree} (x : XN n T)
    (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (h : terminalFirstBadN x.2.2.1 D z) :
    ∃ input answer, (input, answer) ∈ (Round64.terminal D z).1 ∧ DangerN T x input := by
  obtain ⟨input, answer, mem, j, hj⟩ := h
  exact ⟨input, answer, mem, Or.inl ⟨j, hj⟩⟩

#print axioms danger_mass_agree
#print axioms lazy_le_danger_mass
#print axioms agree_cacheWrites_both
#print axioms agree_cacheWrites_danger
#print axioms staged_none_off_danger
#print axioms first_stage_danger_agree
#print axioms terminal_first_bad_danger
end AspisRR.Round210
end
