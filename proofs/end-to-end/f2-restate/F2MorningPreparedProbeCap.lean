import F2MorningPreparedHOut

/-! Uniformly bound the reduction on arbitrary challenge answers.
A transcript within the original count is reproduced exactly. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.F2Count (Point)
open AspisE2E.WitnessHardnessN1 (Key)

variable {R : Type}

/-- The budget belongs to the reduction's oracle program. It does not
truncate a real campaign whose counted trace fits that budget. -/
def capQueries (fallback : R) : Nat → KQ R → KQ R
  | _, .ret r => .ret r
  | 0, .query _ _ => .ret fallback
  | n+1, .query q next => .query q fun a => capQueries fallback n (next a)

theorem capQueries_count (F : Point → Key) (fallback : R) (n : Nat) (p : KQ R) :
    (qs F (capQueries fallback n p)).length ≤ n := by
  induction p generalizing n with
  | ret => simp only [capQueries, qs, List.length_nil, Nat.zero_le]
  | query q next ih =>
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      simp only [capQueries, qs, List.length_cons, Nat.succ_le_succ_iff]
      exact ih (F q) n

theorem capQueries_exact (F : Point → Key) (fallback : R) (n : Nat) (p : KQ R)
    (h : (qs F p).length ≤ n) :
    run F (capQueries fallback n p) = run F p ∧ qs F (capQueries fallback n p) = qs F p := by
  induction p generalizing n with
  | ret => simp only [capQueries, and_self]
  | query q next ih =>
    cases n with
    | zero =>
      simp only [qs, List.length_cons] at h
      omega
    | succ n =>
      simp only [qs, List.length_cons, Nat.succ_le_succ_iff] at h
      obtain ⟨he,hq⟩ := ih (F q) n h
      simp only [capQueries, run, qs, he, hq, and_self]

/-- A single public QAlg admits the same cutoff for every ideal response. -/
def cappedPreparedProbeQAlg {Aux : Type} (plan : Aux → PreparedWalletPlan)
    (probe : Aux → List Key → KQ (Option (Key × List Answer))) (N : Nat) : QAlg Aux :=
  preparedProbeQAlg plan (fun a nfs => capQueries none N (probe a nfs))

theorem cappedPreparedProbeQAlg_count {Aux : Type} (plan : Aux → PreparedWalletPlan)
    (probe : Aux → List Key → KQ (Option (Key × List Answer))) (N : Nat) :
    (cappedPreparedProbeQAlg plan probe N).QCountLe N := by
  intro a _ nfs F
  change (qs F ((capQueries none N (probe a nfs)).map resultKey)).length ≤ N
  rw [qs_map]
  exact capQueries_count F none N _

theorem cappedPreparedProbeQAlg_output {Aux : Type} (plan : Aux → PreparedWalletPlan)
    (probe : Aux → List Key → KQ (Option (Key × List Answer))) (key : Key) (a : Aux) (N : Nat)
    (h : (qs realKDF (probe a ((plan a).salts.map (R0P.nullifierHash key)))).length ≤ N) :
    ((cappedPreparedProbeQAlg plan probe N).toAlg.output key a).1 =
      ((preparedProbeQAlg plan probe).toAlg.output key a).1 := by
  unfold cappedPreparedProbeQAlg
  rw [preparedProbeQAlg_output, preparedProbeQAlg_output]
  rw [(capQueries_exact realKDF none N _ h).1]

#print axioms capQueries_exact
#print axioms cappedPreparedProbeQAlg_count
#print axioms cappedPreparedProbeQAlg_output
end AspisE2E.F2Morning.Probe
