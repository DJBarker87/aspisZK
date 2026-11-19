import AspisRR171PublicationFinding

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round171
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- Independent fresh answers at every chronological node of a finite
query tree. The address carrier need not be finite. This is an explicit
finite sum, not an oracle-law assumption. -/
def renewalMean : Program I A O → (View I A O → ℚ) → ℚ
  | .done o, score => score ([],o)
  | .ask input next, score => mean (fun answer =>
      renewalMean (next answer) (fun r => score ((input,answer)::r.1,r.2)))

/-- Every logged read is fresh in its chronological cache. This predicate
is on data produced by the honest program; it is not a probability law. -/
def FreshLog : Table I A → List (I × A) → Prop
  | _, [] => True
  | t, (input,answer)::rest => t input = none ∧ FreshLog (put t input answer) rest

theorem renewalMean_const (p : Program I A O) (c : ℚ) :
    renewalMean p (fun _ => c) = c := by
  induction p with
  | done _ => rfl
  | ask input next ih => simp only [renewalMean,ih,mean_const]

theorem renewalMean_mono (p : Program I A O) (f g : View I A O → ℚ)
    (bound : ∀ r, f r ≤ g r) : renewalMean p f ≤ renewalMean p g := by
  induction p generalizing f g with
  | done _ => exact bound _
  | ask input next ih =>
    apply mean_mono
    intro answer
    exact ih answer _ _ (fun r => bound _)

/-- Exact subdistribution transport. Repeated reads and initially cached
reads are excluded on BOTH sides, rather than conditioning and renormalizing.
All remaining adaptive branches, complete logs, and outputs are retained. -/
theorem fresh_log_law (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean p t (fun r => if FreshLog t r.1 then score r else 0) =
      renewalMean p (fun r => if FreshLog t r.1 then score r else 0) := by
  induction p generalizing t score with
  | done _ => rfl
  | ask input next ih =>
    cases hit : t input with
    | some answer =>
      simp only [lazyMean,hit,renewalMean,FreshLog,Option.some_ne_none,false_and,ite_false,
        lazyMean_const,renewalMean_const,mean_const]
    | none =>
      simp only [lazyMean,hit,renewalMean,FreshLog,true_and]
      exact mean_congr (fun answer => ih answer (put t input answer) _)

/-- Corrected use of an independent product law: discard the good-branch
indicator only for a nonnegative score. There is no division by its mass,
and no second collision allowance. -/
theorem fresh_log_domination (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) (positive : ∀ r, 0 ≤ score r) :
    lazyMean p t (fun r => if FreshLog t r.1 then score r else 0) ≤
      renewalMean p score := by
  rw [fresh_log_law]
  apply renewalMean_mono
  intro r
  split
  · exact le_rfl
  · exact positive r

/-- A first fresh read excludes every later repeated occurrence of its key. -/
theorem fresh_log_no_repeat (t : Table I A) (tr : List (I × A))
    (fresh : FreshLog t tr) (input : I) (cached : t input ≠ none) :
    input ∉ tr.map Prod.fst := by
  induction tr generalizing t with
  | nil => simp
  | cons entry rest ih =>
    rcases entry with ⟨key,answer⟩
    have different : input ≠ key := by
      intro eq; subst key; exact cached fresh.1
    have keep : put t key answer input ≠ none := by
      simpa only [put,if_neg different] using cached
    simpa only [List.map_cons,List.mem_cons,not_or] using
      And.intro different (ih _ fresh.2 keep)

/-- Symbolic path criterion for the exact transport. No concrete oracle
answers or large recurrence terms are reduced. -/
theorem fresh_log_nodup (t : Table I A) (tr : List (I × A))
    (fresh : FreshLog t tr) : (tr.map Prod.fst).Nodup := by
  induction tr generalizing t with
  | nil => exact List.nodup_nil
  | cons entry rest ih =>
    rcases entry with ⟨key,answer⟩
    apply List.nodup_cons.mpr
    refine ⟨fresh_log_no_repeat _ rest fresh.2 key ?_,ih _ fresh.2⟩
    simp only [put,if_pos rfl,ne_eq,Option.some_ne_none,not_false_eq_true]

/-- The one-leaf publication has the corrected unnormalized law for EVERY
nonnegative joint observable, including a collision-exclusion indicator. -/
theorem oneLeaf_off_collision_domination
    (salt : AspisV8R19.DuplexFrames.State)
    (score : AspisV8R19.DuplexFrames.State × AspisV8R19.DuplexFrames.State → ℚ)
    (positive : ∀ r, 0 ≤ score r) :
    lazyMean (oneLeaf salt) emptyTable (fun r =>
      if r.2.1 ≠ r.2.2 then score r.2 else 0) ≤
      mean (fun label : AspisV8R19.DuplexFrames.State =>
        mean (fun root : AspisV8R19.DuplexFrames.State => score (label,root))) := by
  rw [oneLeaf_product]
  apply mean_mono
  intro label
  apply mean_mono
  intro root
  split
  · exact le_rfl
  · exact positive _

#print axioms renewalMean_const
#print axioms renewalMean_mono
#print axioms fresh_log_law
#print axioms fresh_log_domination
#print axioms fresh_log_no_repeat
#print axioms fresh_log_nodup
#print axioms oneLeaf_off_collision_domination
end AspisRR.Round171
end
