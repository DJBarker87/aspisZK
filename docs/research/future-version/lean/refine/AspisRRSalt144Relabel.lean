import AspisRRSalt144History

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt144
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8PairedCommitment PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- Rename query keys while retaining every adaptive answer branch. -/
def rekey (e : I ≃ I) : Program I A O → Program I A O
  | .done o => .done o
  | .ask i next => .ask (e i) (fun a => rekey e (next a))

def rekeyView (e : I ≃ I) (v : View I A O) : View I A O :=
  (v.1.map (fun av => (e av.1,av.2)),v.2)

theorem put_rekey (e : I ≃ I) (t : Table I A) (i : I) (a : A) :
    put (t ∘ e.symm) (e i) a = (put t i a) ∘ e.symm := by
  funext j
  by_cases h : j = e i
  · subst j; simp only [put, Function.comp_apply, e.symm_apply_apply, ite_true]
  · have h' : e.symm j ≠ i := by
      intro eq
      apply h
      simpa only [e.apply_symm_apply] using congrArg e eq
    simp only [put, Function.comp_apply, ite_eq_right h, ite_eq_right h']

/-- Complete lazy-oracle law, including hits, repeated queries and abort outputs. -/
theorem lazy_rekey (e : I ≃ I) (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean (rekey e p) (t ∘ e.symm) score =
      lazyMean p t (fun v => score (rekeyView e v)) := by
  induction p generalizing t score with
  | done o => rfl
  | ask i next ih =>
    simp only [rekey, lazyMean, Function.comp_apply, e.symm_apply_apply]
    cases hit : t i with
    | some a =>
      simp only [hit]
      simpa only [rekeyView, List.map_cons] using
        ih a t (fun v => score ((e i,a)::v.1,v.2))
    | none =>
      simp only [hit]
      apply mean_congr
      intro a
      rw [put_rekey]
      simpa only [rekeyView, List.map_cons] using
        ih a (put t i a) (fun v => score ((e i,a)::v.1,v.2))

/-- The inverse view renaming preserves the law of every complete-view score. -/
theorem lazy_rekey_back (e : I ≃ I) (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean (rekey e p) (t ∘ e.symm) (fun v => score (rekeyView e.symm v)) =
      lazyMean p t score := by
  rw [lazy_rekey]
  apply congrArg (lazyMean p t)
  funext v
  have h : rekeyView e.symm (rekeyView e v) = v := by
    cases v with
    | mk log out =>
      simp only [rekeyView, List.map_map, Function.comp_def, e.symm_apply_apply]
      exact congrArg (fun l => (l,out)) (List.map_id' (fun av => rfl))
  rw [h]

theorem install_rekey {N : Nat} (e : I ≃ I) (derive : Fin N → I)
    (values : Fin N → A) (t : Table I A) :
    (Round102.install derive values t) ∘ e.symm =
      Round102.install (e ∘ derive) values (t ∘ e.symm) := by
  induction N generalizing t with
  | zero => rfl
  | succ N ih =>
    simp only [Round102.install]
    rw [ih, ← put_rekey]
    rfl

/-- A permutation fixing every reserved key preserves the installed table. -/
theorem installed_table_fixed {N : Nat} (e : I ≃ I) (derive : Fin N → I)
    (values : Fin N → A) (fixed : ∀ i, e (derive i) = derive i) :
    (Round102.install derive values emptyTable) ∘ e.symm =
      Round102.install derive values emptyTable := by
  rw [install_rekey]
  have h : e ∘ derive = derive := funext fixed
  rw [h]
  rfl

#print axioms put_rekey
#print axioms lazy_rekey
#print axioms lazy_rekey_back
#print axioms install_rekey
#print axioms installed_table_fixed
end AspisRR.RoundSalt144
end
