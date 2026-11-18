import AspisV8R19.MemoizedProgramLaw

/-! A syntactic, cache-aware re-randomisation coupling. Public transcripts,
including baseline adversarial answers, belong in O. Honest addresses belong
only in the erased interpreter log. No RR carrier occurs in this interface. -/
set_option autoImplicit false
noncomputable section
namespace AspisV8R19.MemoizedProgramLaw
open OracleResampling AspisV8PairedCommitment
variable {I A O V : Type}

/-- A read substitution specifies the two actual input byte strings and a
bijection of answers. Outside D the permitted substitution must be identity.
The constructors match control and publications, rather than assuming a law. -/
inductive ControlOblivious (D : I → I → (A ≃ A) → Prop) :
    Program I A O → Program I A O → Prop where
  | done (o : O) : ControlOblivious D (.done o) (.done o)
  | ask (i j : I) (e : A ≃ A) (p q : A → Program I A O)
      (input : D i j e)
      (next : ∀ a, ControlOblivious D (p a) (q (e a))) :
      ControlOblivious D (.ask i p) (.ask j q)

/-- Exact executed-read coverage and full-cache compatibility of a control
substitution. A changed read uses a fresh cell in BOTH runs, and inserts only
that actually executed cell. Retained reads use the same address and answer;
in particular an adversarial baseline answer is never repaired/resampled.
Unchanged cached reads, including repetitions, are allowed. -/
inductive FreshCoverage [DecidableEq I] (D : I → I → (A ≃ A) → Prop) :
    Program I A O → Program I A O → Table I A → Table I A → Prop where
  | done (o : O) (t u : Table I A) : FreshCoverage D (.done o) (.done o) t u
  | retained (i : I) (a : A) (p q : A → Program I A O) (t u : Table I A)
      (input : D i i (Equiv.refl A)) (left : t i = some a) (right : u i = some a)
      (next : FreshCoverage D (p a) (q a) t u) :
      FreshCoverage D (.ask i p) (.ask i q) t u
  | fresh (i j : I) (e : A ≃ A) (p q : A → Program I A O) (t u : Table I A)
      (input : D i j e) (left : t i = none) (right : u j = none)
      (next : ∀ a, FreshCoverage D (p a) (q (e a)) (put t i a) (put u j (e a))) :
      FreshCoverage D (.ask i p) (.ask j q) t u

/-- Fresh-cell answer re-randomisation, with cached answers held fixed. -/
theorem fresh_coupling [Fintype A] [DecidableEq I]
    (D : I → I → (A ≃ A) → Prop) (p q : Program I A O) (t u : Table I A)
    (fresh : FreshCoverage D p q t u) (f : O → ℚ) :
    lazyMean p t (fun r => f r.2) = lazyMean q u (fun r => f r.2) := by
  induction fresh with
  | done o t u => rfl
  | retained i a p q t u input left right next ih =>
      simpa only [lazyMean,left,right] using ih
  | fresh i j e p q t u input left right next ih =>
      simp only [lazyMean,left,right]
      calc
        mean (fun a => lazyMean (p a) (put t i a) (fun r => f r.2)) =
            mean (fun a => lazyMean (q (e a)) (put u j (e a)) (fun r => f r.2)) :=
              mean_congr ih
        _ = _ := mean_equiv e (fun a => lazyMean (q a) (put u j a) (fun r => f r.2))

/-- HiddenHistoryTransport: every rational joint test agrees with independent
resampling of the hidden coordinate after the public transcript. The initial
tables may contain the hidden honest history. Control is syntactic; coverage
is about both FULL memo tables, never just the adversary-visible table. -/
theorem HiddenHistoryTransport [Fintype A] [Fintype V] [Nonempty V]
    [DecidableEq I] (D : V → V → I → I → (A ≃ A) → Prop)
    (p : V → Program I A O) (t : V → Table I A)
    (_control : ∀ v w, ControlOblivious (D v w) (p v) (p w))
    (coverage : ∀ v w, FreshCoverage (D v w) (p v) (p w) (t v) (t w))
    (f : O → V → ℚ) :
    mean (fun v => lazyMean (p v) (t v) (fun r => f r.2 v)) =
    mean (fun v => mean (fun w => lazyMean (p v) (t v) (fun r => f r.2 w))) := by
  let v₀ : V := Classical.choice inferInstance
  have same : ∀ v w, lazyMean (p v) (t v) (fun r => f r.2 w) =
      lazyMean (p v₀) (t v₀) (fun r => f r.2 w) :=
    fun v w => fresh_coupling (D v v₀) _ _ _ _ (coverage v v₀) (fun o => f o w)
  calc
    _ = mean (fun w => lazyMean (p v₀) (t v₀) (fun r => f r.2 w)) :=
      mean_congr (fun v => same v v)
    _ = mean (fun _ : V => mean (fun w =>
        lazyMean (p v₀) (t v₀) (fun r => f r.2 w))) := (mean_const _).symm
    _ = _ := mean_congr (fun v => mean_congr (fun w => (same v w).symm))

#print axioms fresh_coupling
#print axioms HiddenHistoryTransport
end AspisV8R19.MemoizedProgramLaw
