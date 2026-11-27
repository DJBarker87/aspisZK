import AspisRR132WindowBudget
import AspisRR128HonestLeafInstance

/-! An abort-aware extension of Round128's syntactic coupling. The certificate
is not asserted for the actual honest campaign here. In particular stopping
at a cached parent must still be related to a reference continuation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round132
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

variable {I A O : Type}

/-- none is an absorbed cached-parent stop; some o is the surviving output.
The covered constructor reuses Round128 unchanged. Each remaining constructor
checks the actual full tables; cached answers are retained, never repaired. -/
inductive StoppedCoverage [DecidableEq I] (D : I → I → (A ≃ A) → Prop) :
    Program I A (Option O) → Program I A (Option O) → Table I A → Table I A → Prop where
  | discard (q : Program I A (Option O)) (t u : Table I A) :
      StoppedCoverage D (.done none) q t u
  | covered (p q : Program I A (Option O)) (t u : Table I A)
      (h : FreshCoverage D p q t u) : StoppedCoverage D p q t u
  | retained (i : I) (a : A) (p q : A → Program I A (Option O)) (t u : Table I A)
      (input : D i i (Equiv.refl A)) (left : t i = some a) (right : u i = some a)
      (next : StoppedCoverage D (p a) (q a) t u) :
      StoppedCoverage D (.ask i p) (.ask i q) t u
  | fresh (i j : I) (e : A ≃ A) (p q : A → Program I A (Option O)) (t u : Table I A)
      (input : D i j e) (left : t i = none) (right : u j = none)
      (next : ∀ a, StoppedCoverage D (p a) (q (e a)) (put t i a) (put u j (e a))) :
      StoppedCoverage D (.ask i p) (.ask j q) t u

/-- One-sided Round128 transport: an absorbed branch has zero surviving mass.
This is a generic certificate theorem, NOT its honest-history construction. -/
theorem stopped_coupling [Fintype A] [Nonempty A] [DecidableEq I]
    (D : I → I → (A ≃ A) → Prop) (p q : Program I A (Option O)) (t u : Table I A)
    (coverage : StoppedCoverage D p q t u) (f : O → ℚ) (nonneg : ∀ o, 0 ≤ f o) :
    lazyMean p t (fun r => r.2.elim 0 f) ≤ lazyMean q u (fun r => r.2.elim 0 f) := by
  induction coverage with
  | discard q t u =>
      change 0 ≤ lazyMean q u (fun r => r.2.elim 0 f)
      induction q generalizing u with
      | done o => cases o <;> simp [lazyMean,nonneg]
      | ask i next ih =>
          cases hit : u i with
          | some a => simpa only [lazyMean,hit] using ih a u
          | none =>
              simp only [lazyMean,hit]
              have h := FS.mean_mono (fun a => ih a (put u i a))
              simpa only [mean_const] using h
  | covered p q t u h => exact le_of_eq (fresh_coupling D p q t u h (fun o => o.elim 0 f))
  | retained i a p q t u input left right next ih =>
      simpa only [lazyMean,left,right] using ih
  | fresh i j e p q t u input left right next ih =>
      simp only [lazyMean,left,right]
      calc
        _ ≤ mean (fun a => lazyMean (q (e a)) (put u j (e a))
          (fun r => r.2.elim 0 f)) := FS.mean_mono ih
        _ = _ := mean_equiv e (fun a => lazyMean (q a) (put u j a) (fun r => r.2.elim 0 f))

/-- Test all windows, with their exact coefficient. The reference program is
label blind. The hypothesis is the syntactic stopped-cache certificate above,
not an assumed probability bound or conditional-entropy assertion. Its
construction for the complete honest game remains a separate obligation. -/
theorem stopped_window_kernel (B W : Nat)
    (D : Bytes → Bytes → (State ≃ State) → Prop)
    (p : (Fin B → State) → Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (q : Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (t : (Fin B → State) → Table Bytes State) (u : Table Bytes State)
    (coverage : ∀ labels, StoppedCoverage D (p labels) q (t labels) u)
    (budget : ∀ H, ∀ reads, (eval (complete u H) q).2 = some reads → W_H reads ≤ W) :
    mean (fun labels => lazyMean (p labels) (t labels) (fun r =>
      r.2.elim 0 (fun reads => if ∃ i input origin, (origin,input) ∈ reads ∧
        Round80.NonHonest origin ∧ Round56.SuppliedLabel input (labels i)
        then (1:ℚ) else 0))) ≤ (W:ℚ)*B/(2:ℚ)^256 := by
  let test := fun (labels : Fin B → State) (reads : List (VisitTrace.Origin × Bytes)) =>
    if ∃ i input origin, (origin,input) ∈ reads ∧ Round80.NonHonest origin ∧
      Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0
  have step := FS.mean_mono (fun labels => stopped_coupling D (p labels) q
    (t labels) u (coverage labels) (test labels) (fun _ => by dsimp [test]; split <;> norm_num))
  apply le_trans step
  change mean (fun labels => lazyMean q u (fun r => r.2.elim 0 (test labels))) ≤ _
  rw [← lazyMean_mean q u (fun labels r => r.2.elim 0 (test labels))]
  apply Round102.lazyMean_bound
  intro H
  cases out : (eval (complete u H) q).2 with
  | none => simp only [out,Option.elim_none,mean_const]; positivity
  | some reads =>
      simp only [out,Option.elim_some]
      apply le_trans (fixed_windows B reads)
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast budget H reads out

#print axioms stopped_coupling
#print axioms stopped_window_kernel
end AspisRR.Round132
