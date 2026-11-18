import AspisRR142Suffix
import AspisV8R19.OracleFiniteSupport

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round143
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisGeneric AspisRR.Round142
attribute [local instance] Classical.propDecidable
variable {I A O R : Type} [DecidableEq I]

/-- Deterministic modes with baseline reads at every RENEW, including prefix
hits. CACHE uses the honest own table and aborts on a miss. -/
def realModes (m : Nat → Mode) (H : I → A) :
    Program I A O → Table I A → Nat → View I A (Option O)
  | .done o, _, _ => ([],some o)
  | .ask i k, own, j => match m j with
    | .cache => match own i with
      | none => ([],none)
      | some a => let r := realModes m H (k a) own (j+1)
                  ((i,a)::r.1,r.2)
    | .renew => let a := H i
                let r := realModes m H (k a) (put own i a) (j+1)
                ((i,a)::r.1,r.2)

/-- A structural sufficient condition: every CACHE input has already occurred
at a RENEW, on every answer branch. No oracle or distribution law is assumed. -/
def Valid (m : Nat → Mode) : Program I A O → (I → Prop) → Nat → Prop
  | .done _, _, _ => True
  | .ask i k, seen, j => match m j with
    | .cache => seen i ∧ ∀ a, Valid m (k a) seen (j+1)
    | .renew => ∀ a, Valid m (k a) (fun x => x = i ∨ seen x) (j+1)

/-- Generalized cache consistency bridge. In the actual game a prefix hit is
just H i; prefix entries do not make an otherwise invalid CACHE valid. -/
theorem plain_modes (m : Nat → Mode) (H : I → A) (p : Program I A O)
    (seen : I → Prop) (own : Table I A) (j : Nat)
    (valid : Valid m p seen j)
    (dom : ∀ i, seen i → own i ≠ none)
    (consistent : ∀ i a, own i = some a → a = H i) :
    realModes m H p own j = ((eval H p).1,some (eval H p).2) := by
  induction p generalizing seen own j with
  | done o => rfl
  | ask i k ih =>
    cases hm : m j with
    | cache =>
      have hv : seen i ∧ ∀ a, Valid m (k a) seen (j+1) := by
        simpa [Valid,hm] using valid
      cases hc : own i with
      | none => exact False.elim (dom i hv.1 hc)
      | some a =>
        have ha := consistent i a hc
        subst a
        simpa [realModes,eval,hm,hc] using
          congrArg (fun r : View I A (Option O) => ((i,H i)::r.1,r.2))
            (ih (H i) seen own (j+1) (hv.2 _) dom consistent)
    | renew =>
      have hv : ∀ a, Valid m (k a) (fun x => x = i ∨ seen x) (j+1) := by
        simpa [Valid,hm] using valid
      have hd : ∀ x, x = i ∨ seen x → put own i (H i) x ≠ none := by
        intro x hx; rcases hx with rfl | hx
        · simp [put]
        · by_cases h : x = i <;> simp [put,h,dom x hx]
      have hc : ∀ x a, put own i (H i) x = some a → a = H x := by
        intro x a h; by_cases hi : x = i
        · subst x; simpa [put] using h.symm
        · exact consistent x a (by simpa [put,hi] using h)
      simpa [realModes,eval,hm] using
        congrArg (fun r : View I A (Option O) => ((i,H i)::r.1,r.2))
          (ih (H i) _ _ (j+1) (hv _) hd hc)

/-- Cache-first auxiliary interpreter. It consumes one coordinate on EVERY
successful ask, including shared and CACHE asks, matching round142 exactly.
The final table includes the initial prefix, never only the honest reads. -/
def sample (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A) :
    Program I A O → Table I A → Table I A → Nat → View I A (Option O) × Table I A
  | .done o, D, _, _ => (([],some o),D)
  | .ask i k, D, own, j => match m j with
    | .cache => match own i with
      | none => (([],none),D)
      | some a => let r := sample m S H (fun t => u (t+1)) (k a) D own (j+1)
                  (((i,a)::r.1.1,r.1.2),r.2)
    | .renew =>
      let a := (D i).getD (if S i then H i else u 0)
      let r := sample m S H (fun t => u (t+1)) (k a) (put D i a) (put own i a) (j+1)
      (((i,a)::r.1.1,r.1.2),r.2)

def sampledView (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A)
    (p : Program I A O) (D own : Table I A) (j : Nat) :=
  let r := sample m S H u p D own j
  (r.1,complete r.2 H)

private theorem complete_put (D : Table I A) (H : I → A) (i : I) (a : A) :
    complete (put D i a) H = Function.update (complete D H) i a := by
  funext x; by_cases h : x = i <;> simp [complete,put,h]

private theorem cached_coordinate (D : Table I A) (H : I → A) (i : I) (a v : A) :
    complete (put D i a) (Function.update H i v) = complete (put D i a) H := by
  funext x; by_cases h : x = i <;> simp [complete,put,h]

/-- Only the completed cache matters, including for shared reads. -/
theorem sample_congr (m : Nat → Mode) (S : I → Prop) (p : Program I A O)
    (D own : Table I A) (u : Nat → A) (j : Nat) (H K : I → A)
    (eq : complete D H = complete D K) :
    sampledView m S H u p D own j = sampledView m S K u p D own j := by
  induction p generalizing D own u j with
  | done o => exact congrArg (fun f => (([],some o),f)) eq
  | ask i k ih =>
    cases hm : m j with
    | cache =>
      cases hc : own i with
      | none => simpa [sampledView,sample,hm,hc] using
          congrArg (fun f : I → A => ((([],none) : View I A (Option O)),f)) eq
      | some a =>
        simpa [sampledView,sample,hm,hc] using
          congrArg (fun r : View I A (Option O) × (I → A) =>
            (((i,a)::r.1.1,r.1.2),r.2)) (ih a D own _ (j+1) eq)
    | renew =>
      have hb : (D i).getD (if S i then H i else u 0) =
          (D i).getD (if S i then K i else u 0) := by
        cases hc : D i with
        | some a => simp [hc]
        | none =>
          have he := congrFun eq i
          simp only [complete,hc,Option.getD_none] at he
          simp [hc,he]
      have he (a : A) : complete (put D i a) H = complete (put D i a) K := by
        rw [complete_put,complete_put,eq]
      simp only [sampledView,sample,hm,hb]
      exact congrArg (fun r : View I A (Option O) × (I → A) =>
        (((i,(D i).getD (if S i then K i else u 0))::r.1.1,r.1.2),r.2))
        (ih _ _ _ _ (j+1) (he _))

/-- The new content beyond empty_oracle_law is retention of the final oracle.
resample_cell is reused; no second finite-oracle uniformity proof is made. -/
theorem cached_expectation [Fintype I] [Fintype A] [Nonempty A]
    (m : Nat → Mode) (S : I → Prop) (default : A) (n : Nat)
    (p : Program I A O) (bound : Round141.Bounded n p)
    (D own : Table I A) (j : Nat)
    (test : View I A (Option O) × (I → A) → ℚ) :
    mean (fun H => test (realModes m (complete D H) p own j,complete D H)) =
      mean (fun u : Fin n → A => mean (fun H =>
        test (sampledView m S H (Round141.extend default u) p D own j))) := by
  induction n generalizing p D own j test with
  | zero =>
    cases p with
    | done o => simp [realModes,sampledView,sample,mean_const]
    | ask i k => exact False.elim bound
  | succ n ih =>
    cases p with
    | done o => simp [realModes,sampledView,sample,mean_const]
    | ask i k =>
      rw [mean_vector_succ]
      have tail (u : Fin n → A) (a : A) :
          (fun t => Round141.extend default (Fin.cons a u) (t+1)) = Round141.extend default u := by
        funext t; simp [Round141.extend]
      cases hm : m j with
      | cache =>
        cases hc : own i with
        | none => simp [realModes,sampledView,sample,hm,hc,mean_const]
        | some a =>
          simp only [realModes,sampledView,sample,hm,hc,tail]
          have step := ih (k a) (bound a) D own (j+1)
            (fun r => test (((i,a)::r.1.1,r.1.2),r.2))
          simpa only [sampledView,mean_const] using step
      | renew =>
        cases hd : D i with
        | some a =>
          have hu : put D i a = D := by
            funext x; by_cases h : x = i <;> simp [put,h,hd]
          simp only [realModes,sampledView,sample,hm,complete,hd,Option.getD_some,tail,hu]
          have step := ih (k a) (bound a) D (put own i a) (j+1)
            (fun r => test (((i,a)::r.1.1,r.1.2),r.2))
          simpa only [sampledView,mean_const] using step
        | none =>
          let D' := fun a => put D i a
          have left : mean (fun H => test
              (realModes m (complete D H) (.ask i k) own j,complete D H)) =
              mean (fun a => mean (fun H => test
                (((i,a)::(realModes m (complete (D' a) H) (k a) (put own i a) (j+1)).1,
                  (realModes m (complete (D' a) H) (k a) (put own i a) (j+1)).2),
                  complete (D' a) H))) := by
            rw [resample_cell i]
            apply mean_congr; intro a
            apply mean_congr; intro H
            rw [complete_resample D H i a hd]
            simp [realModes,hm,complete_put_at,D']
          rw [left]
          have step (a : A) := ih (k a) (bound a) (D' a) (put own i a) (j+1)
            (fun r => test (((i,a)::r.1.1,r.1.2),r.2))
          simp_rw [step]
          simp only [sampledView,sample,hm,hd,Option.getD_none,tail,Round141.extend,Fin.cons_zero,Fin.cons_succ]
          by_cases hs : S i
          · simp only [hs,ite_true,mean_const]
            rw [mean_comm (fun a (u : Fin n → A) => _)]
            apply mean_congr; intro u
            symm
            rw [resample_cell i]
            apply mean_congr; intro a
            apply mean_congr; intro H
            simp only [Function.update_self]
            exact congrArg (fun r : View I A (Option O) × (I → A) =>
              test (((i,a)::r.1.1,r.1.2),r.2))
              (sample_congr m S (k a) (D' a) (put own i a)
                (Round141.extend default u) (j+1) _ _ (cached_coordinate D H i a a))
          · simp only [hs,ite_false]
            rfl

#print axioms plain_modes
#print axioms sample_congr
#print axioms cached_expectation
end AspisRR.Round143
