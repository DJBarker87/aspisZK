import ComposeCheckZeroNonzero
import ComposeCheckZeroSpend

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open EarlyRows
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F : Type} [Field F]

/-- A global degree fact restricts to every past, not only a sampled path. -/
theorem degree_after_prefix (n : Nat) (past : List F) (O : List F → F)
    (degree : ∀ alpha : Fin (n + past.length) → F, Degree27 (n + past.length) alpha O) :
    ∀ alpha : Fin n → F, Degree27 n alpha (fun s => O (past ++ s)) := by
  induction past generalizing O with
  | nil => simpa only [List.length_nil,Nat.add_zero,List.nil_append] using degree
  | cons x xs ih =>
    have tail : ∀ alpha : Fin (n + xs.length) → F,
        Degree27 (n + xs.length) alpha (fun s => O (x :: s)) := by
      intro alpha
      exact (degree (Fin.cons x alpha)).2
    simpa only [List.cons_append] using ih (fun s => O (x :: s)) tail

/-- Exact interpolation of each actual ten-round suffix. No concrete cube
or generated recurrence is normalized. -/
theorem canonical_prefix_eval (nodes : Fin 28 → F) (hinj : Function.Injective nodes)
    (O : List F → F) (degree : ∀ alpha, Degree27 10 alpha O)
    (past : List F) (hlen : past.length < 10) (X : F) :
    wireEval (canonicalEncode nodes
      (fun t => cube (9-past.length) (fun s => O (past ++ t::s)))) X =
      cube (9-past.length) (fun s => O (past ++ X::s)) := by
  have hn : 9-past.length+1+past.length = 10 := by omega
  have hd : ∀ alpha : Fin (9-past.length+1+past.length) → F,
      Degree27 (9-past.length+1+past.length) alpha O := by
    rw [hn]
    exact degree
  have hs := degree_after_prefix (9-past.length+1) past O hd (fun _ => 0)
  exact (canonical_shape nodes hinj _ (fun _ => 0) _ hs).1 X

theorem canonical_prefix_boundary (nodes : Fin 28 → F) (hinj : Function.Injective nodes)
    (O : List F → F) (degree : ∀ alpha, Degree27 10 alpha O)
    (past : List F) (hlen : past.length < 10) :
    let p := canonicalEncode nodes (fun t => cube (9-past.length) (fun s => O (past ++ t::s)))
    wireEval p 0 + wireEval p 1 = cube (10-past.length) (fun s => O (past ++ s)) := by
  dsimp only
  rw [canonical_prefix_eval nodes hinj O degree past hlen 0,
    canonical_prefix_eval nodes hinj O degree past hlen 1]
  have hn : 10-past.length = (9-past.length)+1 := by omega
  rw [hn]
  rfl

open PVSim PVSim.Causal

/-- The running claim is the preceding exact suffix sum for every past.
The induction does not evaluate any Boolean cube. -/
theorem expectedRunning_suffix {Z : Type} (a : Arith4 Z) (z : Z) (sem : Semantic.Success)
    (rep : _root_.Equiv Q4 F) (O : List F → F)
    (initial : rep (a.initial z sem) = cube 10 O)
    (round_exact : ∀ (past : List Q4), past.length < 10 → ∀ x,
      rep (a.evalPolynomial (a.interpolate (a.roundValues z past past.length)) x) =
        cube (9-past.length) (fun s => O (past.map rep ++ rep x :: s)))
    (alpha : List Q4) (hlen : alpha.length ≤ 10) :
    rep (expectedRunning a z sem alpha) =
      cube (10-alpha.length) (fun s => O (alpha.map rep ++ s)) := by
  induction alpha using List.reverseRecOn with
  | nil => simpa only [expectedRunning_nil,List.length_nil,List.map_nil,List.nil_append,Nat.sub_zero] using initial
  | append_singleton xs x ih =>
    have hx : xs.length < 10 := by simp only [List.length_append,List.length_singleton] at hlen; omega
    rw [expectedRunning_append,round_exact xs hx x]
    have hn : 10-(xs++[x]).length = 9-xs.length := by
      simp only [List.length_append,List.length_singleton]; omega
    rw [hn]
    simp only [List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]

#print axioms expectedRunning_suffix
#print axioms degree_after_prefix
#print axioms canonical_prefix_eval
#print axioms canonical_prefix_boundary
end PTOP.ComposeCheckZero
end
