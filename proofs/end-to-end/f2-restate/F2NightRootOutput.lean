import RRFixedTapeRecovery

/-! Bound the number of recovered coefficient lists, counting multiplicity
in the actual traversal output. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly Polynomial
open AspisR1.RRConcreteState AspisR1.RRConcreteValidState
open AspisR1.RRConcreteTraversal AspisR1.RRConcreteRetryBudget
open AspisR1.RRConcreteStatePolynomialView AspisR1.RRConcreteInitialValidStateFromFacts
open AspisR1.RRProgramTraversal AspisR1.RRProgramWalkRelation AspisR1.RRProgramAbortBound
open AspisR1.SequentialProgramInvariants AspisR1.SequentialFreshProgram
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

private theorem walk_length_le {K S : Type} (m : S → Nat)
    {cs : List (K × S)} {ys : List (List K)}
    (h : WalkResult (fun s (zs : List (List K)) => zs.length ≤ m s) cs ys) :
    ys.length ≤ childMass m cs := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons a s tail ys zs hhead htail ih =>
    simpa only [List.length_append, List.length_map, childMass, List.map_cons, List.sum_cons]
      using Nat.add_le_add hhead ih

variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K] [Fintype K]

private theorem terminal_mass (ell : Nat) (s : ValidState ell K)
    (h : zeroTest s.val = true) : 1 ≤ mass ell s := by
  have hz := congrArg (fun f : K[X] => f.coeff 0) ((zeroTest_exact s.val).mp h)
  rw [model_eval_zero_coeff, ite_eq_left (Nat.zero_lt_succ _), Polynomial.coeff_zero] at hz
  have hroot : IsRoot (scalarPolynomial s.val).toPoly 0 := by
    change (scalarPolynomial s.val).toPoly.eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, scalarPolynomial_toPoly]
    exact hz
  by_contra hd
  have hdegree : mass ell s = 0 := by omega
  exact AspisR1.CompPolyGeneralRootsProgram.constant_no_roots _
    (scalar_nonzero ell s) hdegree 0 hroot

theorem traversal_output_le (ell q t d : Nat) (s : ValidState ell K)
    (hq : q = Fintype.card K) :
    AllOutcomes (run ell q t d s) (fun out => ∀ ys, out = some ys → ys.length ≤ mass ell s) := by
  unfold run
  induction d generalizing s with
  | zero =>
    intro ys hs
    cases hs
    by_cases hz : zeroTest s.val = true
    · simpa only [hz, ite_true, List.length_singleton] using terminal_mass ell s hz
    · simp [hz]
  | succ d ih =>
    rw [collectProgram, optionBind]
    apply all_bind
    apply all_mono _ (children_mass ell s q t hq)
    intro out ho
    cases out with
    | none =>
      intro ys hy
      contradiction
    | some cs =>
      apply all_mono _ (walkChildren_all _ (fun u ys => ys.length ≤ mass ell u) ih cs)
      intro out hw ys hy
      exact (walk_length_le (mass ell) (hw ys hy)).trans (ho cs rfl)

open RRVectorRowPolynomialBridge
open AspisR1.SequentialFiniteTapeLaw AspisV8R19.OracleResampling
open AspisV8R19.OracleFiniteSupport AspisV8PairedCommitment

theorem recovery_output_le (ell q t d : Nat) (s : RawState K)
    (hd : ∀ i ≤ s.maxX, (inputPolynomial s.rows i).natDegree ≤ ell)
    (hn : model s ≠ 0) (hq : q = Fintype.card K)
    (H : {i : Nat // i ∈ Finset.range (d * ell)} → Fin t → K × K) :
    ((AspisR1.RRFixedTapeRecovery.recover ell q t d s hd hn H).1.getD []).length ≤ ell := by
  let u := initialValidState ell s hd hn
  have hb := all_eval (extend (Finset.range (d * ell)) H (fun _ => (0, 0))) _ _
    (all_sequential _ _ (traversal_output_le ell q t d u hq) 0)
  change ∀ ys, (AspisR1.RRFixedTapeRecovery.recover ell q t d s hd hn H).1 =
    some ys → ys.length ≤ mass ell u at hb
  cases h : (AspisR1.RRFixedTapeRecovery.recover ell q t d s hd hn H).1 with
  | none => exact Nat.zero_le _
  | some ys => exact (hb ys h).trans (mass_le_ell ell u)

#print axioms traversal_output_le
#print axioms recovery_output_le

end AspisE2E.F2Night
