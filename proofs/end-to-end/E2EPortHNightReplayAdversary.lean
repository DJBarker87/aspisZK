import AspisBlitzRustConvW2Logs

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2

/-- Replay the complete issued-query tape, including repeated reads. A tape
is consumed only at a matching request and must end at the leaf. -/
def replayTape {I A O : Type} [DecidableEq I] : Program I A O → Log I A → Option O
  | .done out, [] => some out
  | .ask i next, (j, a) :: rest => if i = j then replayTape (next a) rest else none
  | _, _ => none

theorem replayTape_eval {I A O : Type} [DecidableEq I] (p : Program I A O) (H : I → A) :
    replayTape p (eval H p).1 = some (eval H p).2 := by
  induction p with
  | done out => rfl
  | ask i next ih => simp only [eval, replayTape, ite_true, ih]

/-- Run the interpreted driver using charged own queries in the first round.
At later rounds reconstruct its output from the own tape. The round counter
comes from the feedback length, and padding keeps the horizon fixed. -/
def replayAdversary {I A C : Type} [DecidableEq I]
    (p : Program I A (List C)) (padding : C) : Adversary I A C :=
  fun own hist => match hist with
  | [] => bind p fun out => .done (out[0]?.getD padding)
  | _ :: _ => .done (((replayTape p own).getD [])[hist.length]?.getD padding)

private theorem replayAdversary_first {I A C : Type} [DecidableEq I]
    (p : Program I A (List C)) (padding : C) (H : I → A) :
    eval H (replayAdversary p padding [] []) =
      ((eval H p).1, ((eval H p).2[0]?).getD padding) := by
  simp only [replayAdversary, eval_bind, eval, List.append_nil]

private theorem replayAdversary_later {I A C : Type} [DecidableEq I]
    (p : Program I A (List C)) (padding : C) (H : I → A)
    (hist : List (C × Bool)) (nonempty : hist ≠ []) :
    eval H (replayAdversary p padding (eval H p).1 hist) =
      ([], ((eval H p).2[hist.length]?).getD padding) := by
  cases hist with
  | nil => exact False.elim (nonempty rfl)
  | cons _ _ => simp only [replayAdversary, replayTape_eval, Option.getD_some, eval]

private theorem replayAdversary_later_ownReads {I A C O : Type} [DecidableEq I]
    (p : Program I A (List C)) (padding : C) (H : I → A)
    (V : C → Program I A O) (bit : O → Bool) (n : Nat)
    (hist : List (C × Bool)) (nonempty : hist ≠ []) :
    ownReads V bit (replayAdversary p padding) H n (eval H p).1 hist = 0 := by
  induction n generalizing hist with
  | zero => rfl
  | succ n ih =>
    rw [ownReads, replayAdversary_later p padding H hist nonempty]
    simp only [List.length_nil, Nat.zero_add, List.append_nil]
    apply ih
    simp

/-- The own-query charge is uniform over all verifier programs and bits,
including programs with different private histories. -/
theorem replayAdversary_ownReads {I A C O : Type} [DecidableEq I]
    (p : Program I A (List C)) (padding : C) (H : I → A)
    (V : C → Program I A O) (bit : O → Bool) (n : Nat) :
    ownReads V bit (replayAdversary p padding) H n [] [] ≤ (eval H p).1.length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [ownReads, replayAdversary_first]
    simp only [List.nil_append]
    rw [replayAdversary_later_ownReads p padding H V bit n _ (by simp), Nat.add_zero]

private theorem replayAdversary_later_shadow {I A C : Type} [DecidableEq I]
    (p : Program I A (List C)) (padding : C) (H : I → A)
    (V : C → Program I A Bool) (R : C → Bool)
    (n j : Nat) (full : Log I A) (hist : List (C × Bool)) (nonempty : hist ≠ []) (hj : j < n) :
    ∃ r, (shadow V R (replayAdversary p padding) H n (eval H p).1 full hist)[j]? = some r ∧
      r.context = ((eval H p).2[hist.length + j]?).getD padding ∧ r.reply = R r.context := by
  induction n generalizing j full hist with
  | zero => omega
  | succ n ih =>
    rw [shadow, replayAdversary_later p padding H hist nonempty]
    simp only [List.append_nil]
    cases j with
    | zero => exact ⟨_, rfl, rfl, rfl⟩
    | succ j =>
      simp only [List.getElem?_cons_succ]
      obtain ⟨r, atRound, context, reply⟩ := ih j _ (hist ++ [(_, _)]) (by simp) (by omega)
      refine ⟨r, atRound, context.trans ?_, reply⟩
      rw [List.length_append, List.length_singleton]
      congr 2
      omega

/-- A real position in the replayed list appears at exactly the same
position in the existing extraction campaign. Duplicates keep their indices
and padding only follows the replayed contexts. -/
theorem replayAdversary_shadow_at {I A C : Type} [DecidableEq I]
    (p : Program I A (List C)) (padding : C) (H : I → A)
    (V : C → Program I A Bool) (R : C → Bool)
    (n j : Nat) (c : C) (hj : j < n) (atReplay : (eval H p).2[j]? = some c) :
    ∃ r, (shadow V R (replayAdversary p padding) H n [] [] [])[j]? = some r ∧
      r.context = c ∧ r.reply = R c := by
  cases n with
  | zero => omega
  | succ n =>
    rw [shadow, replayAdversary_first]
    simp only [List.nil_append]
    cases j with
    | zero =>
      rw [atReplay]
      exact ⟨_, rfl, rfl, rfl⟩
    | succ j =>
      simp only [List.getElem?_cons_succ]
      obtain ⟨r, atRound, context, reply⟩ := replayAdversary_later_shadow p padding H V R n j
        _ [(_, _)] (by simp) (by omega)
      have same : r.context = c := by
        rw [List.length_singleton, Nat.add_comm 1 j, ← Nat.succ_eq_add_one, atReplay] at context
        exact context
      exact ⟨r, atRound, same, reply.trans (congrArg R same)⟩

#print axioms replayTape_eval
#print axioms replayAdversary_ownReads
#print axioms replayAdversary_shadow_at

end AspisE2E.PortH.Night.Sha
