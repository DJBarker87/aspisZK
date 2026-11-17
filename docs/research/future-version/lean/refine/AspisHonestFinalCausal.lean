import AspisHonestFinalSumcheck

/-! The final sumcheck's current coefficient pair depends only on preceding
challenges and the public round count, never the current/future challenges. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFinalCausal
open AspisRefine.HonestFinalSumcheck AspisFuture.StageD
variable {K E : Type} [Field K] [Field E]

theorem pair_causal (iota : K →+* E) (rs ss : List K) (f u : Nat → E) (i : Nat)
    (len : rs.length = ss.length) (past : rs.take i = ss.take i) :
    ((rounds iota rs f u)[i]?).map Prod.snd = ((rounds iota ss f u)[i]?).map Prod.snd := by
  induction i generalizing rs ss f u with
  | zero =>
    cases rs with
    | nil =>
      have hs : ss = [] := by simpa using len.symm
      subst ss
      rfl
    | cons r rs =>
      cases ss with
      | nil => simp at len
      | cons s ss =>
        have h : rs.length = ss.length := by simpa using len
        simp only [rounds, List.getElem?_cons_zero, Option.map_some, h]
  | succ i ih =>
    cases rs with
    | nil =>
      have hs : ss = [] := by simpa using len.symm
      subst ss
      rfl
    | cons r rs =>
      cases ss with
      | nil => simp at len
      | cons s ss =>
        have h : rs.length = ss.length := by simpa using len
        simp only [List.take_succ_cons, List.cons.injEq] at past
        rcases past with ⟨rfl,past⟩
        simp only [rounds, List.getElem?_cons_succ]
        exact ih rs ss (fold (iota r) f) (fold (iota r) u) h past

#print axioms pair_causal
end AspisRefine.HonestFinalCausal
