import AspisRR149Bounds

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round149
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A C O R : Type} [DecidableEq I] [DecidableEq C]

/-- The complete prefix run (log AND retained state) is fixed under every
honest tape or coin update: it evaluates against the baseline only. -/
theorem prefix_independence {K : Type} {n : Nat} (pre : Program I A R)
    (c d : C → K) (H : I → A) (u v : Fin n → A) :
    (let x : Space I A C K n := (c,H,u); eval x.2.1 pre) =
    (let x : Space I A C K n := (d,H,v); eval x.2.1 pre) := rfl

/-- When both coordinate kinds use A, all four explicit incidence counts
share its denominator. No maximum-budget or square-count substitution. -/
theorem bad_bound_one_alphabet
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A] [Fintype C]
    {n : Nat} {PA QA PK QK : Type}
    [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    (S : I → Prop) (default : A) (pre : Program I A R)
    (p : (C → A) → Round146.Code I A O)
    (aa : PA → AnswerGraph I A C A n) (ap : QA → AnswerGraph I A C A n)
    (ka : PK → CoinGraph I A C A n) (kp : QK → CoinGraph I A C A n)
    (h : Addressing S default pre p aa ap ka kp) :
    mass (fun x : Space I A C A n =>
      Round146.Bad S x.2.1 (Round141.extend default x.2.2) pre (p x.1)) ≤
      ((Fintype.card PA:ℚ) + Fintype.card QA + Fintype.card PK + Fintype.card QK) /
        Fintype.card A := by
  have b := bad_bound S default pre p aa ap ka kp h
  simpa only [add_div] using b

#print axioms prefix_independence
#print axioms bad_bound_one_alphabet
end AspisRR.Round149
