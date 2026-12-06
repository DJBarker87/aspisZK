import ProgrammedOracleRelation
import ProgrammedCanonicalLocalization
set_option autoImplicit false
namespace ManySpend.OracleRelation
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

 theorem nonincident_of_good (k owner : Nat) (q : Q) (a : A) (out : PatchOutcome)
    (aux : List (Aux Q A)) (mem : Aux.patch owner q a out ∈ aux)
    (good : ¬ ProgrammingBad k aux) : Nonincident k out := by
  constructor
  · intro o eq hk
    apply good
    have ne : out ≠ .installed := by rw [eq]; intro h; cases h
    exact Or.inl ⟨owner,q,a,out,mem,ne,Or.inr (Or.inl ⟨o,eq,hk⟩)⟩
  · intro eq
    apply good
    have ne : out ≠ .installed := by rw [eq]; intro h; cases h
    exact Or.inl ⟨owner,q,a,out,mem,ne,Or.inr (Or.inr eq)⟩

 theorem install_cons (owner : Nat) (z : Q × A) (zs : Patch Q A) (s : OracleState Q A) :
    install owner (z::zs) s =
      let later := install owner zs (step owner z s)
      (later.1,Aux.patch owner z.1 z.2 (classify s z.1)::later.2) := by
  cases z
  rfl

/-- Off the EXISTING selected ProgrammingBad event, both sides make exactly
the same installation/drop choices. Unrelated drops remain permitted. -/
theorem install_related (k owner : Nat) (H H' : Q → A) (points : Patch Q A) :
    ∀ s t, Related k H H' s t → ¬ ProgrammingBad k (install owner points s).2 →
      Related k H H' (install owner points s).1 (install owner points t).1 ∧
      (install owner points s).2 = (install owner points t).2 := by
  induction points with
  | nil => intro s t h good; exact ⟨h,rfl⟩
  | cons z zs ih =>
    intro s t h good
    have first : Aux.patch owner z.1 z.2 (classify s z.1) ∈ (install owner (z::zs) s).2 := by
      rw [install_cons]; exact List.mem_cons_self
    have safe := nonincident_of_good k owner z.1 z.2 _ _ first good
    have eq := classify_eq h z.1 safe
    have nextGood : ¬ ProgrammingBad k (install owner zs (step owner z s)).2 := by
      intro bad
      apply good
      apply CanonicalLocalization.programming_mono k _ _ ?_ bad
      intro e he
      rw [install_cons]
      exact List.mem_cons_of_mem _ he
    obtain ⟨hr,hj⟩ := ih _ _ (step_related h owner z safe) nextGood
    rw [install_cons,install_cons]
    exact ⟨hr,by dsimp only; rw [eq,hj]⟩
end ManySpend.OracleRelation
#print axioms ManySpend.OracleRelation.nonincident_of_good
#print axioms ManySpend.OracleRelation.install_related
