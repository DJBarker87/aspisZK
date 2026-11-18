import AspisRR149Addressing
import AspisRR148Joint
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round149.Original
open Round147 Round147.Original Round148.Original
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
local instance unitEquality : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

/-- Zero-based renewing pair (3,4), designated answer coordinate 2. -/
def aa (_ : Unit) : AnswerGraph I A Unit A 9 := (2,fun x => x.2.2 1)
/-- Zero-based incidences (3,2),(4,2). Prefix query 2 is leaf(H(inl 1)). -/
def ap (t : Fin 2) : AnswerGraph I A Unit A 9 :=
  (if t = 0 then 1 else 2,fun x => x.2.1 (.inl 1))
def emptyCoins : Fin 0 → CoinGraph I A Unit A 9 := Fin.elim0

theorem pre_formula (h : I → A) (s : A) (u : Fin 9 → A) :
    Round146.PreAny (Round139.cache (eval h pre).1) shared h
      (Round141.extend 0 u) (honest (fun _ => s)) ↔
      u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) := by
  by_cases hz : u 1 = 0 <;>
    simp [hz,Round146.PreAny,Round146.Core.PreAny,Round146.Core.event,
      Round146.lower,pre,eval,honest,tail,lastMode,shared,Round139.cache,put,
      source,leaf,parent,Round141.extend]
  all_goals aesop

theorem addressing : Addressing shared (0:A) pre honest aa ap emptyCoins emptyCoins := by
  refine ⟨?_,?_,(fun t => Fin.elim0 t),(fun t => Fin.elim0 t),?_,?_⟩
  · intro t c H u a
    simp [aa,Function.update_of_ne]
  · intro t c H u a
    rfl
  · intro x hx
    have hc : x.1 = fun _ => x.1 () := funext (fun j => by cases j; rfl)
    rw [hc] at hx
    have he := (alias_formula x.2.1 (x.1 ()) (Round141.extend 0 x.2.2)).mp hx
    exact Or.inl ⟨(),by simpa [answerEq,aa,Round141.extend] using he.symm⟩
  · intro x hx
    have hc : x.1 = fun _ => x.1 () := funext (fun j => by cases j; rfl)
    rw [hc] at hx
    rcases (pre_formula x.2.1 (x.1 ()) x.2.2).mp hx with h | h
    · exact Or.inl ⟨0,by simpa [answerEq,ap] using h⟩
    · exact Or.inl ⟨1,by simpa [answerEq,ap] using h⟩

theorem union_bound : mass (fun x : Space I A Unit A 9 =>
    Round146.Bad shared x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1)) ≤ 3/8 := by
  have b := bad_bound shared (0:A) pre honest aa ap emptyCoins emptyCoins addressing
  norm_num at b ⊢
  exact b

theorem evaluated : mass (fun x : Space I A Unit A 9 =>
    Round146.Bad shared x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1)) = 11/32 ∧
    (11/32:ℚ) ≤ 3/8 ∧ (3/8:ℚ) < 1 := by
  refine ⟨?_,by norm_num,by norm_num⟩
  simpa only [mass,Round146.score,Round146.Core.score] using bad_mass

theorem composed : mean (fun c : Unit → A => mean (fun h : I → A =>
    Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) ≤ 45/56 := by
  have b := bound_instance
  have ub := union_bound
  have b' : mean (fun c : Unit → A => mean (fun h : I → A =>
      Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) ≤
      3/7 + mass (fun x : Space I A Unit A 9 =>
        Round146.Bad shared x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1)) := b
  exact (b'.trans (add_le_add (le_refl _) ub)).trans (by norm_num)

/-- Effective non-shared renewing asks, including first-touch MEMO at 7. -/
def renewing : Finset (Fin 9) := {1,2,3,4,6,7}

theorem pair_list (h : I → A) (s : A) (u : Nat → A)
    (j k : Fin 9) (hj : j ∈ renewing) (hk : k ∈ renewing) (order : j < k)
    (eq : ((run shared h u (honest (fun _ => s))).1[j.val]?).map Prod.fst =
      ((run shared h u (honest (fun _ => s))).1[k.val]?).map Prod.fst) :
    j = 3 ∧ k = 4 ∧ u 1 = u 2 := by
  fin_cases j <;> fin_cases k <;>
    simp_all [renewing,run_formula,source,leaf,parent]

theorem incidence_list (h : I → A) (s : A) (u : Nat → A)
    (k : Fin 9) (q : Fin 3) (hk : k ∈ renewing)
    (eq : ((run shared h u (honest (fun _ => s))).1[k.val]?).map Prod.fst =
      ((eval h pre).1[q.val]?).map Prod.fst) :
    (k = 3 ∨ k = 4) ∧ q = 2 := by
  fin_cases k <;> fin_cases q <;>
    simp_all [renewing,run_formula,pre,eval,source,leaf,parent]

#print axioms pair_list
#print axioms incidence_list

#print axioms pre_formula
#print axioms addressing
#print axioms union_bound
#print axioms evaluated
#print axioms composed
end AspisRR.Round149.Original
