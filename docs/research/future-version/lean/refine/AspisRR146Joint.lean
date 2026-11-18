import AspisRR146Evidence
import AspisRR146Diagnostics
import AspisRR146Semantics

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146.Evidence
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round141.Seeded (A I Pi source leaf parent)
attribute [local instance] Classical.propDecidable

/-- Both MEMO first touch and later hit appear in the full fresh log on
EVERY tape, not merely in a successful deterministic example. -/
theorem memo_hits (h : I → A) (D : Table I A) (u : Nat → A) :
    (fresh shared h D u honest).1.drop 7 =
      [(source 0 6,u 7),(source 0 6,u 7)] := by
  by_cases hu : u 1 = u 2 <;>
    simp [fresh,Core.fresh,Core.run,lower,honest,tail_lower,shared,put,source,leaf,parent,hu]

def base (_ : I) : A := 0
def tape (j : Fin 9) : A := if j = 1 then 1 else if j = 2 then 2 else if j = 7 then 5 else 0

theorem safe_tape : ¬Bad shared base (Round141.extend 0 tape) pre honest := by
  rw [bad_formula]
  norm_num [tape,base]

/-- The single joint instance includes all law/corollary premises, the
answer-dependent mode choice, the MEMO first touch and hit, a nonbad tape
satisfying the pointwise coupling/suffix conjunction, and all computed masses. -/
theorem whole_joint :
    Valid honest (fun _ => False) ∧ Bounded 9 honest ∧
    lastMode 0 = .cache ∧ lastMode 1 = .memo ∧
    (∀ h, SharedAgree shared h (Round139.cache (eval h pre).1)) ∧
    (∀ h, (eval h pre).1.head? = some (source 1 7,h (source 1 7)) ∧
      (eval h (erase honest)).1.head? = some (source 1 7,h (source 1 7))) ∧
    (∀ h D u, (fresh shared h D u honest).1.drop 7 = [(source 0 6,u 7),(source 0 6,u 7)]) ∧
    ¬Alias shared base (Round141.extend 0 tape) honest ∧
    ¬PreAny (Round139.cache (eval base pre).1) shared base (Round141.extend 0 tape) honest ∧
    cached shared base (Round139.cache (eval base pre).1) (Round141.extend 0 tape) honest =
      fresh shared base (Round139.cache (eval base pre).1) (Round141.extend 0 tape) honest ∧
    (∀ i, complete (Round142.replay (Round139.cache (eval base pre).1)
      (cached shared base (Round139.cache (eval base pre).1) (Round141.extend 0 tape) honest).1) base i =
      if Round139.cache (eval base pre).1 i = none then
        complete (Round139.freshCache shared
          (fresh shared base (Round139.cache (eval base pre).1) (Round141.extend 0 tape) honest).1) base i
      else (Round139.cache (eval base pre).1 i).getD (base i)) ∧
    mean (fun h => score E (actual h pre honest post)) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 9 → A =>
      score E (cachedGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 9 → A =>
      score E (freshGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 9 → A =>
      score (fun v => Bad shared h (Round141.extend 0 v) pre honest) u)) = 11/32 ∧
    (11/32:ℚ) < 1 ∧ (1/8:ℚ) ≤ 1/8+11/32 := by
  have na : ¬Alias shared base (Round141.extend 0 tape) honest :=
    fun h => safe_tape (Or.inl h)
  have np : ¬PreAny (Round139.cache (eval base pre).1) shared base
      (Round141.extend 0 tape) honest := fun h => safe_tape (Or.inr h)
  refine ⟨valid,bounded,mode_depends.1,mode_depends.2,fun h => prefix_agrees shared h pre,
    joint_satisfier.2.2.2.1,memo_hits,na,np,
    hop12_point shared base _ _ honest na np,
    suffix_oracle shared base _ _ honest (prefix_agrees shared base pre) na np,
    actual_mass,?_,fresh_mass,bad_mass,by norm_num,by norm_num⟩
  rw [← retained_sampling shared 0 9 pre honest post bounded valid]
  exact actual_mass

#print axioms memo_hits
#print axioms safe_tape
#print axioms whole_joint
end AspisRR.Round146.Evidence
