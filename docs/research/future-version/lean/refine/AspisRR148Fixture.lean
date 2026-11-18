import AspisRR148OffAlias
import AspisRR147FixtureObstruction

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round148.Original
open Round147 Round147.Original
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

theorem alias_formula (h : I → A) (s : A) (u : Nat → A) :
    Round146.Alias shared h u (honest (fun _ => s)) ↔ u 1 = u 2 := by
  by_cases hz : u 1 = 0 <;>
    simp [hz,Round146.Alias,Round146.Core.Alias,Round146.Core.event,
      Round146.lower,honest,tail,lastMode,shared,put,source,leaf,parent]
  all_goals aesop

theorem address_only_off_alias (h : I → A) :
    AddressOnlyOffAlias coins slots shared h honest := by
  constructor
  · intro c d u v hr hu hv
    have h1 := hr.2 1 (by norm_num [slots])
    have h3 := hr.2 3 (by norm_num [slots])
    have h6 := hr.2 6 (by norm_num [slots])
    have h7 := hr.2 7 (by norm_num [slots])
    have ce : c = fun _ => c () := funext (fun j => by cases j; rfl)
    have de : d = fun _ => d () := funext (fun j => by cases j; rfl)
    rw [ce] at hu
    rw [de] at hv
    have nu := (alias_formula h (c ()) u).not.mp hu
    have nv := (alias_formula h (d ()) v).not.mp hv
    rw [ce,de]
    simp only [run_formula,trace_formula,nu,nv,ite_false]
    refine ⟨by simp only [h1,h3,h6],rfl,?_,?_,by simp only [h1]⟩
    · simp [shared,source,leaf,parent]
    · intro j hj
      match j with
      | 0 => rfl
      | 1 => simp [h1]
      | 2 => simp [slots] at hj
      | 3 => simp [h3]
      | 4 => simp [slots] at hj
      | 5 => simp [h3]
      | 6 => simp [h6]
      | 7 | 8 => simp [h7]
      | n+9 => simp
  · intro c u j hj
    have ce : c = fun _ => c () := funext (fun j => by cases j; rfl)
    rw [ce,trace_formula]
    simp only [slots,Set.mem_insert_iff,Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl <;> rfl

/-- The tape used by the original obstruction has coincident labels. -/
theorem equal_labels_alias (h : I → A) (s : A) (u : Nat → A)
    (eq : u 1 = u 2) : Round146.Alias shared h u (honest (fun _ => s)) :=
  (alias_formula h s u).mpr eq

/-- Strict weakening on the literal ORIGINAL program and carrier positions. -/
theorem strict_weakening :
    AddressOnlyOffAlias coins slots shared (fun _ => (0:A)) honest ∧
    ¬AddressOnly coins slots shared (fun _ => (0:A)) honest :=
  ⟨address_only_off_alias _,not_address_only⟩

#print axioms alias_formula
#print axioms address_only_off_alias
#print axioms equal_labels_alias
#print axioms strict_weakening
end AspisRR.Round148.Original
