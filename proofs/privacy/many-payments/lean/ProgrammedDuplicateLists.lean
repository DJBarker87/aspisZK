import ProgrammedCoalesceCore

/-! Every repeated pair causes the old event, in every initial oracle state.
This connects the native replay list regression to actual installation. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Q A : Type} [DecidableEq Q]

theorem install_cons_aux (owner : Nat) (z : Q × A) (zs : Patch Q A) (s : OracleState Q A) :
    (install owner (z::zs) s).2 = .patch owner z.1 z.2 (classify s z.1) ::
      (install owner zs (step owner z s)).2 := by cases z; rfl

theorem blocked_classify (s : OracleState Q A) (q : Q) (h : Blocked s q) :
    classify s q ≠ .installed := by
  unfold classify
  cases hr : findReader s.reads q with
  | some o => simp
  | none =>
    cases hp : findPatch s.patches q with
    | some p => simp
    | none => exact False.elim (h.elim (fun h => h hr) (fun h => h hp))

theorem blocked_record (owner : Nat) (zs : Patch Q A) (s : OracleState Q A)
    (z : Q × A) (hz : z ∈ zs) (hb : Blocked s z.1) :
    ∃ outcome, Aux.patch owner z.1 z.2 outcome ∈ (install owner zs s).2 ∧ outcome ≠ .installed := by
  induction zs generalizing s with
  | nil => exact False.elim (List.not_mem_nil hz)
  | cons w ws ih =>
    rw [install_cons_aux]
    rcases List.mem_cons.mp hz with eq | hz
    · subst z
      exact ⟨_,List.mem_cons_self,blocked_classify s w.1 hb⟩
    · obtain ⟨outcome,hm,hn⟩ := ih _ hz (step_blocked owner w s z.1 hb)
      exact ⟨outcome,List.mem_cons_of_mem _ hm,hn⟩

theorem no_dropped_nodup (owner : Nat) (zs : Patch Q A) (s : OracleState Q A)
    (good : ¬ DroppedPatch owner (install owner zs s).2) : zs.Nodup := by
  induction zs generalizing s with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hz
      obtain ⟨outcome,hm,hn⟩ := blocked_record owner zs (step owner z s) z hz (step_self_blocked owner z s)
      apply good
      refine ⟨owner,z.1,z.2,outcome,?_,hn,Or.inl rfl⟩
      rw [install_cons_aux]
      exact List.mem_cons_of_mem _ hm
    · apply ih
      intro h
      obtain ⟨i,q,a,outcome,hm,hn,hi⟩ := h
      apply good
      refine ⟨i,q,a,outcome,?_,hn,hi⟩
      rw [install_cons_aux]
      exact List.mem_cons_of_mem _ hm

theorem duplicate_list_bad (owner : Nat) (zs : Patch Q A) (s : OracleState Q A)
    (duplicate : ¬ zs.Nodup) : ProgrammingBad owner (install owner zs s).2 := by
  classical
  apply Or.inl
  by_contra no
  exact duplicate (no_dropped_nodup owner zs s no)

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.install_cons_aux
#print axioms HonestCall.RevPublic.blocked_classify
#print axioms HonestCall.RevPublic.blocked_record
#print axioms HonestCall.RevPublic.no_dropped_nodup
#print axioms HonestCall.RevPublic.duplicate_list_bad
