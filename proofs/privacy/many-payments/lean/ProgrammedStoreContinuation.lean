import ProgrammedStoreRelation
set_option autoImplicit false
namespace ManySpend.StoreRelation
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx Store SimStore X Y : Type}
variable [DecidableEq Q]

/-- Run only the reached continuation. Its log inclusion is inherited from
its actual left endpoint, rather than imposed on unused seeds or branches. -/
theorem bind_continue (R : SimStore → SimStore → Prop) (H : Q → A) (state : OracleState Q A)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (p q : PTrace Public Request Publication Q A Ctx (X × Store × SimStore))
    (f g : X × Store × SimStore → PTrace Public Request Publication Q A Ctx (Y × Store × SimStore))
    (h : Agree R (p.runFrom H state) (q.runFrom H state))
    (incl : ∀ e ∈ entries ((p.bind f).runFrom H state).journal, e ∈ log)
    (next : ∀ x st st' ss tt state, R ss tt →
      (∀ e ∈ entries ((f (x,st,ss)).runFrom H state).journal, e ∈ log) →
      Agree R ((f (x,st,ss)).runFrom H state) ((g (x,st',tt)).runFrom H state)) :
    Agree R ((p.bind f).runFrom H state) ((q.bind g).runFrom H state) := by
  apply bind R H state p q f g h
  have hi : ∀ e ∈ entries ((f (p.runFrom H state).result).runFrom H (p.runFrom H state).final).journal, e ∈ log := by
    intro e he
    apply incl e
    rw [runFrom_bind,entries_append]
    exact List.mem_append_right _ he
  have hn := next (p.runFrom H state).result.1 (p.runFrom H state).result.2.1
    (q.runFrom H state).result.2.1 (p.runFrom H state).result.2.2
    (q.runFrom H state).result.2.2 (p.runFrom H state).final h.2.2.2 hi
  change Agree R ((f (p.runFrom H state).result).runFrom H (p.runFrom H state).final)
    ((g ((q.runFrom H state).result.1,(q.runFrom H state).result.2.1,
      (q.runFrom H state).result.2.2)).runFrom H (q.runFrom H state).final)
  rw [← h.1,← h.2.2.1]
  exact hn

 theorem mark_continue (R : SimStore → SimStore → Prop) (H : Q → A) (state : OracleState Q A)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (e : Event Public Request Publication Ctx)
    (p q : PTrace Public Request Publication Q A Ctx (X × Store × SimStore))
    (incl : ∀ a ∈ entries ((PTrace.mark e p).runFrom H state).journal, a ∈ log)
    (next : (∀ a ∈ entries (p.runFrom H state).journal, a ∈ log) →
      Agree R (p.runFrom H state) (q.runFrom H state)) :
    Agree R ((PTrace.mark e p).runFrom H state) ((PTrace.mark e q).runFrom H state) := by
  apply mark R H state e p q
  apply next
  intro a ha
  exact incl a (List.mem_cons_of_mem _ ha)
end ManySpend.StoreRelation
#print axioms ManySpend.StoreRelation.bind_continue
#print axioms ManySpend.StoreRelation.mark_continue
