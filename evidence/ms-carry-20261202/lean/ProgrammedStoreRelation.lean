import ProgrammedPrefixRequests

/-! Relational interpreter facts keep full journals and programmed state while
ignoring the dormant native store. No budget or absence-of-bad premise occurs. -/
set_option autoImplicit false
namespace ManySpend.StoreRelation
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx Store SimStore X Y : Type}
variable [DecidableEq Q]

def Agree (R : SimStore → SimStore → Prop)
    (a b : PRun Public Request Publication Q A Ctx (X × Store × SimStore)) : Prop :=
  a.result.1 = b.result.1 ∧ a.journal = b.journal ∧ a.final = b.final ∧
    R a.result.2.2 b.result.2.2

 theorem bind (R : SimStore → SimStore → Prop) (H : Q → A) (state : OracleState Q A)
    (p q : PTrace Public Request Publication Q A Ctx (X × Store × SimStore))
    (f g : X × Store × SimStore → PTrace Public Request Publication Q A Ctx (Y × Store × SimStore))
    (h : Agree R (p.runFrom H state) (q.runFrom H state))
    (next : Agree R ((f (p.runFrom H state).result).runFrom H (p.runFrom H state).final)
      ((g (q.runFrom H state).result).runFrom H (q.runFrom H state).final)) :
    Agree R ((p.bind f).runFrom H state) ((q.bind g).runFrom H state) := by
  rcases h with ⟨_,hj,_,_⟩
  rcases next with ⟨ho,hj',hs,hr⟩
  simp only [runFrom_bind,Agree]
  exact ⟨ho,by rw [hj,hj'],hs,hr⟩

 theorem mark (R : SimStore → SimStore → Prop) (H : Q → A) (state : OracleState Q A)
    (e : Event Public Request Publication Ctx)
    (p q : PTrace Public Request Publication Q A Ctx (X × Store × SimStore))
    (h : Agree R (p.runFrom H state) (q.runFrom H state)) :
    Agree R ((PTrace.mark e p).runFrom H state) ((PTrace.mark e q).runFrom H state) := by
  rcases h with ⟨ho,hj,hs,hr⟩
  exact ⟨ho,by simp only [PTrace.runFrom]; rw [hj],hs,hr⟩

variable {Secrets Witness Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

 theorem external (R : SimStore → SimStore → Prop)
    (read : ∀ q a ss tt, R ss tt → R (RP.base.simObserveRead q a ss) (RP.base.simObserveRead q a tt))
    (origin : Origin) (p : Program Q A X) (H : Q → A) :
    ∀ st st' ss tt state, R ss tt →
    Agree R ((embed (HonestCall.external RP.base origin p st ss)).runFrom H state)
      ((embed (HonestCall.external RP.base origin p st' tt)).runFrom H state) := by
  induction p with
  | done x => intro st st' ss tt state h; exact ⟨rfl,rfl,rfl,h⟩
  | ask q next ih =>
    intro st st' ss tt state h
    obtain ⟨ho,hj,hs,hr⟩ := ih (effective state.patches H q) _ _ _ _
      {state with reads := (q,origin)::state.reads} (read q _ ss tt h)
    exact ⟨ho,by simp only [HonestCall.external,embed,PTrace.runFrom]; rw [hj],hs,hr⟩

 theorem checked (R : SimStore → SimStore → Prop)
    (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request)
    (st st' : Store) (ss tt : SimStore) (H : Q → A) (state : OracleState Q A)
    (h : R ss tt)
    (phase : let a := (simPhaseCall RP i c r (RP.base.publicOf d.family c r) ss
        (d.simSamplerCoins i) (d.simCodeCoins i)).runFrom H state
      let b := (simPhaseCall RP i c r (RP.base.publicOf d.family c r) tt
        (d.simSamplerCoins i) (d.simCodeCoins i)).runFrom H state
      a.result.1 = b.result.1 ∧ a.journal = b.journal ∧ a.final = b.final ∧ R a.result.2 b.result.2) :
    Agree R ((pcheckedCall RP .simulated d i c r st ss).runFrom H state)
      ((pcheckedCall RP .simulated d i c r st' tt).runFrom H state) := by
  rcases phase with ⟨ho,hj,hs,hr⟩
  simp only [pcheckedCall]
  split
  · simp only [Agree,PTrace.runFrom,runFrom_bind,List.append_nil]
    exact ⟨ho,by rw [hj],hs,hr⟩
  · exact ⟨rfl,rfl,rfl,h⟩
end ManySpend.StoreRelation
#print axioms ManySpend.StoreRelation.bind
#print axioms ManySpend.StoreRelation.mark
#print axioms ManySpend.StoreRelation.external
#print axioms ManySpend.StoreRelation.checked
