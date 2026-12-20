import F2AverageSiteBudget

/-! Locate a divergence in the ordered trace, including the real KDF
nodes and all public queries even if the reply was absent. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical F2Reduction F2WitnessIdeal IdealKeyRecovery WitnessHardnessN1 HonestCall

abbrev ReplyStep (Q : Type) := (Key × Option Key) ⊕ (Q × Option AspisRR.Public)
variable {A Q T J : Type}
    (O S : Q → Option AspisRR.Public)

def path : Inter Q AspisRR.Public J → List (ReplyStep Q)
  | .done _ => []
  | .kdf q k => .inl q :: path (k (realKDF q))
  | .pub q k => .inr (q,O q) :: path (k (O q))

def derivations (t : List (ReplyStep Q)) :=
  t.filterMap fun | .inl q => some q | .inr _ => none

theorem path_count (p : Inter Q AspisRR.Public J) :
    derivations (path O p) = p.kdfQs O realKDF := by
  induction p with
  | done => rfl
  | kdf q k ih => exact congrArg (List.cons q) (ih (realKDF q))
  | pub q k ih => exact ih (O q)

def diverges (p : Inter Q AspisRR.Public J) (cap : Nat) :=
  ∃ (pre : List (ReplyStep Q)) (q : Q) (t u : List (ReplyStep Q)),
    O q ≠ S q ∧
    path O p = pre ++ .inr (q,O q) :: t ∧
    path S p = pre ++ .inr (q,S q) :: u ∧
    (derivations pre).length ≤ cap

theorem first_reply (p : Inter Q AspisRR.Public J)
    (h : replies O p ≠ replies S p) :
    ∃ (pre : List (ReplyStep Q)) (q : Q) (t u : List (ReplyStep Q)), O q ≠ S q ∧
      path O p = pre ++ .inr (q,O q) :: t ∧
      path S p = pre ++ .inr (q,S q) :: u := by
  induction p with
  | done => exact (h rfl).elim
  | kdf q k ih =>
    obtain ⟨l,x,t,u,hx,ht,hu⟩ := ih (realKDF q) h
    exact ⟨.inl q :: l,x,t,u,hx,congrArg (List.cons _) ht,congrArg (List.cons _) hu⟩
  | pub q k ih =>
    by_cases he : O q = S q
    · rw [replies,replies,← he] at h
      obtain ⟨l,x,t,u,hx,ht,hu⟩ := ih (O q) (fun d => h (congrArg (List.cons _) d))
      rw [path,path,← he]
      exact ⟨.inr (q,O q) :: l,x,t,u,hx,congrArg (List.cons _) ht,congrArg (List.cons _) hu⟩
    · exact ⟨[],q,_,_,he,rfl,rfl⟩

theorem first_counted (p : Inter Q AspisRR.Public J) (cap : Nat)
    (h : replies O p ≠ replies S p) (hc : (p.kdfQs O realKDF).length ≤ cap) :
    diverges O S p cap := by
  obtain ⟨l,q,t,u,hq,ht,hu⟩ := first_reply O S p h
  refine ⟨l,q,t,u,hq,ht,hu,?_⟩
  rw [← path_count,ht,derivations,List.filterMap_append,List.length_append] at hc
  exact (Nat.le_add_right _ _).trans hc

theorem candidate_diverges (D : RedData A Q T J) (a : A) (k : Key) (cap : Nat)
    (hc : ((D.adv a).kdfQs O realKDF).length ≤ cap)
    (h : firstKey (D.realCands a O) = k)
    (hg : (D.toSim.toQAlg.toAlg.output k a).1 ≠ k) :
    diverges O (D.ans a (D.table a k)) (D.adv a) cap := by
  apply first_counted _ _ _ _ _ hc
  intro he
  apply hg
  rw [← decoded_sim,← he,decoded_real,h]

#print axioms path_count
#print axioms first_reply
#print axioms first_counted
#print axioms candidate_diverges
end AspisE2E.F2Average
