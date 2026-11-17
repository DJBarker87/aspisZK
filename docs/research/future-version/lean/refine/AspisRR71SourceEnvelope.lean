import AspisRR71HistoricalCap

/-! Propagation of the brief's named syntactic honest-call envelope, not
source conformance. It covers the whole returned SRun even on refusal. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round71
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace

/-- Explicit formulation of obligation 7's fixed honest-call source envelope.
This is retained for client attachment, NOT derived from HonestCodeWellFormed3
or S2+'s distinct-address cap. No cardinality of a coverage set is a premise. -/
def SourceOpeningBudget {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H,
    OpeningBudget (eval (complete h.table H) (code seed x h)).2.privateRun

/-- Proof-local traversal; operational exports derive it from source budget. -/
def BudgetVisits (H : Bytes → State) {O : Type} : VisitTrace.Trace SRun O → Prop
  | .done _ => True
  | .ask _ a next => BudgetVisits H (next (H a))
  | .visit _ _ call next => OpeningBudget call.privateRun ∧ BudgetVisits H next

variable {Seed O R : Type}

theorem budget_lift (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → VisitTrace.Trace SRun R)
    (tail : BudgetVisits H (k (eval H P).2)) :
    BudgetVisits H (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem budget_seq (H : Bytes → State) (P : VisitTrace.Trace SRun O)
    (k : O → VisitTrace.Trace SRun R) (head : BudgetVisits H P)
    (tail : BudgetVisits H (k (eval H (VisitTrace.erase P)).2)) :
    BudgetVisits H (seq P k) := by
  induction P with
  | done o => exact tail
  | ask origin a next ih => exact ih (H a) head tail
  | visit x h call next ih => exact ⟨head.1,ih head.2 tail⟩

theorem budget_invoke (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : SourceOpeningBudget code) (seed : Seed) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → VisitTrace.Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table → BudgetVisits H (k reply hh)) :
    BudgetVisits H (invoke (code seed) x h k) := by
  unfold invoke
  apply budget_lift
  have good := track_agrees H (code seed x h) h agree
  have roots := honest seed x h H
  rw [complete_agrees H h.table agree] at roots
  rw [track_eval] at good ⊢
  exact ⟨roots,tail _ _ good⟩

theorem budget_game (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : SourceOpeningBudget code) (nc pc : Nat → Seed) (adv : Adversary)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (agree : TableAgrees H h.table) :
    BudgetVisits H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih =>
    exact ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a),h.log++[(a,H a)],h.replies⟩ (agrees_put H h.table agree a)
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · rw [VisitTrace.game,if_pos rel]
      apply budget_invoke H code honest (pc j) x h agree
      intro reply hh good
      exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good
    · rw [VisitTrace.game,if_neg rel]
      exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies++[none]⟩ agree
  | prove_h i k ih =>
    unfold VisitTrace.game
    apply budget_lift
    have good := track_agrees H (sample i (nc j)) h agree
    rw [track_eval] at good ⊢
    apply budget_invoke H code honest (pc j) _ _ good
    intro reply hh good'
    exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good'

theorem budget_member (H : Bytes → State) (T : VisitTrace.Trace SRun O)
    (good : BudgetVisits H T) (v : Invocation SRun)
    (member : v ∈ (VisitTrace.run H T).2.2.2) :
    OpeningBudget v.call.privateRun := by
  induction T with
  | done o => cases member
  | ask origin a next ih => exact ih (H a) good member
  | visit x h call next ih =>
    rcases List.mem_cons.mp member with eq | mem
    · subst v; exact good.1
    · exact ih good.2 mem

/-- Source envelope transported to exactly the experiment invocation list. -/
theorem operational_budgets (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (sourceBudget : SourceOpeningBudget code) (nc pc : Nat → Seed)
    (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    ∀ v ∈ (VisitTrace.run H T).2.2.2, OpeningBudget v.call.privateRun := by
  intro G T v mem
  apply budget_member H T _ v mem
  apply budget_seq H _ _ (budget_game H sample code sourceBudget nc pc adv
    0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
  apply budget_lift
  trivial

/-- Non-vacuous compatibility with the existing all-history honest clauses. -/
theorem budget_satisfier : SourceOpeningBudget Round49.emptyCode := by
  intro seed x h H
  simp [Round49.emptyCode,eval,Round47.replay,OpeningBudget,openings,SRun.erase]

/-- Distinct-address accounting alone is weaker than an occurrence budget.
This is a local observer diagnostic, not an accepted-context counterexample. -/
def repeatedOpenings (l : Leaf) : SRun :=
  ⟨[],(List.range 67).map fun i => .ordinary (.opening {l with position := i}),none⟩

theorem address_bound_insufficient (x : Public) (h : History) (l : Leaf) :
    (Round47.opened x h (Round47.replay x h (repeatedOpenings l))).card ≤ 66 ∧
      ¬ OpeningBudget (repeatedOpenings l) := by
  constructor
  · have eq : Round47.opened x h (Round47.replay x h (repeatedOpenings l)) =
        {l.address} := by
      ext a
      simp [Round47.opened,Round47.eraseCall,PVSim.Round23.openedObserver,
        Round47.replay,PVSim.Round23.replay,PVSim.Round23.opened,repeatedOpenings,
        SRun.erase,List.flatMap_map,SEvent.erase,Leaf.address,
        show ∃ i : Nat, i < 67 from ⟨0,by omega⟩,eq_comm]
    rw [eq]
    simp
  · simp [OpeningBudget,openings,repeatedOpenings,SRun.erase,List.flatMap_map,SEvent.erase,← List.map_eq_flatMap]

#print axioms budget_lift
#print axioms budget_seq
#print axioms budget_invoke
#print axioms budget_game
#print axioms budget_member
#print axioms operational_budgets
#print axioms budget_satisfier
#print axioms address_bound_insufficient
end AspisRR.Round71
end
