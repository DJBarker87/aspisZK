import AspisRR69PositionInterface

/-! Derived observer/save association. None of the proof-local predicates is
an added honest-code hypothesis. All are derived from the named premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round69
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable
variable {Seed O R : Type}

/-- readOne never manufactures a save. -/
theorem read_save (s : Acc) (av : Bytes × State) (l : Leaf) :
    l.saved ∈ (readOne s av).tr ↔ l.saved ∈ s.tr := by
  simp [readOne,Leaf.saved]

theorem reads_save (s : Acc) (rs : List (Bytes × State)) (l : Leaf) :
    l.saved ∈ (rs.foldl readOne s).tr ↔ l.saved ∈ s.tr := by
  induction rs generalizing s with
  | nil => rfl
  | cons av rs ih => simpa only [List.foldl_cons,ih,read_save]

theorem step_save (x : Public) (s : Acc) (e : Event) (l : Leaf) :
    l.saved ∈ (PVSim.Round23.step x s e).tr →
      l.saved ∈ s.tr ∨ ∃ m, e = .save m ∧ m.saved = l.saved := by
  cases e with
  | save m =>
    simp only [PVSim.Round23.step,List.mem_append,List.mem_singleton]
    intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨m,rfl,h.symm⟩
  | opening m =>
    cases hit : s.table m.address with
    | none => simp [PVSim.Round23.step,hit,readOne,Leaf.saved,Leaf.install]
    | some v => simp [PVSim.Round23.step,hit,read_save]
  | «prefix» a d b =>
    intro h
    exact Or.inl ((reads_save _ _ l).mp h)
  | query f v p c o =>
    intro h
    exact Or.inl ((reads_save _ _ l).mp h)

theorem events_save (x : Public) (s : Acc) (es : List Event) (l : Leaf)
    (hit : l.saved ∈ (es.foldl (PVSim.Round23.step x) s).tr) :
    l.saved ∈ s.tr ∨ ∃ m, .save m ∈ es ∧ m.saved = l.saved := by
  induction es generalizing s with
  | nil => exact Or.inl hit
  | cons e es ih =>
    rcases ih _ hit with prior | ⟨m,mem,eq⟩
    · rcases step_save x s e l prior with prior | ⟨m,eq,hm⟩
      · exact Or.inl prior
      · exact Or.inr ⟨m,by simp [eq],hm⟩
    · exact Or.inr ⟨m,List.mem_cons_of_mem _ mem,eq⟩

/-- Visible metadata has a genuine structured saving leaf, but its address
need not equal the opening annotation. Only saved metadata is transported. -/
theorem visible_save (v : Invocation SRun) (l : Leaf)
    (structured : Round68.RunSavesStructured v.call.privateRun)
    (visible : Round56.Visible v l) :
    ∃ t m, Round49.Saved v.call.privateRun t m ∧
      m.instanceId = l.instanceId ∧ m.position = l.position ∧ m.label = l.label := by
  have hit := visible.2.2
  change l.saved ∈ (execute v.publicInput v.history v.call.privateRun.erase).tr at hit
  rcases events_save v.publicInput ⟨v.history.table,[],[],[],false⟩ _ l hit with h | ⟨m,mem,eq⟩
  · cases h
  obtain ⟨t,saved⟩ := Round68.erased_save _ structured m mem
  have metadata : m.instanceId = l.instanceId ∧ m.root = l.root ∧
      m.position = l.position ∧ m.label = l.label := by
    simpa only [Leaf.saved,CompletionEvent.save.injEq] using eq
  exact ⟨t,m,saved,metadata.1,metadata.2.2.1,metadata.2.2.2⟩

def StructuredVisits (H : Bytes → State) {O : Type} : VisitTrace.Trace SRun O → Prop
  | .done _ => True
  | .ask _ a next => StructuredVisits H (next (H a))
  | .visit _ _ call next =>
      Round68.RunSavesStructured call.privateRun ∧ StructuredVisits H next

theorem structured_lift (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → VisitTrace.Trace SRun R)
    (tail : StructuredVisits H (k (eval H P).2)) :
    StructuredVisits H (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem structured_seq (H : Bytes → State) (P : VisitTrace.Trace SRun O)
    (k : O → VisitTrace.Trace SRun R) (head : StructuredVisits H P)
    (tail : StructuredVisits H (k (eval H (VisitTrace.erase P)).2)) :
    StructuredVisits H (seq P k) := by
  induction P with
  | done o => exact tail
  | ask origin a next ih => exact ih (H a) head tail
  | visit x h call next ih => exact ⟨head.1,ih head.2 tail⟩

theorem structured_invoke (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round68.SavesStructured code) (seed : Seed) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → VisitTrace.Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table → StructuredVisits H (k reply hh)) :
    StructuredVisits H (invoke (code seed) x h k) := by
  unfold invoke
  apply structured_lift
  have good := track_agrees H (code seed x h) h agree
  have roots := honest seed x h H
  rw [complete_agrees H h.table agree] at roots
  rw [track_eval] at good ⊢
  exact ⟨roots,tail _ _ good⟩

theorem structured_game (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round68.SavesStructured code) (nc pc : Nat → Seed) (adv : Adversary)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (agree : TableAgrees H h.table) :
    StructuredVisits H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih =>
    exact ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a),h.log++[(a,H a)],h.replies⟩ (agrees_put H h.table agree a)
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · rw [VisitTrace.game,if_pos rel]
      apply structured_invoke H code honest (pc j) x h agree
      intro reply hh good
      exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good
    · rw [VisitTrace.game,if_neg rel]
      exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies++[none]⟩ agree
  | prove_h i k ih =>
    unfold VisitTrace.game
    apply structured_lift
    have good := track_agrees H (sample i (nc j)) h agree
    rw [track_eval] at good ⊢
    apply structured_invoke H code honest (pc j) _ _ good
    intro reply hh good'
    exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good'

theorem structured_member (H : Bytes → State) (T : VisitTrace.Trace SRun O)
    (good : StructuredVisits H T) (v : Invocation SRun)
    (member : v ∈ (VisitTrace.run H T).2.2.2) :
    Round68.RunSavesStructured v.call.privateRun := by
  induction T with
  | done o => cases member
  | ask origin a next ih => exact ih (H a) good member
  | visit x h call next ih =>
    rcases List.mem_cons.mp member with eq | mem
    · subst v; exact good.1
    · exact ih good.2 mem

#print axioms read_save
#print axioms reads_save
#print axioms step_save
#print axioms events_save
#print axioms visible_save
#print axioms structured_lift
#print axioms structured_seq
#print axioms structured_invoke
#print axioms structured_game
#print axioms structured_member
end AspisRR.Round69
end
