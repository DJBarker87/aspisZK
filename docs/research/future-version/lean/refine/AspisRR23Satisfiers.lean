import AspisRR23ObserverGuards

/-! Joint abort model witnesses: satisfiability, not a privacy source instance.
The history domain has a nonempty witness; arbitrary infinite prior tables
are explicitly outside it. All source attachments use the SAME fixed source.
S1 uses the erased record law and its existing numerical delta. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
attribute [local instance] Classical.propDecidable

def abortRecord (tape : Tape) (h : History) : JointCall Tape :=
  ⟨AspisRR.Fixed.abortRecord h,tape⟩
def abortSimulator (tape : Tape) : Simulator Tape := fun _ h => [(abortRecord tape h,1)]
def abortCode (tape : Tape) (_ : Fin 1) (_ : Public) (h : History) :
    Program Bytes State (JointCall Tape) := .done (abortRecord tape h)

def abortSource : SourceCall :=
  ⟨[],⟨[],[],⟨[],[]⟩⟩,[],[],[],[],∅,∅,∅,none,∅,fun _ => none⟩
def abortObserver : SourceObserver Tape := fun _ _ _ => abortSource

def emptyInventory (_ : History) : PriorInventory := ⟨∅,∅⟩
def emptyKnowledge (_ : History) : Finset Bytes := ∅
def emptyReachable (h : History) : Prop := h.table = (fun _ => none) ∧ h.log = []

theorem empty_domain_inhabited : ∃ h, emptyReachable h :=
  ⟨⟨fun _ => none,[],[]⟩,rfl,rfl⟩

theorem empty_history_certified (h : History) (reached : emptyReachable h) :
    HistoryInvariant emptyInventory emptyKnowledge h := by
  rcases reached with ⟨table,log⟩
  simp [HistoryInvariant, emptyInventory, emptyKnowledge, table, log]

theorem abort_joint_law (tape : Tape) :
    JointLaw (abortSimulator tape) 1 (abortCode tape) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro x h
    simp [abortSimulator, IsLaw]
  · intro x h f
    simp [abortSimulator, abortCode, mean, lazyMean]

theorem abort_S2Plus (tape : Tape) :
    S2PlusFixed (abortSimulator tape) (fun _ _ => [([],1)])
      (fun _ _ _ => ∅) (fun _ _ _ => []) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x h
    refine ⟨rfl,?_⟩
    intro ow member positive
    have eq := List.mem_singleton.mp member
    subst ow
    simp [abortRecord, AspisRR.Fixed.abortRecord]
  · intro x h ow member positive
    have eq := List.mem_singleton.mp member
    subst ow
    simp [installed, abortRecord, AspisRR.Fixed.abortRecord]
  · intro x h ow member positive
    simp
  · intro x h ow member positive
    have eq := List.mem_singleton.mp member
    subst ow
    simp [installed, abortRecord, AspisRR.Fixed.abortRecord]

theorem abort_scope_order_publication (tape : Tape) (scope : ScopeObserver Tape)
    (pole commit : ChronologyObserver Tape) :
    S6PrimeFixed (abortSimulator tape) scope ∧
    PoleAfterCommitFixed (abortSimulator tape) pole commit ∧
    S4Fixed (abortSimulator tape) 0 (fun _ _ _ => none) := by
  refine ⟨?_,?_,?_⟩
  · intro x h ow member positive av read
    have eq := List.mem_singleton.mp member
    subst ow
    simp [abortRecord, AspisRR.Fixed.abortRecord] at read
  · intro x h ow member positive i av read
    have eq := List.mem_singleton.mp member
    subst ow
    simp [abortRecord, AspisRR.Fixed.abortRecord] at read
  · intro x h ow member positive
    have eq := List.mem_singleton.mp member
    subst ow
    exact ⟨by simp [abortRecord, AspisRR.Fixed.abortRecord],rfl⟩

theorem abort_fresh_causal_paths (tape : Tape) :
    DrawsFresh (abortSimulator tape) (fun _ _ _ => abortSource.draws)
      emptyReachable emptyInventory emptyKnowledge (fun _ => 0) (fun _ => 1) ∧
    DrawsCausal (abortSimulator tape) (abortObserver (Tape := Tape)) (fun _ _ _ => abortSource.draws) ∧
    SourcePathsFixed (abortSimulator tape) (fun _ _ _ => abortSource.draws)
      (fun _ _ _ _ => none) ∧
    SourcePathsAdmissible (abortObserver (Tape := Tape)) (fun _ _ _ _ => none) := by
  refine ⟨⟨empty_history_certified,?_⟩,?_,?_,?_⟩
  · intro x h
    refine ⟨le_refl _,by norm_num,?_⟩
    simp [probability, abortSimulator, abortSource, DrawHit, emptyInventory]
    split <;> norm_num
  · intro x h ow member positive h' ow' member' positive' coins answers metadata
    rfl
  · intro x h ow member positive H consistent i av root suffixes read annotation
    cases annotation
  · refine ⟨rfl,?_⟩
    intro x h r i
    simp [abortObserver, abortSource]

/-- Joint toy meets the unchanged six record obligations under the exact
record projection. It does not instantiate client/honest compiler identities. -/
theorem abort_record_six (tape : Tape) :
    records (abortSimulator tape) = AspisRR.Fixed.abortSimulator := by
  funext x h
  rfl

/-- A changed saved label is still rejected within the same instance, even
if conflict is true. Distinct ids deliberately have no equality requirement. -/
theorem changed_saved_label_fails (r : JointCall Tape)
    (trace : CompletionObserver Tape) (x : Public) (h : History)
    (id : CommitmentId) (root v w : State) (pos : Nat)
    (first : .save id root pos v ∈ trace x h r)
    (second : .save id root pos w ∈ trace x h r) (different : v ≠ w) :
    ¬ ImmutableCompletion (singletonSimulator r) trace := by
  intro good
  exact different ((good x h (r,1) (List.mem_singleton_self _) (by norm_num)).2.1
    id root pos v w first second)

/-- The repaired uniqueness predicate permits a root alias across two
independent commitment identities, with no root-injectivity premise. -/
theorem distinct_instances_allow_root_alias (id other : CommitmentId)
    (distinct : id ≠ other) (root v w : State) (pos : Nat) :
    ∀ key r p a b,
      .save key r p a ∈ ([.save id root pos v,.save other root pos w] : CompletionTrace) →
      .save key r p b ∈ ([.save id root pos v,.save other root pos w] : CompletionTrace) →
      a = b := by
  intro key r p a b ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, CompletionEvent.save.injEq] at ha hb
  rcases ha with ⟨ha,_,_,va⟩ | ⟨ha,_,_,va⟩ <;>
    rcases hb with ⟨hb,_,_,vb⟩ | ⟨hb,_,_,vb⟩
  · exact va.trans vb.symm
  · exact (distinct (ha.symm.trans hb)).elim
  · exact (distinct (hb.symm.trans ha)).elim
  · exact va.trans vb.symm

#print axioms empty_domain_inhabited
#print axioms empty_history_certified
#print axioms abort_joint_law
#print axioms abort_S2Plus
#print axioms abort_scope_order_publication
#print axioms abort_fresh_causal_paths
#print axioms abort_record_six
#print axioms changed_saved_label_fails
#print axioms distinct_instances_allow_root_alias
end AspisRR.Repaired
end
