import AspisRR65AllOpeningCoverage

/-! Authorized sixth charged event. It concerns structured honest saves, not
ordinary observer saves. The diagnostic records the remaining association gap;
it does not replace the requested accepted-experiment coverage theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round67
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

/-- An actual structured commit in a completed honest invocation. Neither
public visibility nor uniqueness is included in this predicate. -/
def HonestSave (calls : List (Invocation SRun)) (t : Tree) (l : Leaf) : Prop :=
  ∃ v ∈ calls, Round49.Saved v.call.privateRun t l

/-- Exact coordinates authorized by the Round66 ruling. Root is deliberately
not added to the coordinate; doing so would change the requested event. -/
def coordinate (t : Tree) (l : Leaf) := (l.instanceId,t,l.position)

/-- Sixth charged event, on the same observation as the other events.
The two distinct save coordinates have the identical unhashed leaf input.
This is an EVENT ADDITION; no existing event or observer is edited. -/
def DuplicateHonestLeaf (z : Round56.Observation) : Prop :=
  ∃ t u l m, HonestSave z.2.2.2 t l ∧ HonestSave z.2.2.2 u m ∧
    coordinate t l ≠ coordinate u m ∧ l.address = m.address

/-- Adding this event conservatively widens the existing charged union. -/
theorem widens (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (z : Round56.Observation) :
    (Round56.Reuse D z ∨ Round56.Outside D z ∨ Round64.MissingLabelSHA2 D z ∨
      Round56.Collision iv Q z) →
    (Round56.Reuse D z ∨ Round56.Outside D z ∨ Round64.MissingLabelSHA2 D z ∨
      Round56.Collision iv Q z ∨ DuplicateHonestLeaf z) := by
  rintro (h | h | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem duplicate_satisfier (o : Outcome) (x : Public) (l : Leaf) :
    let m := { l with position := l.position + 1 }
    DuplicateHonestLeaf (Round56.testObservation o [] []
      [Round56.hidden x l,Round56.hidden x m]) := by
  intro m
  refine ⟨.C1,.C1,l,m,?_,?_,?_,rfl⟩
  · exact ⟨Round56.hidden x l,by simp [Round56.testObservation],⟨l.label,false,false,(l.label,[]),by
      simp [Round56.hidden,Round47.replay]⟩⟩
  · exact ⟨Round56.hidden x m,by simp [Round56.testObservation],⟨m.label,false,false,(m.label,[]),by
      simp [Round56.hidden,Round47.replay]⟩⟩
  · intro eq
    have pos := congrArg (fun c : CommitmentId × Tree × Nat => c.2.2) eq
    change l.position = l.position + 1 at pos
    omega

theorem duplicate_violator (o : Outcome) (x : Public) (l : Leaf) :
    ¬ DuplicateHonestLeaf
      (Round56.testObservation o [] [] [Round56.hidden x l]) := by
  have uniqueSave (t : Tree) (m : Leaf)
      (saved : HonestSave [Round56.hidden x l] t m) : t = .C1 ∧ m = l := by
    obtain ⟨v,mem,save⟩ := saved
    have eq : v = Round56.hidden x l := by simpa using mem
    subst v
    simpa [Round49.Saved,Round56.hidden,Round47.replay] using save
  rintro ⟨t,u,a,b,ha,hb,diff,_⟩
  obtain ⟨rfl,rfl⟩ := uniqueSave t a ha
  obtain ⟨rfl,rfl⟩ := uniqueSave u b hb
  exact diff rfl

/-- What nonduplication actually gives: equal input of TWO saves identifies
only their (instance, tree, position), not their entire Leaf records. -/
theorem saved_coordinates (z : Round56.Observation) (t u : Tree) (l m : Leaf)
    (off : ¬ DuplicateHonestLeaf z) (a : HonestSave z.2.2.2 t l)
    (b : HonestSave z.2.2.2 u m) (eq : l.address = m.address) :
    coordinate t l = coordinate u m := by
  by_contra different
  exact off ⟨t,u,l,m,a,b,different,eq⟩

/-- The ordinary constructor retains the original save/opening language.
It has no structured commit and therefore no honest save charged above. -/
def observerRun (l : Leaf) : SRun :=
  ⟨[],[.ordinary (.save l),.ordinary (.opening l)],none⟩

def observer (x : Public) (l : Leaf) : Invocation SRun :=
  ⟨x,Provenance.empty.history,Round47.replay x Provenance.empty.history (observerRun l),[]⟩

theorem observer_visible (x : Public) (l : Leaf) : Round56.Visible (observer x l) l := by
  simp [Round56.Visible,observer,observerRun,Round47.opened,Round47.trace,
    Round47.eraseCall,Round47.replay,SRun.erase,SEvent.erase,
    PVSim.Round23.openedObserver,PVSim.Round23.trace,opened,execute,
    PVSim.Round23.step,readOne,Provenance.empty,
    Repaired.completeEntry,Leaf.address]

/-- This observer-only code satisfies the ENTIRE retained honest-code
predicate, for every history and oracle, with no structured saves/builds.
It is not asserted to be the pinned client's code. -/
def observerCode (l : Leaf) :
    Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .done (Round47.replay x h (observerRun l))

theorem observer_code_wellformed (l : Leaf) :
    Round54.HonestCodeWellFormed2 (observerCode l) := by
  have noSave (t : Tree) (m : Leaf) : ¬ Round49.Saved (observerRun l) t m := by
    simp [Round49.Saved,observerRun]
  have noEvent (j : Nat) (e : SEvent)
      (a : e ≠ .ordinary (.save l)) (b : e ≠ .ordinary (.opening l)) :
      (observerRun l).eventAt j ≠ some e := by
    cases j with
    | zero => simp [SRun.eventAt,observerRun,Ne.symm a]
    | succ j => cases j <;> simp [SRun.eventAt,observerRun,Ne.symm b]
  constructor
  · intro seed x h H
    change Round49.WellFormedCommit x h (observerRun l) ∧
      WellFormedTree x h (observerRun l)
    refine ⟨?_,?_,?_,?_⟩
    · intro before after t m v p c o eq
      have mem : SEvent.commit t m v p c o ∈ (observerRun l).events := by
        rw [eq]; simp
      simp [observerRun] at mem
    · intro t m saved; exact False.elim (noSave t m saved)
    · intro j id t level index le re left right answer pole commit origin hit
      exact False.elim (noEvent j _ (by simp) (by simp) hit)
    · intro done id t n rootEvent root hit
      exact False.elim (noEvent done _ (by simp) (by simp) hit)
  · intro seed x h H
    dsimp only
    intro root mem
    change root ∈ (Round47.drawn x h (Round47.replay x h (observerRun l))).roots at mem
    simp [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
      PVSim.Round23.drawn,drawData,receivedRoots,observerRun,SRun.erase,SEvent.erase] at mem

/-- A real owning commit and a visible equal-input/equal-label leaf, with no
second honest save. The latter is not the owner, and Available fails.
This refutes the local promotion even off the EXACT Collision event.
This is not a counterexample to a full accepted reused-root execution. -/
theorem visible_not_owner_off_events (o : Outcome) (x : Public) (iv : State)
    (base : Leaf) :
    ∃ l : Leaf,
      let m := { l with position := l.position + 1 }
      let z := Round56.testObservation o [(l.address,l.label)] [.simulator]
        [Round56.hidden x l,observer x m]
      HonestSave z.2.2.2 .C1 l ∧
      Round56.Visible (observer x m) m ∧
      m.instanceId = l.instanceId ∧ m.root = l.root ∧
      m.address = l.address ∧ m.label = l.label ∧ m ≠ l ∧
      ¬ DuplicateHonestLeaf z ∧ ¬ Round56.Collision iv 1 z ∧
      ¬ Round56.Available z.2.2.2 z.2.2.2.length l.instanceId l.root
        l.position l.address l.label := by
  obtain ⟨v,notIV,notPred⟩ := Round52.safe_answer iv base.address
  let l := { base with label := v }
  let m := { l with position := l.position + 1 }
  refine ⟨l,?_,observer_visible x m,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · exact ⟨Round56.hidden x l,by simp [Round56.testObservation],⟨l.label,false,false,(l.label,[]),by
      simp [Round56.hidden,Round47.replay]⟩⟩
  · intro eq
    have pos := congrArg Leaf.position eq
    change l.position + 1 = l.position at pos
    omega
  · have uniqueSave (t : Tree) (q : Leaf)
        (saved : HonestSave [Round56.hidden x l,observer x m] t q) : t = .C1 ∧ q = l := by
      obtain ⟨w,mem,save⟩ := saved
      rcases List.mem_cons.mp mem with eq | mem
      · subst w
        simpa [Round49.Saved,Round56.hidden,Round47.replay] using save
      · have eq : w = observer x m := by simpa using mem
        subst w
        simp [Round49.Saved,observer,observerRun,Round47.replay] at save
    rintro ⟨t,u,a,b,ha,hb,diff,_⟩
    obtain ⟨rfl,rfl⟩ := uniqueSave t a ha
    obtain ⟨rfl,rfl⟩ := uniqueSave u b hb
    exact diff rfl
  · change ¬ FS.hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 1)
      FS.emptyTable [(l.address,l.label)]
    simp only [FS.hitsBad,FS.emptyTable,true_and,or_false]
    rintro ⟨_,eq | old | parsed⟩
    · exact notIV eq
    · obtain ⟨_,impossible⟩ := old; cases impossible
    · obtain ⟨j,address,eq | impossible,hit⟩ := parsed
      · subst address; exact notPred j hit
      · exact impossible rfl
  · change ¬ Round56.Available [Round56.hidden x l,observer x m] 2
      l.instanceId l.root l.position l.address l.label
    rintro ⟨k,w,q,_,hit,visible,_,_,pos,_,_⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst w
      simp [Round56.Visible,Round56.hidden,Round47.replay,SRun.erase,SEvent.erase] at visible
    | succ k =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hit
        subst w
        have same : q = m := by
          simpa [observer,observerRun,Round47.replay,SRun.erase,SEvent.erase] using visible.1
        subst q
        change l.position + 1 = l.position at pos
        omega
      | succ k => simp at hit

#print axioms widens
#print axioms duplicate_satisfier
#print axioms duplicate_violator
#print axioms saved_coordinates
#print axioms observer_visible
#print axioms observer_code_wellformed
#print axioms visible_not_owner_off_events
end AspisRR.Round67
end
