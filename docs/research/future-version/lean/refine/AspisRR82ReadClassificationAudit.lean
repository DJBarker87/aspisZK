import AspisRR81HonestChildAudit

/-! Round 82 design audit. A universal classification of evaluated reads alone
cannot constrain read-free completion markers. No replacement honest premise
is installed by this diagnostic. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round82
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

/-- Arbitrary per-read relation, allowed to inspect the entire returned call,
statement, history, evaluated log and position. Thus even own-tree/instance
witnesses may occur in the relation. This is an audit schema, not source
conformance and not the proposed replacement premise. -/
def EveryReadExactlyOne {Seed Kind : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (R : Public → History → JointCall SRun → List (Bytes × State) →
      Nat → Bytes → State → Kind → Prop) : Prop :=
  ∀ seed x h H i a v,
    let z := eval (complete h.table H) (code seed x h)
    z.1[i]? = some (a,v) → ∃! k, R x h z.2 z.1 i a v k

/-- The marker claims a height-one root at a commit event. It makes no read. -/
def ghostRun (l : Leaf) : SRun :=
  ⟨[],[.treeBuilt l.instanceId .C1 1 0 l.root],none⟩

def ghostCode (l : Leaf) :
    Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .done (Round47.replay x h (ghostRun l))

/-- No choice of read kinds or own-call witnesses repairs the empty-log case. -/
theorem ghost_classified {Kind : Type} (l : Leaf)
    (R : Public → History → JointCall SRun → List (Bytes × State) →
      Nat → Bytes → State → Kind → Prop) :
    EveryReadExactlyOne (ghostCode l) R := by
  intro seed x h H i a v
  dsimp only
  intro hit
  simp [ghostCode,eval] at hit

/-- This fails a retained H4 clause, without a proposition-valued premise. -/
theorem ghost_not_h4 (x : Public) (l : Leaf) :
    ¬ Round77.HonestCodeWellFormed4 (ghostCode l) := by
  intro good
  have tree := (good.1.1.1 () x Provenance.empty.history (fun _ => l.label)).2
  obtain ⟨b,eventEq,_,valid,_⟩ := tree.2.2 0 l.instanceId .C1 1 0 l.root rfl
  cases b with
  | node j left right value =>
    change j = 0 at eventEq
    subst j
    obtain ⟨_,_,⟨v,p,c,o,hit,_⟩,_,_⟩ := valid
    simp [ghostCode,eval,Round47.replay,ghostRun,SRun.eventAt] at hit

/-- Nonempty version: a genuine commit and its valid depth-zero completion,
followed by the same invalid, read-free height-one completion. -/
def extraMarkerRun (l : Leaf) : SRun :=
  ⟨[],[.commit .C1 l l.label false false (l.label,[]),
    .treeBuilt l.instanceId .C1 0 0 l.root,
    .treeBuilt l.instanceId .C1 1 0 l.root],none⟩

/-- The sole read has a complete, valid owning tree in THIS returned run.
The additional marker does not affect that tree or its read. -/
theorem nonempty_owned_read (x : Public) (base : Leaf) (v : State) :
    let l := { base with label := v, root := v, position := 0 }
    let r := extraMarkerRun l
    let call := Round47.replay x Provenance.empty.history r
    call.log = [(l.address,v)] ∧
    Round49.Saved r .C1 l ∧
    (TreeBuild.leaf 0 l).valid x Provenance.empty.history r l.instanceId .C1 v 0 ∧
    r.eventAt 1 = some (.treeBuilt l.instanceId .C1 0 0 v) ∧
    ¬ WellFormedTree x Provenance.empty.history r := by
  intro l r call
  refine ⟨?_,?_,?_,rfl,?_⟩
  · rfl
  · exact ⟨v,false,false,(v,[]),by simp [r,extraMarkerRun,l]⟩
  · exact ⟨rfl,rfl,rfl,v,false,false,(v,[]),rfl,rfl⟩
  · intro tree
    obtain ⟨b,eventEq,_,valid,_⟩ := tree.2.2 2 l.instanceId .C1 1 0 v rfl
    cases b with
    | node j left right value =>
      change j = 0 at eventEq
      subst j
      obtain ⟨_,_,⟨w,p,c,o,hit,_⟩,_,_⟩ := valid
      simp [r,extraMarkerRun,SRun.eventAt] at hit

/-- Exact erasure, hence exact replay, including cache hits: this change adds
no oracle operation at all. Even replay/log equality cannot detect it. -/
theorem marker_erasure (l : Leaf) :
    (extraMarkerRun l).erase = (completedSingle .C1 l).erase := rfl

/-- The pure every-read schema cannot imply H4, whatever the enumerated kinds
and whatever the per-read ownership/statement relation. -/
theorem classification_alone_insufficient {Kind : Type} (x : Public) (l : Leaf)
    (R : Public → History → JointCall SRun → List (Bytes × State) →
      Nat → Bytes → State → Kind → Prop) :
    ¬ (∀ code : Unit → Public → History → Program Bytes State (JointCall SRun),
      EveryReadExactlyOne code R → Round77.HonestCodeWellFormed4 code) := by
  intro implies
  exact ghost_not_h4 x l (implies (ghostCode l) (ghost_classified l R))

#print axioms ghost_classified
#print axioms ghost_not_h4
#print axioms nonempty_owned_read
#print axioms marker_erasure
#print axioms classification_alone_insufficient
end AspisRR.Round82
end
