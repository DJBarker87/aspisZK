import AspisRR154Toy

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

namespace DuplicateCharge

/-- A deterministic observation test, not a classified chronological provider.
Its purpose is necessity of the charged complement in residual inclusion. -/
def trace (f : Input) (l : Leaf) : Trace SRun (Outcome × Bool) :=
  let a := Round56.hidden f.statement l
  let b := Round56.hidden f.statement {l with position := l.position+1}
  .visit a.publicInput a.history a.call
    (.visit b.publicInput b.history b.call (.done (⟨f,[],[],0,0⟩,true)))

theorem duplicate (f : Input) (l : Leaf) (H : Bytes → State) :
    Round67.DuplicateHonestLeaf (run H (trace f l)) := by
  refine ⟨.C1,.C1,l,{l with position := l.position+1},?_,?_,?_,rfl⟩
  · exact ⟨Round56.hidden f.statement l,by simp [trace,run,Round56.hidden],
      l.label,false,false,(l.label,[]),by simp [Round56.hidden,Round47.replay]⟩
  · exact ⟨Round56.hidden f.statement {l with position := l.position+1},
      by simp [trace,run,Round56.hidden],l.label,false,false,(l.label,[]),
      by simp [Round56.hidden,Round47.replay]⟩
  · intro eq
    have pos := congrArg (fun c : CommitmentId × Tree × Nat => c.2.2) eq
    change l.position = l.position+1 at pos
    omega

theorem no_other_events (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (f : Input) (l : Leaf) (H : Bytes → State) :
    ¬ Round64.MissingLabelSHA2 D (run H (trace f l)) ∧
    ¬ Round56.Collision iv Q (run H (trace f l)) ∧
    ¬ Round80.Outside2 D (run H (trace f l)) ∧
    ¬ Round56.Reuse D (run H (trace f l)) := by
  have noRead (v : Invocation SRun) (event : Nat) (t : Tree) (m : Leaf) :
      ¬ Round56.LeafRead (run H (trace f l)) v event t m := by
    rintro ⟨fallback,pole,commit,origin,_,_,atRead⟩
    simp [trace,run] at atRead
  refine ⟨?_,?_,?_,?_⟩
  · rintro (⟨p,q,kind,k,v,id,t,_,_,event,m,read,_⟩ |
      ⟨p,q,kind,k,v,id,t,_,_,_,_,pos,event,m,_,read,_⟩)
    · exact noRead v event t m read
    · exact noRead v event t m read
  · change ¬ FS.hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      (emptyTable : Table Bytes State) []
    simp [FS.hitsBad]
  · rintro ⟨p,q,kind,k,v,id,t,_,_,pos,_,event,m,i,answer,read,_⟩
    exact noRead v event t m read
  · rintro ⟨p,q,kind,k,v,id,t,_,_,pos,_,k',v',event,t',m,_,read,_⟩
    exact noRead v' event t' m read

/-- Every parsed stored input admits this local residual-inclusion violator.
The parsed domain is inhabited by Pinned.pinned_parse_summed elsewhere. -/
theorem reused_event (f : Input) (p : Parsed)
    (parsed : AspisOneTx.parseSummed f.stored = some p) (base : Leaf)
    (H : Bytes → State) (coins : HonestIdeal.Coins) :
    let l := {base with label := committedRoot p 0}
    reused (trace f l) coins (run H (trace f l)) := by
  intro l
  refine ⟨rfl,by simp [NewStatement,trace,run],p,parsed,0,by omega,?_⟩
  change committedRoot p 0 ∈ Round37.produced (trace f l) Round47.drawn
    (eval H (erase (trace f l)))
  rw [Round37.produced_at]
  have root := (Round47.single_commit_boundary f.statement .C1 l l.label).1
  simp only [trace,run,List.flatMap_cons,List.flatMap_nil]
  apply List.mem_append_left
  change committedRoot p 0 ∈
    (Round47.drawn f.statement Provenance.empty.history
      (Round47.replay f.statement Provenance.empty.history
        ⟨[],[.commit .C1 l l.label false false (l.label,[])],none⟩)).roots
  rw [root]
  exact List.mem_singleton.mpr rfl

theorem numerical_violator (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (f : Input) (p : Parsed) (parsed : AspisOneTx.parseSummed f.stored = some p)
    (base : Leaf) (coins : HonestIdeal.Coins) :
    let l := {base with label := committedRoot p 0}
    let T := trace f l
    mass T (reused T coins) = 1 ∧
    mass T (Round117.acceptedResidual D iv Q T coins) = 0 ∧
    mass T Round67.DuplicateHonestLeaf = 1 ∧
    mass T (Round64.MissingLabelSHA2 D) = 0 ∧ mass T (Round56.Collision iv Q) = 0 ∧
    mass T (Round80.Outside2 D) = 0 ∧ mass T (Round56.Reuse D) = 0 := by
  intro l T
  have score (E : Round56.Observation → Prop) (b : ℚ)
      (constant : ∀ H, (if E (run H T) then (1:ℚ) else 0) = b) : mass T E = b := by
    unfold mass
    calc
      _ = lazyMean (Round104.materialize T) emptyTable (fun _ => b) := by
        apply OracleProgramLawExt.lazyMean_eq_of_eval
        intro H
        rw [Round104.materialize_eval]
        exact constant H
      _ = b := FS.lazyMean_const _ _ _
  refine ⟨score _ 1 (fun H => if_pos (reused_event f p parsed base H coins)),
    score _ 0 ?_,score _ 1 (fun H => if_pos (duplicate f l H)),
    score _ 0 ?_,score _ 0 ?_,score _ 0 ?_,score _ 0 ?_⟩
  · intro H
    apply if_neg
    exact fun h => h.2.2.2.1 (duplicate f l H)
  · intro H; exact if_neg (no_other_events D iv Q f l H).1
  · intro H; exact if_neg (no_other_events D iv Q f l H).2.1
  · intro H; exact if_neg (no_other_events D iv Q f l H).2.2.1
  · intro H; exact if_neg (no_other_events D iv Q f l H).2.2.2

/-- The other four zero-epsilon hypotheses hold, while the duplicate one fails.
The residual-only right side is numerically zero and reused acceptance is one. -/
theorem dropping_duplicate_false (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (f : Input) (p : Parsed) (parsed : AspisOneTx.parseSummed f.stored = some p)
    (base : Leaf) (coins : HonestIdeal.Coins) :
    let T := trace f {base with label := committedRoot p 0}
    MissingTarget T D 0 ∧ CollisionTarget T iv Q 0 ∧ OutsideTarget T D 0 ∧
    ReuseTarget T D 0 ∧ ¬ DuplicateTarget T 0 ∧
    ¬ (mass T (reused T coins) ≤ mass T (Round117.acceptedResidual D iv Q T coins) +
      mass T (Round64.MissingLabelSHA2 D) + mass T (Round56.Collision iv Q) +
      mass T (Round80.Outside2 D) + mass T (Round56.Reuse D)) := by
  intro T
  obtain ⟨a,r,d,m,c,o,u⟩ := numerical_violator D iv Q f p parsed base coins
  change mass T (reused T coins) = 1 at a
  change mass T (Round117.acceptedResidual D iv Q T coins) = 0 at r
  change mass T Round67.DuplicateHonestLeaf = 1 at d
  change mass T (Round64.MissingLabelSHA2 D) = 0 at m
  change mass T (Round56.Collision iv Q) = 0 at c
  change mass T (Round80.Outside2 D) = 0 at o
  change mass T (Round56.Reuse D) = 0 at u
  unfold MissingTarget CollisionTarget OutsideTarget ReuseTarget DuplicateTarget
  rw [a,r,d,m,c,o,u]
  norm_num

#print axioms duplicate
#print axioms no_other_events
#print axioms reused_event
#print axioms numerical_violator
#print axioms dropping_duplicate_false
end DuplicateCharge
end AspisRR.Round154
end
