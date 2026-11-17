# Round 82 exact diagnostic statements

Complete numbered source. All are authored-model audit theorems; no client refinement.
No proposition-valued hypotheses. The relation R is arbitrary data of the indicated type, not assumed to hold.
The universal implication negated in classification_alone_insufficient is the proposition being refuted.

```lean
   1 import AspisRR81HonestChildAudit
   2 
   3 /-! Round 82 design audit. A universal classification of evaluated reads alone
   4 cannot constrain read-free completion markers. No replacement honest premise
   5 is installed by this diagnostic. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round82
   9 open FS FS2 AspisV8PairedCommitment AspisR1
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisRR.VisitTrace Round50
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- Arbitrary per-read relation, allowed to inspect the entire returned call,
  18 statement, history, evaluated log and position. Thus even own-tree/instance
  19 witnesses may occur in the relation. This is an audit schema, not source
  20 conformance and not the proposed replacement premise. -/
  21 def EveryReadExactlyOne {Seed Kind : Type}
  22     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
  23     (R : Public → History → JointCall SRun → List (Bytes × State) →
  24       Nat → Bytes → State → Kind → Prop) : Prop :=
  25   ∀ seed x h H i a v,
  26     let z := eval (complete h.table H) (code seed x h)
  27     z.1[i]? = some (a,v) → ∃! k, R x h z.2 z.1 i a v k
  28 
  29 /-- The marker claims a height-one root at a commit event. It makes no read. -/
  30 def ghostRun (l : Leaf) : SRun :=
  31   ⟨[],[.treeBuilt l.instanceId .C1 1 0 l.root],none⟩
  32 
  33 def ghostCode (l : Leaf) :
  34     Unit → Public → History → Program Bytes State (JointCall SRun) :=
  35   fun _ x h => .done (Round47.replay x h (ghostRun l))
  36 
  37 /-- No choice of read kinds or own-call witnesses repairs the empty-log case. -/
  38 theorem ghost_classified {Kind : Type} (l : Leaf)
  39     (R : Public → History → JointCall SRun → List (Bytes × State) →
  40       Nat → Bytes → State → Kind → Prop) :
  41     EveryReadExactlyOne (ghostCode l) R := by
  42   intro seed x h H i a v
  43   dsimp only
  44   intro hit
  45   simp [ghostCode,eval] at hit
  46 
  47 /-- This fails a retained H4 clause, without a proposition-valued premise. -/
  48 theorem ghost_not_h4 (x : Public) (l : Leaf) :
  49     ¬ Round77.HonestCodeWellFormed4 (ghostCode l) := by
  50   intro good
  51   have tree := (good.1.1.1 () x Provenance.empty.history (fun _ => l.label)).2
  52   obtain ⟨b,eventEq,_,valid,_⟩ := tree.2.2 0 l.instanceId .C1 1 0 l.root rfl
  53   cases b with
  54   | node j left right value =>
  55     change j = 0 at eventEq
  56     subst j
  57     obtain ⟨_,_,⟨v,p,c,o,hit,_⟩,_,_⟩ := valid
  58     simp [ghostCode,eval,Round47.replay,ghostRun,SRun.eventAt] at hit
  59 
  60 /-- Nonempty version: a genuine commit and its valid depth-zero completion,
  61 followed by the same invalid, read-free height-one completion. -/
  62 def extraMarkerRun (l : Leaf) : SRun :=
  63   ⟨[],[.commit .C1 l l.label false false (l.label,[]),
  64     .treeBuilt l.instanceId .C1 0 0 l.root,
  65     .treeBuilt l.instanceId .C1 1 0 l.root],none⟩
  66 
  67 /-- The sole read has a complete, valid owning tree in THIS returned run.
  68 The additional marker does not affect that tree or its read. -/
  69 theorem nonempty_owned_read (x : Public) (base : Leaf) (v : State) :
  70     let l := { base with label := v, root := v, position := 0 }
  71     let r := extraMarkerRun l
  72     let call := Round47.replay x Provenance.empty.history r
  73     call.log = [(l.address,v)] ∧
  74     Round49.Saved r .C1 l ∧
  75     (TreeBuild.leaf 0 l).valid x Provenance.empty.history r l.instanceId .C1 v 0 ∧
  76     r.eventAt 1 = some (.treeBuilt l.instanceId .C1 0 0 v) ∧
  77     ¬ WellFormedTree x Provenance.empty.history r := by
  78   intro l r call
  79   refine ⟨?_,?_,?_,rfl,?_⟩
  80   · rfl
  81   · exact ⟨v,false,false,(v,[]),by simp [r,extraMarkerRun,l]⟩
  82   · exact ⟨rfl,rfl,rfl,v,false,false,(v,[]),rfl,rfl⟩
  83   · intro tree
  84     obtain ⟨b,eventEq,_,valid,_⟩ := tree.2.2 2 l.instanceId .C1 1 0 v rfl
  85     cases b with
  86     | node j left right value =>
  87       change j = 0 at eventEq
  88       subst j
  89       obtain ⟨_,_,⟨w,p,c,o,hit,_⟩,_,_⟩ := valid
  90       simp [r,extraMarkerRun,SRun.eventAt] at hit
  91 
  92 /-- Exact erasure, hence exact replay, including cache hits: this change adds
  93 no oracle operation at all. Even replay/log equality cannot detect it. -/
  94 theorem marker_erasure (l : Leaf) :
  95     (extraMarkerRun l).erase = (completedSingle .C1 l).erase := rfl
  96 
  97 /-- The pure every-read schema cannot imply H4, whatever the enumerated kinds
  98 and whatever the per-read ownership/statement relation. -/
  99 theorem classification_alone_insufficient {Kind : Type} (x : Public) (l : Leaf)
 100     (R : Public → History → JointCall SRun → List (Bytes × State) →
 101       Nat → Bytes → State → Kind → Prop) :
 102     ¬ (∀ code : Unit → Public → History → Program Bytes State (JointCall SRun),
 103       EveryReadExactlyOne code R → Round77.HonestCodeWellFormed4 code) := by
 104   intro implies
 105   exact ghost_not_h4 x l (implies (ghostCode l) (ghost_classified l R))
 106 
 107 #print axioms ghost_classified
 108 #print axioms ghost_not_h4
 109 #print axioms nonempty_owned_read
 110 #print axioms marker_erasure
 111 #print axioms classification_alone_insufficient
 112 end AspisRR.Round82
 113 end
```
