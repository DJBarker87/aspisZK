# Round 80 complete source statements

All results are model helpers or local diagnostics; no source refinement or Outside-or-Coll root descent is claimed.

## AspisRR80DescentAudit.lean

```lean
   1 import AspisRR80Outside
   2 import AspisRR51HistoricalPath
   3 import AspisRR77TranscriptChained
   4 
   5 /-! Descent audit. Chronology of first definitions is derivable; their
   6 origin tags are not inherited along tree edges. No extra source premise is
   7 assumed by a security theorem here. -/
   8 set_option autoImplicit false
   9 noncomputable section
  10 namespace AspisRR.Round80
  11 open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
  12 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  13 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  14 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  15 open Round50
  16 attribute [local instance] Classical.propDecidable
  17 
  18 /-- Literal input of a build's owning root read. -/
  19 def buildAddress : {n : Nat} → TreeBuild n → Bytes
  20   | _, .leaf _ l => l.address
  21   | _, .node _ a b _ => Fixed.nodeAddress a.root b.root
  22 
  23 /-- A valid subtree's root answer occurs in the same containing log. -/
  24 theorem build_recorded (H : Bytes → State) (x : Public) (h : History) (r : SRun)
  25     (log : List (Bytes × State))
  26     (consistent : ∀ q ∈ log, q.2 = H q.1)
  27     (included : (Round49.sharedLog x h r).Sublist log)
  28     (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n)
  29     (i : Nat) (valid : b.valid x h r id t root i) :
  30     (buildAddress b,b.root) ∈ log ∧ H (buildAddress b) = b.root := by
  31   have logged : (buildAddress b,b.root) ∈ log := by
  32     cases b with
  33     | leaf j l =>
  34       obtain ⟨_,_,_,v,p,c,o,atEvent,received⟩ := valid
  35       have localRead := commit_logged x h r j t l v p c o atEvent
  36       rw [received] at localRead
  37       exact included.subset localRead
  38     | @node n j a b value =>
  39       obtain ⟨v,p,c,o,atEvent,received⟩ := valid.2.2.1
  40       have localRead := node_logged x h r j id t n i a.event b.event a.root b.root v p c o atEvent
  41       rw [received] at localRead
  42       exact included.subset localRead
  43   exact ⟨logged,(consistent _ logged).symm⟩
  44 
  45 /-- Off the EXISTING Coll, every leaf in a positive-height honest tree was
  46 first read strictly before the root input. This is induction on TreeBuild,
  47 not normalization of a concrete tree. No origin or entropy premise. -/
  48 theorem leaf_before_root {O : Type} (iv : State) (Q : Nat)
  49     (H : Bytes → State) (v : View Bytes State O)
  50     (consistent : ∀ q ∈ v.1, q.2 = H q.1)
  51     (budget : firstReads emptyTable v.1 ≤ Q)
  52     (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
  53     (x : Public) (h : History) (r : SRun)
  54     (included : (Round49.sharedLog x h r).Sublist v.1)
  55     (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
  56     (b : TreeBuild n) (i j : Nat) (l : Leaf)
  57     (valid : b.valid x h r id t root i) (member : (j,l) ∈ b.leaves) :
  58     l.address = buildAddress b ∨ Before v.1 l.address (buildAddress b) := by
  59   induction b generalizing i with
  60   | leaf k q =>
  61     have eq := List.mem_singleton.mp member
  62     have same : l = q := congrArg Prod.snd eq
  63     exact Or.inl (congrArg Leaf.address same)
  64   | @node n k a b value ia ib =>
  65     have childBefore (child : TreeBuild n) (pos : Nat)
  66         (childValid : child.valid x h r id t root pos)
  67         (slot : Fin 2) (same : child.root = (![a.root,b.root] : BinMerkle32Path.Children) slot) :
  68         Before v.1 (buildAddress child) (buildAddress (.node k a b value)) := by
  69       have cr := build_recorded H x h r v.1 consistent included id t root child pos childValid
  70       have nr := build_recorded H x h r v.1 consistent included id t root
  71         (.node k a b value) i valid
  72       have before := BinRawByteCollisionTargets.child_before_node iv H v.1 Q
  73         consistent budget noColl (![a.root,b.root] : BinMerkle32Path.Children) slot
  74         (buildAddress child)
  75         (List.mem_map.mpr ⟨_,cr.1,rfl⟩)
  76         (by
  77           rw [Round51.node_address]
  78           exact List.mem_map.mpr ⟨_,nr.1,rfl⟩)
  79         (cr.2.trans same)
  80       simpa only [Round51.node_address,buildAddress] using before
  81     rcases List.mem_append.mp member with ma | mb
  82     · have edge := childBefore a (2*i) valid.2.2.2.1 0 rfl
  83       rcases ia (2*i) valid.2.2.2.1 ma with eq | before
  84       · exact Or.inr (by rw [eq]; exact edge)
  85       · exact Or.inr (before_trans v.1 before edge)
  86     · have edge := childBefore b (2*i+1) valid.2.2.2.2 1 rfl
  87       rcases ib (2*i+1) valid.2.2.2.2 mb with eq | before
  88       · exact Or.inr (by rw [eq]; exact edge)
  89       · exact Or.inr (before_trans v.1 before edge)
  90 
  91 /-- Exact independence question for finite private tapes. note is the whole
  92 sampler tape projection; prover is the whole prover tape projection. This is
  93 unconditional independence, NOT conditional entropy of salted addresses. -/
  94 def SamplerProverIndependent {Tape Note Prover : Type} [Fintype Tape]
  95     (note : Tape → Note) (prover : Tape → Prover) : Prop :=
  96   ∀ a b, AspisV8R19.OracleResampling.mean (fun t =>
  97     if note t = a ∧ prover t = b then (1 : ℚ) else 0) =
  98     AspisV8R19.OracleResampling.mean (fun t =>
  99       if note t = a then (1 : ℚ) else 0) *
 100     AspisV8R19.OracleResampling.mean (fun t =>
 101       if prover t = b then (1 : ℚ) else 0)
 102 
 103 /-- A sampler coin reveals nothing about a separate coordinate. -/
 104 theorem independence_satisfier :
 105     SamplerProverIndependent (Prod.fst : Bool × Bool → Bool) Prod.snd := by
 106   intro a b
 107   cases a <;> cases b <;>
 108     norm_num [AspisV8R19.OracleResampling.mean,
 109       Fintype.sum_prod_type,
 110       Fintype.sum_bool]
 111 
 112 /-- Merely naming two projections 'note' and 'prover' does not separate them. -/
 113 theorem independence_violator :
 114     ¬ SamplerProverIndependent (id : Bool → Bool) id := by
 115   intro good
 116   have h := good false false
 117   norm_num [AspisV8R19.OracleResampling.mean,
 118     Fintype.sum_bool] at h
 119 
 120 /-- All existing H4 code clauses coexist with the violating coin projection.
 121 This is a premise diagnostic, not a nonempty-root/accepted counterexample. -/
 122 theorem honest_predicate_does_not_supply_independence :
 123     Round77.HonestCodeWellFormed4 Round49.emptyCode ∧
 124       ¬ SamplerProverIndependent (id : Bool → Bool) id := by
 125   refine ⟨⟨Round68.honest_satisfier,?_⟩,independence_violator⟩
 126   intro seed x h H i s value hit
 127   simp [Round49.emptyCode,eval,Round47.replay] at hit
 128 
 129 /-- Independent draws can coincide. Independence cannot turn a probabilistic
 130 salt statement into pointwise freshness or exclude prior honest leaf reads. -/
 131 theorem independent_coins_can_coincide :
 132     AspisV8R19.OracleResampling.mean (fun t : Bool × Bool =>
 133       if t.1 = t.2 then (1 : ℚ) else 0) = 1/2 := by
 134   simp only [AspisV8R19.OracleResampling.mean, Fintype.sum_prod_type,
 135     Fintype.sum_bool]
 136   norm_num
 137 
 138 /-- Actual VisitTrace origin diagnostic: a child is first read by honest code,
 139 then its received hash is used twice in a sampler's node input. No prediction
 140 of that child hash occurs. This is NOT an accepted-context counterexample. -/
 141 theorem origin_does_not_descend (H : Bytes → State) (address : Bytes)
 142     (different : address ≠ Fixed.nodeAddress (H address) (H address)) :
 143     let T : VisitTrace.Trace SRun Unit := .ask .simulator address fun left =>
 144       .ask .sampler (Fixed.nodeAddress left left) fun _ => .done ()
 145     let z := VisitTrace.run H T
 146     z.1[0]? = some (address,H address) ∧
 147     z.1[1]? = some (Fixed.nodeAddress (H address) (H address),
 148       H (Fixed.nodeAddress (H address) (H address))) ∧
 149     z.2.2.1[0]? = some .simulator ∧ z.2.2.1[1]? = some .sampler ∧
 150     (∀ k, k < 1 → ∀ answer, z.1[k]? ≠
 151       some (Fixed.nodeAddress (H address) (H address),answer)) ∧
 152     ¬ NonHonest VisitTrace.Origin.simulator := by
 153   intro T z
 154   refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
 155   · intro k bound answer eq
 156     have zero : k = 0 := by omega
 157     subst k
 158     exact different (congrArg Prod.fst (Option.some.inj eq))
 159   · simp [NonHonest]
 160 
 161 #print axioms independent_coins_can_coincide
 162 #print axioms origin_does_not_descend
 163 #print axioms build_recorded
 164 #print axioms leaf_before_root
 165 #print axioms independence_satisfier
 166 #print axioms independence_violator
 167 #print axioms honest_predicate_does_not_supply_independence
 168 end AspisRR.Round80
 169 end
```

## AspisRR80Outside.lean

```lean
   1 import AspisRR56EventDiagnostics
   2 
   3 /-! Authorized conservative revision. Round56 definitions are preserved.
   4 No mass law or source conformance is asserted. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round80
   8 open FS FS2 AspisV8PairedCommitment AspisR1
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  12 open OraclePortStoredExperimentC4 OraclePortBatchDraft OraclePortCompactDraft
  13 open OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
  14 open AspisRR.VisitTrace Round56
  15 
  16 /-- Sampler work is charged alongside adversary work, per the lead ruling. -/
  17 def NonHonest (origin : VisitTrace.Origin) : Prop :=
  18   origin = .adversary ∨ origin = .sampler
  19 
  20 /-- Same owning salted leaf, strict chronology and first definition as Round56.
  21 ONLY the origin condition is widened. -/
  22 def OutsideAt2 (z : Observation) (v : Invocation SRun) (id : CommitmentId)
  23     (t : Tree) (address : Bytes) : Prop :=
  24   ∃ event l i answer, LeafRead z v event t l ∧ l.instanceId = id ∧
  25     l.address = address ∧ i < readOffset v event ∧
  26     z.1[i]? = some (address,answer) ∧
  27     (z.2.2.1[i]? = some .adversary ∨ z.2.2.1[i]? = some .sampler) ∧
  28     ∀ j, j < i → ∀ av, z.1[j]? = some av → av.1 ≠ address
  29 
  30 /-- The outer candidate and accepted-opening restrictions are UNCHANGED. -/
  31 def Outside2 (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  32   Semantic D z (fun p _ kind v id t =>
  33     ∃ pos, pos < 22 ∧ OutsideAt2 z v id t (leaf p kind pos))
  34 
  35 /-- Read-count parameter only; not an established epsilonOutside formula. -/
  36 def outsideReadCount (Q_H Q_S : Nat) : Nat := Q_H + Q_S
  37 
  38 theorem outsideAt_widen (z : Observation) (v : Invocation SRun)
  39     (id : CommitmentId) (t : Tree) (address : Bytes)
  40     (old : OutsideAt z v id t address) : OutsideAt2 z v id t address := by
  41   obtain ⟨event,l,i,answer,read,instanceEq,addressEq,earlier,atRead,origin,first⟩ := old
  42   exact ⟨event,l,i,answer,read,instanceEq,addressEq,earlier,atRead,Or.inl origin,first⟩
  43 
  44 theorem outside_widen (D : LiteralByteProtocol.Decoder) (z : Observation)
  45     (old : Outside D z) : Outside2 D z := by
  46   obtain ⟨p,q,kind,k,v,id,t,candidate,built,pos,bound,atLeaf⟩ := old
  47   exact ⟨p,q,kind,k,v,id,t,candidate,built,pos,bound,
  48     outsideAt_widen z v id t _ atLeaf⟩
  49 
  50 /-- Strictness guard on the same planted salted-leaf receipt. -/
  51 theorem sampler_strict_widening (o : Outcome) (x : Public) (l : Leaf) :
  52     let z := testObservation o [(l.address,l.label),(l.address,l.label)]
  53       [.sampler,.simulator] [planted x l]
  54     OutsideAt2 z (planted x l) l.instanceId .C1 l.address ∧
  55       ¬ OutsideAt z (planted x l) l.instanceId .C1 l.address := by
  56   intro z
  57   constructor
  58   · refine ⟨0,l,0,l.label,?_,rfl,rfl,?_,rfl,Or.inr rfl,?_⟩
  59     · refine ⟨l.label,false,false,(l.label,[]),rfl,?_,rfl⟩
  60       simp [Round50.receivedAt,planted,Round56.hidden,Round47.replay]
  61     · simp [readOffset,planted]
  62     · intro j lt; omega
  63   · rintro ⟨event,m,i,answer,read,instanceEq,addressEq,earlier,atRead,origin,first⟩
  64     cases i with
  65     | zero => simp [z,testObservation] at origin
  66     | succ i =>
  67       cases i with
  68       | zero => simp [z,testObservation] at origin
  69       | succ i => simp [z,testObservation] at origin
  70 
  71 theorem outsideAt2_violator (o : Outcome) (x : Public) (l : Leaf) :
  72     ¬ OutsideAt2 (testObservation o [(l.address,l.label)] [.simulator] [hidden x l])
  73       (hidden x l) l.instanceId .C1 l.address := by
  74   rintro ⟨event,m,i,answer,read,instanceEq,addressEq,earlier,atRead,origin,first⟩
  75   cases i with
  76   | zero => simp [testObservation] at origin
  77   | succ i => simp [testObservation] at origin
  78 
  79 #print axioms outsideAt_widen
  80 #print axioms outside_widen
  81 #print axioms sampler_strict_widening
  82 #print axioms outsideAt2_violator
  83 end AspisRR.Round80
  84 end
```
