# Round 60 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR60IndexedLocation.lean (complete source with line numbers)

```lean
   1 import AspisRR59MissingInterpretation
   2
   3 /-! Indexed inverse location. Indices count reads, not structured events. -/
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Round60
   7 open FS AspisV8PairedCommitment
   8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10 open AspisRR.Repaired AspisRR.Operational
  11 open PVSim.Round23 PVSim.Round23.Provenance
  12 open AspisRR.VisitTrace Round57 Round58 Round59
  13 attribute [local instance] Classical.propDecidable
  14
  15 theorem call_index_location (x : Public) (k j : Nat) (es : List SEvent)
  16     (i : Nat) (r : Read) (hit : (callLedger x k j es)[i]? = some r) :
  17     ∃ pre e post offset, es = pre ++ e :: post ∧
  18       i = (callLedger x k j pre).length + offset ∧
  19       (eventLedger x k (j + pre.length) e)[offset]? = some r := by
  20   induction es generalizing j i with
  21   | nil => simp [callLedger] at hit
  22   | cons e es ih =>
  23     by_cases lt : i < (eventLedger x k j e).length
  24     · refine ⟨[],e,es,i,rfl,?_,?_⟩
  25       · simp [callLedger]
  26       · simpa [callLedger,List.getElem?_append,lt] using hit
  27     · have tail : (callLedger x k (j+1) es)[i - (eventLedger x k j e).length]? = some r := by
  28         simpa [callLedger,List.getElem?_append,lt] using hit
  29       obtain ⟨pre,e',post,offset,eq,idx,atEvent⟩ := ih (j+1) _ tail
  30       refine ⟨e::pre,e',post,offset,by simp [eq],?_,?_⟩
  31       · simp only [callLedger,List.length_append]
  32         omega
  33       · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using atEvent
  34
  35 theorem drive_index_location (x0 : Public) (k : Nat) (s : PrefixState)
  36     (es : List Cell) (i : Nat) (r : Read)
  37     (hit : (drive x0 k s es).ledger[i]? = some r) :
  38     s.ledger[i]? = some r ∨
  39       ∃ pre e post offset, es = pre ++ e :: post ∧
  40         i = (drive x0 k s pre).ledger.length + offset ∧
  41         (occurrenceLedger (e.publicInput x0) (k + pre.length) e.occurrence)[offset]? = some r := by
  42   induction es generalizing k s with
  43   | nil => exact Or.inl hit
  44   | cons e es ih =>
  45     rcases ih (k+1) (Provenance.advance (e.publicInput x0) k s e.occurrence) hit with head | tail
  46     · by_cases lt : i < s.ledger.length
  47       · exact Or.inl (by simpa [Provenance.advance,List.getElem?_append,lt] using head)
  48       · right
  49         refine ⟨[],e,es,i-s.ledger.length,rfl,?_,?_⟩
  50         · simp only [drive]; omega
  51         · simpa [Provenance.advance,List.getElem?_append,lt] using head
  52     · obtain ⟨pre,e',post,offset,eq,idx,atEvent⟩ := tail
  53       right
  54       refine ⟨e::pre,e',post,offset,by simp [eq],idx,?_⟩
  55       simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using atEvent
  56
  57 /-- A first definer is at an exact read index. The conclusion retains the
  58 strict prior-address exclusion needed by the original semantic events. -/
  59 theorem first_index (rs : List Read) (a : Bytes) (r : Read)
  60     (first : FirstAt rs a r) :
  61     ∃ (i : Nat), rs[i]? = some r ∧ r.address = a ∧
  62       (∀ (j : Nat), j < i → ∀ (q : Read), rs[j]? = some q → q.address ≠ a) ∧
  63       ∀ (j : Nat) (q : Read), rs[j]? = some q → q.address = a → i ≤ j := by
  64   obtain ⟨pre,post,eq,addr,fresh⟩ := first
  65   refine ⟨pre.length,?_,addr,?_,?_⟩
  66   · simp [eq]
  67   · intro j lt q hit
  68     have inside : pre[j]? = some q := by
  69       simpa [eq,List.getElem?_append,lt] using hit
  70     exact fresh q (List.mem_of_getElem? inside)
  71   · intro j q hit qa
  72     by_contra le
  73     have lt : j < pre.length := by omega
  74     have inside : pre[j]? = some q := by
  75       simpa [eq,List.getElem?_append,lt] using hit
  76     exact fresh q (List.mem_of_getElem? inside) qa
  77
  78 /-- Transport freshness to RECEIVED answers; raw fallbacks are never used as
  79 answers of cache hits. This is a local log-transport lemma. -/
  80 theorem first_received (H : Bytes → State) (rs : List Read) (log : List (Bytes × State))
  81     (mapped : rs.map (received H) = log) (a : Bytes) (r : Read)
  82     (first : FirstAt rs a r) :
  83     ∃ (i : Nat), rs[i]? = some r ∧ log[i]? = some (a,H a) ∧
  84       (∀ (j : Nat), j < i → ∀ (av : Bytes × State), log[j]? = some av → av.1 ≠ a) ∧
  85       ∀ (j : Nat) (av : Bytes × State), log[j]? = some av → av.1 = a → i ≤ j := by
  86   obtain ⟨i,hit,addr,fresh,minimal⟩ := first_index rs a r first
  87   refine ⟨i,hit,?_,?_,?_⟩
  88   · rw [← mapped,List.getElem?_map,hit]
  89     simp [received,addr]
  90   · intro j lt av hj
  91     rw [← mapped,List.getElem?_map] at hj
  92     obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp hj
  93     exact fun same => fresh j lt q hq (by simpa [received,← eq] using same)
  94   · intro j av hj same
  95     rw [← mapped,List.getElem?_map] at hj
  96     obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp hj
  97     exact minimal j q hq (by simpa [received,← eq] using same)
  98
  99 #print axioms call_index_location
 100 #print axioms drive_index_location
 101 #print axioms first_index
 102 #print axioms first_received
 103 end AspisRR.Round60
 104 end
```

## AspisRR60RecoveryBoundary.lean (complete source with line numbers)

```lean
   1 import AspisRR60SemanticTransport
   2
   3 /-! Counterexamples to inferring public information or literal stored-label
   4 recovery from a first-definer case alone. These are not accepted forgeries. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round60
   8 open FS AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace Round57 Round58 Round59
  14 attribute [local instance] Classical.propDecidable
  15
  16 /-- A complete private one-leaf tree, with the original replay and observer. -/
  17 def privateSingle (x : Public) (l : Leaf) : Invocation SRun :=
  18   ⟨x,Provenance.empty.history,
  19     Round47.replay x Provenance.empty.history (Round50.completedSingle .C1 l),[]⟩
  20
  21 def singleObservation (o : Outcome) (x : Public) (l : Leaf) : Round56.Observation :=
  22   Round56.testObservation { o with forgery := { o.forgery with stored := [] } }
  23     [(l.address,l.label)] [.simulator] [privateSingle x l]
  24
  25 /-- Root/position are normalized as DATA. A completed valid private build,
  26 actual owning read and same-instance first definition still do not imply
  27 visibility or a literal label window in arbitrary final stored bytes. -/
  28 theorem same_instance_boundary (o : Outcome) (x : Public) (input : Leaf) :
  29     let l : Leaf := { input with root := input.label, position := 0 }
  30     let z := singleObservation o x l
  31     let es := [Cell.call x Provenance.empty.history (privateSingle x l).call]
  32     Round50.WellFormedTree x Provenance.empty.history (privateSingle x l).call.privateRun ∧
  33     (Round50.TreeBuild.leaf 0 l).valid x Provenance.empty.history
  34       (privateSingle x l).call.privateRun l.instanceId .C1 l.root 0 ∧
  35     Round56.LeafRead z (privateSingle x l) 0 .C1 l ∧
  36     FirstAt (drive x 0 Provenance.empty es).ledger l.address
  37       ⟨l.address,l.label,.owned 0 0 ⟨l.instanceId,.C1,l.position⟩⟩ ∧
  38     LeafDefinition es ⟨l.address,l.label,.owned 0 0 ⟨l.instanceId,.C1,l.position⟩⟩ l.instanceId ∧
  39     ¬ KnownLabel z.2.2.2 l.instanceId l.label ∧
  40     ¬ Round56.SuppliedLabel z.2.1.1.forgery.stored l.label := by
  41   intro l z es
  42   refine ⟨Round50.completed_single_wellformed x .C1 l rfl rfl,
  43     Round50.completed_single_valid x .C1 l rfl rfl,?_,?_,?_,?_,no_empty_recovery l.label⟩
  44   · refine ⟨l.label,false,false,(l.label,[]),rfl,rfl,?_⟩
  45     rfl
  46   · exact ⟨[],[],rfl,rfl,by simp⟩
  47   · refine ⟨[],[],x,Provenance.empty.history,(privateSingle x l).call,[],
  48       [.treeBuilt l.instanceId .C1 0 0 l.root],.C1,l,l.label,false,false,(l.label,[]),
  49       rfl,rfl,rfl,rfl,rfl,rfl⟩
  50   · rintro ⟨k,v,m,_,hit,visible,_,_⟩
  51     have sameInvocation : v = privateSingle x l := by
  52       cases k with
  53       | zero => simpa only [z,singleObservation,Round56.testObservation,List.getElem?_cons_zero,Option.some.injEq] using hit.symm
  54       | succ k => simp [z,singleObservation,Round56.testObservation] at hit
  55     subst v
  56     have opening := visible.1
  57     simp [privateSingle,Round47.replay,Round50.completedSingle,SRun.erase,SEvent.erase] at opening
  58
  59 /-- The ordinary leaf-query arm also retains a private owning read. The first
  60 query's classification does not entail either public information or recovery.
  61 No tree-completion or accepted-execution claim is made for this diagnostic. -/
  62 def ordinaryLeaf (x : Public) (l : Leaf) : Invocation SRun :=
  63   let r : SRun := ⟨[],[
  64     .ordinary (.query (.leaf l.tag l.payload l.salt) l.label false false (l.label,[])),
  65     .commit .C1 l l.label false false (l.label,[])],none⟩
  66   ⟨x,Provenance.empty.history,Round47.replay x Provenance.empty.history r,[]⟩
  67
  68 theorem ordinary_boundary (o : Outcome) (x : Public) (l : Leaf) :
  69     let v := ordinaryLeaf x l
  70     let z := Round56.testObservation { o with forgery := { o.forgery with stored := [] } }
  71       [(l.address,l.label),(l.address,l.label)] [.simulator,.simulator] [v]
  72     let es := [Cell.call x Provenance.empty.history v.call]
  73     Round56.LeafRead z v 1 .C1 l ∧
  74     FirstAt (drive x 0 Provenance.empty es).ledger l.address
  75       ⟨l.address,l.label,.ordinary 0 0⟩ ∧
  76     OrdinaryDefinition es ⟨l.address,l.label,.ordinary 0 0⟩ ∧
  77     ¬ KnownLabel z.2.2.2 l.instanceId l.label ∧
  78     ¬ Round56.SuppliedLabel z.2.1.1.forgery.stored l.label := by
  79   intro v z es
  80   refine ⟨?_,?_,?_,?_,no_empty_recovery l.label⟩
  81   · refine ⟨l.label,false,false,(l.label,[]),rfl,?_,?_⟩
  82     · simp [Round50.receivedAt,v,ordinaryLeaf,Round47.replay,SEvent.erase,
  83         PVSim.Round23.step,eventReads,readOne,Provenance.empty,frameAddress,Leaf.address,AspisRR.Repaired.completeEntry]
  84     · rfl
  85   · exact ⟨[],[⟨l.address,l.label,.owned 0 1 ⟨l.instanceId,.C1,l.position⟩⟩],rfl,rfl,by simp⟩
  86   · refine ⟨[],[],x,Provenance.empty.history,v.call,[],
  87       .query (.leaf l.tag l.payload l.salt) l.label false false (l.label,[]),
  88       [.commit .C1 l l.label false false (l.label,[])],rfl,rfl,?_,rfl⟩
  89     simp [eventOrigin,eventLedger,SEvent.erase,eventReads,frameAddress,Leaf.address]
  90   · rintro ⟨k,w,m,_,hit,visible,_,_⟩
  91     have sameInvocation : w = v := by
  92       cases k with
  93       | zero => simpa only [z,Round56.testObservation,List.getElem?_cons_zero,Option.some.injEq] using hit.symm
  94       | succ k => simp [z,Round56.testObservation] at hit
  95     subst w
  96     have opening := visible.1
  97     simp [v,ordinaryLeaf,Round47.replay,SRun.erase,SEvent.erase] at opening
  98
  99 #print axioms same_instance_boundary
 100 #print axioms ordinary_boundary
 101 end AspisRR.Round60
 102 end
```

## AspisRR60SemanticTransport.lean (complete source with line numbers)

```lean
   1 import AspisRR60IndexedLocation
   2
   3 /-! Local indexed transport into the unchanged Round56 events. These lemmas
   4 consume execution coordinates, not a new simulator contract. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round60
   8 open FS AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace Round57 Round58 Round59
  14 attribute [local instance] Classical.propDecidable
  15
  16 /-- The actual first index supplies the alias event when the classified
  17 owning leaf is at that index and has a different instance. Cached answers
  18 are taken from LeafRead, never from the raw fallback. -/
  19 theorem reuse_transport (H : Bytes → State) (z : Round56.Observation)
  20     (rs : List Read) (mapped : rs.map (received H) = z.1)
  21     (a : Bytes) (r : Read) (first : FirstAt rs a r) :
  22     ∃ (i : Nat), rs[i]? = some r ∧ z.1[i]? = some (a,H a) ∧
  23       ∀ (id : CommitmentId) (k : Nat) (v : Invocation SRun) (event : Nat)
  24         (t : Tree) (l : Leaf),
  25         z.2.2.2[k]? = some v → Round56.LeafRead z v event t l →
  26         Round56.readOffset v event = i → l.instanceId ≠ id → l.address = a →
  27         Round56.ReuseAt z id a := by
  28   obtain ⟨i,hit,logged,fresh,_⟩ := first_received H rs z.1 mapped a r first
  29   refine ⟨i,hit,logged,?_⟩
  30   intro id k v event t l atCall read offset different address
  31   refine ⟨k,v,event,t,l,atCall,read,different,address,?_⟩
  32   simpa only [offset] using fresh
  33
  34 /-- Distinct raw origins force strict precedence of the first address read
  35 before a later owning read. Adversarial provenance is retained as the exact
  36 original observation lookup; sampler/verifier origins cannot satisfy it. -/
  37 theorem outside_transport (H : Bytes → State) (z : Round56.Observation)
  38     (rs : List Read) (mapped : rs.map (received H) = z.1)
  39     (a : Bytes) (r : Read) (first : FirstAt rs a r) :
  40     ∃ (i : Nat), rs[i]? = some r ∧ z.1[i]? = some (a,H a) ∧
  41       ∀ (v : Invocation SRun) (event : Nat) (id : CommitmentId) (t : Tree)
  42         (l : Leaf) (owner : Read),
  43         Round56.LeafRead z v event t l → l.instanceId = id → l.address = a →
  44         rs[Round56.readOffset v event]? = some owner → owner.address = a →
  45         owner.origin ≠ r.origin → z.2.2.1[i]? = some .adversary →
  46         Round56.OutsideAt z v id t a := by
  47   obtain ⟨i,hit,logged,fresh,minimal⟩ := first_received H rs z.1 mapped a r first
  48   refine ⟨i,hit,logged,?_⟩
  49   intro v event id t l owner read same address ownerAt ownerAddr different source
  50   have ownerLog : z.1[Round56.readOffset v event]? = some (a,H a) := by
  51     rw [← mapped,List.getElem?_map,ownerAt]
  52     simp [received,ownerAddr]
  53   have le := minimal (Round56.readOffset v event) (a,H a) ownerLog rfl
  54   have ne : i ≠ Round56.readOffset v event := by
  55     intro eq
  56     have atSame : rs[Round56.readOffset v event]? = some r := by simpa only [eq] using hit
  57     have sameRead : owner = r := Option.some.inj (ownerAt.symm.trans atSame)
  58     exact different (congrArg Read.origin sameRead)
  59   exact ⟨event,l,i,H a,read,same,address,by omega,logged,source,fresh⟩
  60
  61 #print axioms reuse_transport
  62 #print axioms outside_transport
  63 end AspisRR.Round60
  64 end
```
