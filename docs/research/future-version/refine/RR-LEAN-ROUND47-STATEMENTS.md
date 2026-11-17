# Round 47 statements and definitions
These are model statements, not source refinement or the requested security partition.

## AspisRR47StructuredReuse.lean
SHA256: 23f639ab2aceb3c5227ee895cb66b04c2a37a24e4c9bb25efec0b9b472a951aa
```lean
   1 import Provenance
   2 import AspisRR45ReceiptProvenance
   3 
   4 /-! Structured calls with the fixed observers applied to erasure.
   5 This does not assert Rust attachment or an accepted-reuse probability bound. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round47
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw
  11 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  12 
  13 /-- Only the private run carrier changes; every public call field is retained. -/
  14 def eraseCall (r : JointCall SRun) : JointCall PVSim.Round23.Run :=
  15   { r.toCallRecord with privateRun := r.privateRun.erase }
  16 
  17 def replay (x : Public) (h : History) (r : SRun) : JointCall SRun :=
  18   let c := PVSim.Round23.replay x h r.erase
  19   { c.toCallRecord with privateRun := r }
  20 
  21 theorem replay_erasure (x : Public) (h : History) (r : SRun) :
  22     eraseCall (replay x h r) = PVSim.Round23.replay x h r.erase := rfl
  23 
  24 def simulator (runs : Public → History → Law SRun) : Repaired.Simulator SRun :=
  25   fun x h => (runs x h).map (fun rw => (replay x h rw.1,rw.2))
  26 
  27 def drawn : DrawsObserver SRun := fun x h r => PVSim.Round23.drawn x h (eraseCall r)
  28 def source : SourceObserver SRun := fun x h r => PVSim.Round23.source x h (eraseCall r)
  29 def trace : Repaired.CompletionObserver SRun := fun x h r => PVSim.Round23.trace x h (eraseCall r)
  30 def opened : Repaired.OpenedObserver SRun := fun x h r => PVSim.Round23.openedObserver x h (eraseCall r)
  31 
  32 def scope : ScopeObserver SRun := fun x h r => PVSim.Round23.scope x h (eraseCall r)
  33 def pole : ChronologyObserver SRun := fun x h r => PVSim.Round23.pole x h (eraseCall r)
  34 def commit : ChronologyObserver SRun := fun x h r => PVSim.Round23.commit x h (eraseCall r)
  35 def publication : PublicationObserver SRun := fun x h r => PVSim.Round23.publication x h (eraseCall r)
  36 def path : PathsObserver SRun := fun x h r => PVSim.Round23.path x h (eraseCall r)
  37 
  38 def own (T : VisitTrace.Trace SRun (Outcome × Bool)) : AspisRR.Run → List State :=
  39   Round37.produced T drawn
  40 
  41 /-- The existing operational game, specialized to structured private calls. -/
  42 def game {Seed : Type}
  43     (sample : Nat → Seed → Program Bytes State Public)
  44     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
  45     (nc pc : Nat → Seed) (adv : Adversary) : VisitTrace.Trace SRun Outcome :=
  46   VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨fun _ => none,[],[]⟩
  47 
  48 /-- Full observer equality, including all SourceCall fields, on replay. -/
  49 theorem observers_at (x : Public) (h : History) (r : SRun) :
  50     source x h (replay x h r) = PVSim.Round23.source x h (PVSim.Round23.replay x h r.erase) ∧
  51     drawn x h (replay x h r) = PVSim.Round23.drawn x h (PVSim.Round23.replay x h r.erase) ∧
  52     trace x h (replay x h r) = PVSim.Round23.trace x h (PVSim.Round23.replay x h r.erase) ∧
  53     opened x h (replay x h r) = PVSim.Round23.openedObserver x h (PVSim.Round23.replay x h r.erase) :=
  54   ⟨rfl,rfl,rfl,rfl⟩
  55 
  56 /-- The accepted root still attaches to an actual query in the erased run.
  57 It does not yet attach to a leaf receipt: internal-node queries are ordinary. -/
  58 theorem accepted_reuse_query
  59     (T : VisitTrace.Trace SRun (Outcome × Bool)) (H : Bytes → State)
  60     (coins : HonestIdeal.Coins)
  61     (accepted : RootSplit.ReusedAccept (own T) (eval H (VisitTrace.erase T)) coins) :
  62     ∃ p, AspisOneTx.parseSummed (eval H (VisitTrace.erase T)).2.1.forgery.stored = some p ∧
  63       ∃ tree < 3, ∃ v ∈ (VisitTrace.run H T).2.2.2,
  64         ∃ pre frame answer pole commit origin post,
  65           v.call.privateRun.erase.events = pre ++ .query frame answer pole commit origin :: post ∧
  66           AspisR1.OraclePortBatchDraft.committedRoot p tree =
  67             ((pre.foldl (PVSim.Round23.step v.publicInput) ⟨v.history.table,[],[],[],false⟩).table
  68               (frameAddress v.publicInput frame)).getD answer := by
  69   obtain ⟨p,parsed,tree,bound,member⟩ := accepted.2.2
  70   change AspisR1.OraclePortBatchDraft.committedRoot p tree ∈
  71     Round37.produced T drawn (eval H (VisitTrace.erase T)) at member
  72   rw [Round37.produced_at] at member
  73   obtain ⟨v,invoked,receipt⟩ := List.mem_flatMap.mp member
  74   change AspisR1.OraclePortBatchDraft.committedRoot p tree ∈
  75     receivedRoots v.publicInput ⟨v.history.table,[],[],[],false⟩
  76       v.call.privateRun.erase.events at receipt
  77   exact ⟨p,parsed,tree,bound,v,invoked,Round45.received_query _ _ _ _ receipt⟩
  78 
  79 /-- A genuine leaf receipt can reuse a prior save of the SAME instance,
  80 even within one call. Receipt-level Reuse is not cross-instance alias. -/
  81 def twice (t : Tree) (l : Leaf) (v : State) : SRun :=
  82   ⟨[],[.commit t l v false false (v,[]),.commit t l v false false (v,[])],none⟩
  83 
  84 theorem same_instance_reuse (x : Public) (t : Tree) (l : Leaf) (v : State) :
  85     let r : Receipt := ⟨0,1,t,l⟩
  86     r.at [.call (twice t l v)] ∧
  87     report (runPrefix x [.call (twice t l v)]) l.address =
  88       some (.owned 0 0 ⟨l.instanceId,t,l.position⟩) ∧
  89     Reuse r.owner (.owned 0 0 ⟨l.instanceId,t,l.position⟩) := by
  90   dsimp only
  91   refine ⟨?_,?_,?_⟩
  92   · exact ⟨[],[],twice t l v,[.commit t l v false false (v,[])],[],v,false,false,(v,[]),
  93       rfl,rfl,rfl,rfl⟩
  94   · simp [report,origins,runPrefix,replayFrom,Provenance.advance,empty,occurrenceLedger,
  95       twice,callLedger,eventLedger,SEvent.erase,eventReads,eventOrigin,SEvent.tag,
  96       first,frameAddress,Leaf.address]
  97   · right
  98     refine ⟨0,0,⟨l.instanceId,t,l.position⟩,rfl,?_⟩
  99     simp [Receipt.owner]
 100 
 101 /-- W-INSTANCE-OWNERSHIP must count distinct saving CALL occurrences for
 102 an instance, including refused attempts. retry_distinct does not bound that
 103 count and does not imply distinct instanceIds or fresh addresses. -/
 104 theorem retry_same_instance (k n j e : Nat) (t : Tag) (different : k ≠ n) :
 105     Origin.owned k j t ≠ Origin.owned n e t :=
 106   retry_distinct k n j e t t different
 107 
 108 /-- Every old run still has a structured representation using ordinary events.
 109 Thus changing the carrier alone supplies no new source invariant. -/
 110 def ordinaryRun (r : PVSim.Round23.Run) : SRun :=
 111   ⟨r.coins,r.events.map SEvent.ordinary,r.result⟩
 112 
 113 theorem ordinaryRun_erasure (r : PVSim.Round23.Run) :
 114     (ordinaryRun r).erase = r := by
 115   cases r with
 116   | mk coins events result =>
 117     simp [ordinaryRun,SRun.erase,List.flatMap_map,SEvent.erase]
 118 
 119 /-- Structured syntax does not associate a received word with Leaf.root.
 120 This diagnostic is not an accepted-forgery counterexample. -/
 121 theorem single_commit_boundary (x : Public) (t : Tree) (l : Leaf) (v : State) :
 122     let r : SRun := ⟨[],[.commit t l v false false (v,[])],none⟩
 123     (drawn x Provenance.empty.history (replay x Provenance.empty.history r)).roots = [v] ∧
 124     trace x Provenance.empty.history (replay x Provenance.empty.history r) =
 125       [.read l.address v,l.saved] := by
 126   simp [drawn,trace,eraseCall,replay,PVSim.Round23.replay,PVSim.Round23.drawn,
 127     PVSim.Round23.trace,drawData,receivedRoots,execute,SRun.erase,SEvent.erase,
 128     PVSim.Round23.step,eventReads,readOne,Provenance.empty,frameAddress,Leaf.address]
 129 
 130 #print axioms ordinaryRun_erasure
 131 #print axioms replay_erasure
 132 #print axioms observers_at
 133 #print axioms accepted_reuse_query
 134 #print axioms same_instance_reuse
 135 #print axioms retry_same_instance
 136 #print axioms single_commit_boundary
 137 end AspisRR.Round47
 138 end
```

## Provenance.lean
SHA256: a0492d69c6763ec11349e6f7e530900d32cd6122299539fce52b512ed7e15191
```lean
   1 import Instrumented
   2 
   3 /- Authored structured-run MODEL. No Rust attachment is asserted here.
   4    Internal-node queries remain ordinary events. No prior-history parameter. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace PVSim.Round23.Provenance
   8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9 open AspisV8R19.MemoizedProgramLaw
  10 open AspisRR (Public Reply History)
  11 open AspisRR.Repaired
  12 attribute [local instance] Classical.propDecidable
  13 
  14 inductive Tree where
  15   | C1 | C2 | folded
  16   deriving DecidableEq
  17 
  18 structure Tag where
  19   instanceId : CommitmentId
  20   tree : Tree
  21   position : Nat
  22   deriving DecidableEq
  23 
  24 /-- Full query payload, with precisely the operands of Event.query. -/
  25 structure Query where
  26   frame : OwnFrame
  27   answer : State
  28   pole : Bool
  29   commit : Bool
  30   origin : State × List Bytes
  31 
  32 def Query.event (q : Query) : Event :=
  33   .query q.frame q.answer q.pole q.commit q.origin
  34 
  35 /-- The leaf frame is forced by the leaf DATA. Other query operands are retained.
  36     Instance and position are read from the saved leaf, never guessed by address. -/
  37 inductive SEvent where
  38   | ordinary (event : Event)
  39   | commit (tree : Tree) (leaf : Leaf) (answer : State)
  40       (pole commit : Bool) (origin : State × List Bytes)
  41 
  42 def SEvent.tag : SEvent → Option Tag
  43   | .ordinary _ => none
  44   | .commit t l _ _ _ _ => some ⟨l.instanceId,t,l.position⟩
  45 
  46 def SEvent.erase : SEvent → List Event
  47   | .ordinary e => [e]
  48   | .commit _ l v p c o => [.query (.leaf l.tag l.payload l.salt) v p c o, .save l]
  49 
  50 structure SRun where
  51   coins : Bytes
  52   events : List SEvent
  53   result : Reply
  54 
  55 def SRun.erase (r : SRun) : Run := ⟨r.coins, r.events.flatMap SEvent.erase, r.result⟩
  56 
  57 def sstep (x : Public) (s : Acc) (e : SEvent) : Acc :=
  58   e.erase.foldl (step x) s
  59 
  60 def sexecute (x : Public) (h : History) (r : SRun) : Acc :=
  61   r.events.foldl (sstep x) ⟨h.table,[],[],[],false⟩
  62 
  63 theorem erasure_execute (x : Public) (h : History) (r : SRun) :
  64     execute x h r.erase = sexecute x h r := by
  65   simp only [execute, SRun.erase, sexecute, List.foldl_flatMap]
  66   rfl
  67 
  68 /-- Query first: save appends a completion receipt without changing the table. -/
  69 theorem commit_order (x : Public) (s : Acc) (t : Tree) (l : Leaf)
  70     (v : State) (p c : Bool) (o : State × List Bytes) :
  71     sstep x s (.commit t l v p c o) =
  72       { step x s (.query (.leaf l.tag l.payload l.salt) v p c o) with
  73         tr := (step x s (.query (.leaf l.tag l.payload l.salt) v p c o)).tr ++ [l.saved] } := rfl
  74 
  75 /-- All existing observers (including every SourceCall field) factor through
  76     erasure, even if two structured runs carry different ownership syntax. -/
  77 theorem observers_erasure (x : Public) (h : History) (r s : SRun)
  78     (same : r.erase = s.erase) :
  79     source x h (replay x h r.erase) = source x h (replay x h s.erase) ∧
  80     drawn x h (replay x h r.erase) = drawn x h (replay x h s.erase) ∧
  81     scope x h (replay x h r.erase) = scope x h (replay x h s.erase) ∧
  82     trace x h (replay x h r.erase) = trace x h (replay x h s.erase) ∧
  83     openedObserver x h (replay x h r.erase) = openedObserver x h (replay x h s.erase) ∧
  84     pole x h (replay x h r.erase) = pole x h (replay x h s.erase) := by
  85   rw [same]
  86   exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  87 
  88 inductive Origin where
  89   | outside (occurrence : Nat)
  90   | ordinary (call event : Nat)
  91   | owned (call event : Nat) (tag : Tag)
  92   deriving DecidableEq
  93 
  94 structure Read where
  95   address : Bytes
  96   answer : State
  97   origin : Origin
  98 
  99 def eventOrigin (k j : Nat) (e : SEvent) : Origin :=
 100   match e.tag with
 101   | none => .ordinary k j
 102   | some t => .owned k j t
 103 
 104 def eventLedger (x : Public) (k j : Nat) (e : SEvent) : List Read :=
 105   (e.erase.flatMap (eventReads x)).map fun av => ⟨av.1,av.2,eventOrigin k j e⟩
 106 
 107 def callLedger (x : Public) (k : Nat) : Nat → List SEvent → List Read
 108   | _, [] => []
 109   | j, e :: es => eventLedger x k j e ++ callLedger x k (j+1) es
 110 
 111 /-- Indices are positions in the ordered occurrence list, including outside reads.
 112     They cannot be reused by supplying a caller-chosen index. -/
 113 inductive Occurrence where
 114   | call (run : SRun)
 115   | outside (address : Bytes) (answer : State)
 116 
 117 def occurrenceLedger (x : Public) (k : Nat) : Occurrence → List Read
 118   | .call r => callLedger x k 0 r.events
 119   | .outside a v => [⟨a,v,.outside k⟩]
 120 
 121 structure PrefixState where
 122   history : History
 123   ledger : List Read
 124 
 125 def empty : PrefixState := ⟨⟨fun _ => none,[],[]⟩,[]⟩
 126 
 127 /-- The original execute and History update, not a replacement interpreter.
 128     An outside query uses the original readOne; answers are memoized there. -/
 129 def advance (x : Public) (k : Nat) (s : PrefixState) (o : Occurrence) : PrefixState :=
 130   let h := match o with
 131     | .call r =>
 132         let a := execute x s.history r.erase
 133         { table := a.table, log := s.history.log ++ a.log,
 134           replies := s.history.replies ++ [r.result] : History }
 135     | .outside a v =>
 136         let z := readOne ⟨s.history.table,[],[],[],false⟩ (a,v)
 137         { s.history with table := z.table, log := s.history.log ++ z.log }
 138   ⟨h, s.ledger ++ occurrenceLedger x k o⟩
 139 
 140 def replayFrom (x : Public) : Nat → PrefixState → List Occurrence → PrefixState
 141   | _, s, [] => s
 142   | k, s, o :: os => replayFrom x (k+1) (advance x k s o) os
 143 
 144 def runPrefix (x : Public) (os : List Occurrence) : PrefixState := replayFrom x 0 empty os
 145 
 146 /-- First chronological read. Later cache hits never overwrite its origin. -/
 147 def first : List Read → Bytes → Option Read
 148   | [], _ => none
 149   | r :: rs, a => if r.address = a then some r else first rs a
 150 
 151 def origins (s : PrefixState) (a : Bytes) : Option Origin := (first s.ledger a).map Read.origin
 152 
 153 /-- Exact first-definer specification, with no earlier read of this address. -/
 154 def FirstAt (rs : List Read) (a : Bytes) (r : Read) : Prop :=
 155   ∃ before after, rs = before ++ r :: after ∧ r.address = a ∧
 156     ∀ q ∈ before, q.address ≠ a
 157 
 158 theorem first_spec (rs : List Read) (a : Bytes) (r : Read) :
 159     first rs a = some r ↔ FirstAt rs a r := by
 160   induction rs with
 161   | nil => simp [first, FirstAt]
 162   | cons q qs ih =>
 163     by_cases hit : q.address = a
 164     · simp only [first, if_pos hit, Option.some.injEq]
 165       constructor
 166       · intro eq; subst r; exact ⟨[],qs,rfl,hit,by simp⟩
 167       · rintro ⟨before,after,eq,ra,prior⟩
 168         cases before with
 169         | nil => simpa using (List.cons.inj eq).1
 170         | cons b bs =>
 171           have qb : q = b := (List.cons.inj eq).1
 172           exact False.elim ((prior q (by simp [← qb])) hit)
 173     · simp only [first, if_neg hit, ih]
 174       constructor
 175       · rintro ⟨before,after,eq,ra,prior⟩
 176         refine ⟨q :: before,after,by simp [eq],ra,?_⟩
 177         intro b mem
 178         rcases List.mem_cons.mp mem with h | h
 179         · subst b; exact hit
 180         · exact prior b h
 181       · rintro ⟨before,after,eq,ra,prior⟩
 182         cases before with
 183         | nil =>
 184           have qr : q = r := (List.cons.inj eq).1
 185           exact False.elim (hit (qr ▸ ra))
 186         | cons b bs =>
 187           refine ⟨bs,after,(List.cons.inj eq).2,ra,?_⟩
 188           intro z mem; exact prior z (by simp [mem])
 189 
 190 theorem first_append (rs more : List Read) (a : Bytes) :
 191     first (rs ++ more) a = (first rs a).or (first more a) := by
 192   induction rs with
 193   | nil => rfl
 194   | cons r rs ih =>
 195     simp only [List.cons_append, first]
 196     split <;> simp_all
 197 
 198 /-- Reports a cached definer rather than the current event's ownership tag. -/
 199 def report (s : PrefixState) (a : Bytes) : Option Origin := origins s a
 200 
 201 theorem cache_hit (rs more : List Read) (a : Bytes) (r : Read)
 202     (hit : first rs a = some r) : first (rs ++ more) a = some r := by
 203   rw [first_append, hit]; rfl
 204 
 205 /-- Domain lemma for the existing memoized read, including cache hits. -/
 206 theorem readOne_none (s : Acc) (av : Bytes × State) (a : Bytes) :
 207     (readOne s av).table a = none ↔ s.table a = none ∧ av.1 ≠ a := by
 208   by_cases eq : a = av.1
 209   · subst a
 210     cases h : s.table av.1 <;> simp [readOne, completeEntry, h]
 211   · simp [readOne, completeEntry, eq, Ne.symm eq]
 212 
 213 theorem readFold_none (rs : List (Bytes × State)) (s : Acc) (a : Bytes) :
 214     (rs.foldl readOne s).table a = none ↔
 215       s.table a = none ∧ ∀ av ∈ rs, av.1 ≠ a := by
 216   induction rs generalizing s with
 217   | nil => simp
 218   | cons r rs ih => simp [List.foldl_cons, ih, readOne_none, and_assoc]
 219 
 220 theorem step_none (x : Public) (s : Acc) (e : Event) (a : Bytes) :
 221     (step x s e).table a = none ↔
 222       s.table a = none ∧ ∀ av ∈ eventReads x e, av.1 ≠ a := by
 223   cases e with
 224   | save l => simp [step, eventReads]
 225   | «prefix» attempt d b => exact readFold_none _ _ _
 226   | query f v p c o => simp [step, eventReads, readOne_none]
 227   | opening l =>
 228     by_cases eq : a = l.address
 229     · subst a
 230       cases ht : s.table l.address <;>
 231         simp [step, eventReads, ht, readOne_none, completeEntry]
 232     · cases ht : s.table l.address <;>
 233         simp [step, eventReads, ht, readOne_none, completeEntry, eq, Ne.symm eq]
 234 
 235 theorem events_none (x : Public) (es : List Event) (s : Acc) (a : Bytes) :
 236     (es.foldl (step x) s).table a = none ↔
 237       s.table a = none ∧ ∀ av ∈ es.flatMap (eventReads x), av.1 ≠ a := by
 238   induction es generalizing s with
 239   | nil => simp
 240   | cons e es ih =>
 241     simp only [List.foldl_cons, ih, step_none, List.flatMap_cons,
 242       List.mem_append, or_imp, forall_and, and_assoc]
 243 
 244 theorem first_none (rs : List Read) (a : Bytes) :
 245     first rs a = none ↔ ∀ r ∈ rs, r.address ≠ a := by
 246   induction rs with
 247   | nil => simp [first]
 248   | cons r rs ih =>
 249     by_cases eq : r.address = a <;> simp [first, eq, ih]
 250 
 251 theorem eventLedger_none (x : Public) (k j : Nat) (e : SEvent) (a : Bytes) :
 252     first (eventLedger x k j e) a = none ↔
 253       ∀ av ∈ e.erase.flatMap (eventReads x), av.1 ≠ a := by
 254   rw [first_none]
 255   constructor
 256   · intro h av mem
 257     exact h ⟨av.1,av.2,eventOrigin k j e⟩ (List.mem_map.mpr ⟨av,mem,rfl⟩)
 258   · intro h r mem
 259     obtain ⟨av,hm,eq⟩ := List.mem_map.mp mem
 260     subst r
 261     exact h av hm
 262 
 263 theorem call_none (x : Public) (k j : Nat) (es : List SEvent) (s : Acc) (a : Bytes) :
 264     ((es.flatMap SEvent.erase).foldl (step x) s).table a = none ↔
 265       s.table a = none ∧ first (callLedger x k j es) a = none := by
 266   induction es generalizing j s with
 267   | nil => simp [callLedger, first]
 268   | cons e es ih =>
 269     rw [List.flatMap_cons, List.foldl_append, ih, events_none, callLedger,
 270       first_append, Option.or_eq_none_iff, eventLedger_none, and_assoc]
 271 
 272 /-- Table support and origin support coincide from the specified empty boundary. -/
 273 def Aligned (s : PrefixState) : Prop :=
 274   ∀ a, s.history.table a = none ↔ first s.ledger a = none
 275 
 276 theorem advance_aligned (x : Public) (k : Nat) (s : PrefixState)
 277     (o : Occurrence) (aligned : Aligned s) : Aligned (advance x k s o) := by
 278   intro a
 279   cases o with
 280   | call r =>
 281     change ((r.events.flatMap SEvent.erase).foldl (step x)
 282       ⟨s.history.table,[],[],[],false⟩).table a = none ↔
 283         first (s.ledger ++ callLedger x k 0 r.events) a = none
 284     rw [call_none, first_append, Option.or_eq_none_iff]
 285     exact and_congr (aligned a) Iff.rfl
 286   | outside b v =>
 287     change (readOne ⟨s.history.table,[],[],[],false⟩ (b,v)).table a = none ↔
 288       first (s.ledger ++ [⟨b,v,.outside k⟩]) a = none
 289     rw [readOne_none, first_append, Option.or_eq_none_iff]
 290     exact and_congr (aligned a) (by simp [first_none])
 291 
 292 theorem replay_aligned (x : Public) (os : List Occurrence) (k : Nat)
 293     (s : PrefixState) (aligned : Aligned s) : Aligned (replayFrom x k s os) := by
 294   induction os generalizing k s with
 295   | nil => exact aligned
 296   | cons o os ih => exact ih (k+1) (advance x k s o) (advance_aligned x k s o aligned)
 297 
 298 theorem prefix_aligned (x : Public) (os : List Occurrence) : Aligned (runPrefix x os) :=
 299   replay_aligned x os 0 empty (by intro a; simp [empty, first])
 300 
 301 /-- Origin is determined solely by the first ordered read in the prefix. -/
 302 theorem origin_first (x : Public) (os : List Occurrence) (a : Bytes) (o : Origin) :
 303     origins (runPrefix x os) a = some o ↔
 304       ∃ r, FirstAt (runPrefix x os).ledger a r ∧ r.origin = o := by
 305   simp only [origins, Option.map_eq_some_iff]
 306   constructor
 307   · rintro ⟨r,hr,ho⟩; exact ⟨r,(first_spec _ _ _).mp hr,ho⟩
 308   · rintro ⟨r,hr,ho⟩; exact ⟨r,(first_spec _ _ _).mpr hr,ho⟩
 309 
 310 /-- Every address in the actual memoized table has precisely this first definer. -/
 311 theorem table_origin_first (x : Public) (os : List Occurrence) (a : Bytes)
 312     (present : (runPrefix x os).history.table a ≠ none) :
 313     ∃ r, FirstAt (runPrefix x os).ledger a r ∧
 314       origins (runPrefix x os) a = some r.origin := by
 315   have hn : first (runPrefix x os).ledger a ≠ none :=
 316     fun h => present ((prefix_aligned x os a).mpr h)
 317   cases hf : first (runPrefix x os).ledger a with
 318   | none => exact False.elim (hn hf)
 319   | some r => exact ⟨r,(first_spec _ _ _).mp hf,by simp [origins,hf]⟩
 320 
 321 /-- Classification returns the entire first prover origin for REUSE. -/
 322 inductive Class where
 323   | owned
 324   | reuse (definer : Origin)
 325   | outside (occurrence : Nat)
 326   deriving DecidableEq
 327 
 328 def classify (wanted : Origin) : Origin → Class
 329   | .outside n => .outside n
 330   | o => if o = wanted then .owned else .reuse o
 331 
 332 def Owned (wanted found : Origin) : Prop := found = wanted
 333 def Reuse (wanted found : Origin) : Prop :=
 334   (∃ k j, found = .ordinary k j) ∨
 335   (∃ k j t, found = .owned k j t ∧ found ≠ wanted)
 336 def Outside (found : Origin) : Prop := ∃ n, found = .outside n
 337 
 338 /-- Disjoint, exhaustive cases; equality includes call/event and the complete tag.
 339     No assumption of hash/address injectivity, distinct roots or fresh salts. -/
 340 theorem classification (k j : Nat) (t : Tag) (found : Origin) :
 341     (Owned (.owned k j t) found ∨ Reuse (.owned k j t) found ∨ Outside found) ∧
 342     ¬ (Owned (.owned k j t) found ∧ Reuse (.owned k j t) found) ∧
 343     ¬ (Owned (.owned k j t) found ∧ Outside found) ∧
 344     ¬ (Reuse (.owned k j t) found ∧ Outside found) := by
 345   cases found with
 346   | outside n => simp [Owned, Reuse, Outside]
 347   | ordinary n e => simp [Owned, Reuse, Outside]
 348   | owned n e u =>
 349     by_cases eq : Origin.owned n e u = .owned k j t
 350     · simp [Owned, Reuse, Outside, eq]
 351     · refine ⟨Or.inr (Or.inl (Or.inr ⟨n,e,u,rfl,eq⟩)), ?_, ?_, ?_⟩
 352       · simp [Owned, eq]
 353       · simp [Outside]
 354       · simp [Outside]
 355 
 356 /-- Receipt identity is its commit EVENT occurrence, not just a matching address. -/
 357 structure Receipt where
 358   call : Nat
 359   event : Nat
 360   tree : Tree
 361   leaf : Leaf
 362 
 363 def Receipt.owner (r : Receipt) : Origin :=
 364   .owned r.call r.event ⟨r.leaf.instanceId,r.tree,r.leaf.position⟩
 365 
 366 def Receipt.at (r : Receipt) (os : List Occurrence) : Prop :=
 367   ∃ before after run es fs answer p c o,
 368     os = before ++ .call run :: after ∧ before.length = r.call ∧
 369     run.events = es ++ .commit r.tree r.leaf answer p c o :: fs ∧ es.length = r.event
 370 
 371 theorem commit_nonempty (x : Public) (k j : Nat) (before after : List SEvent)
 372     (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes) :
 373     first (callLedger x k j (before ++ .commit t l v p c o :: after)) l.address ≠ none := by
 374   induction before generalizing j with
 375   | nil =>
 376     simp [callLedger, eventLedger, SEvent.erase, eventReads, frameAddress, Leaf.address, first]
 377   | cons e es ih =>
 378     rw [List.cons_append, callLedger, first_append]
 379     intro hn
 380     exact ih (j+1) (Option.or_eq_none_iff.mp hn).2
 381 
 382 theorem replayFrom_append (x : Public) (before after : List Occurrence)
 383     (k : Nat) (s : PrefixState) :
 384     replayFrom x k s (before ++ after) =
 385       replayFrom x (k + before.length) (replayFrom x k s before) after := by
 386   induction before generalizing k s with
 387   | nil => simp [replayFrom]
 388   | cons o os ih =>
 389     simp [replayFrom, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
 390 
 391 theorem replay_extends (x : Public) (os : List Occurrence) (k : Nat) (s : PrefixState) :
 392     ∃ more, (replayFrom x k s os).ledger = s.ledger ++ more := by
 393   induction os generalizing k s with
 394   | nil => exact ⟨[],by simp [replayFrom]⟩
 395   | cons o os ih =>
 396     obtain ⟨more,hm⟩ := ih (k+1) (advance x k s o)
 397     exact ⟨occurrenceLedger x k o ++ more, by simpa [replayFrom,advance,List.append_assoc] using hm⟩
 398 
 399 /-- A syntactic receipt always has a definer, even in a refused run. -/
 400 theorem receipt_has_origin (x : Public) (os : List Occurrence) (r : Receipt)
 401     (atReceipt : r.at os) : ∃ found, report (runPrefix x os) r.leaf.address = some found := by
 402   obtain ⟨before,after,run,es,fs,v,p,c,o,hist,_,events,_⟩ := atReceipt
 403   subst os
 404   have hn := commit_nonempty x before.length 0 es fs r.tree r.leaf v p c o
 405   rw [← events] at hn
 406   let s := replayFrom x 0 empty before
 407   obtain ⟨more,hm⟩ := replay_extends x after (before.length+1) (advance x before.length s (.call run))
 408   have hfinal : (runPrefix x (before ++ Occurrence.call run :: after)).ledger =
 409       s.ledger ++ callLedger x before.length 0 run.events ++ more := by
 410     simpa [runPrefix, replayFrom_append, replayFrom, s, advance, occurrenceLedger] using hm
 411   have notnone : first (runPrefix x (before ++ Occurrence.call run :: after)).ledger r.leaf.address ≠ none := by
 412     rw [hfinal, first_append, first_append]
 413     intro h
 414     exact hn (Option.or_eq_none_iff.mp (Option.or_eq_none_iff.mp h).1).2
 415   cases hf : first (runPrefix x (before ++ Occurrence.call run :: after)).ledger r.leaf.address with
 416   | none => exact False.elim (notnone hf)
 417   | some q => exact ⟨q.origin,by simp [report,origins,hf]⟩
 418 
 419 theorem receipt_classification (x : Public) (os : List Occurrence) (r : Receipt)
 420     (atReceipt : r.at os) :
 421     ∃ found, report (runPrefix x os) r.leaf.address = some found ∧
 422       (Owned r.owner found ∨ Reuse r.owner found ∨ Outside found) ∧
 423       ¬ (Owned r.owner found ∧ Reuse r.owner found) ∧
 424       ¬ (Owned r.owner found ∧ Outside found) ∧
 425       ¬ (Reuse r.owner found ∧ Outside found) := by
 426   obtain ⟨found,hf⟩ := receipt_has_origin x os r atReceipt
 427   exact ⟨found,hf,classification r.call r.event _ found⟩
 428 
 429 /-- Result-blind execution and provenance; bottom is retained as an occurrence. -/
 430 def SRun.withResult (r : SRun) (result : Reply) : SRun := { r with result := result }
 431 
 432 theorem refusal_events (x : Public) (h : History) (r : SRun) (result : Reply) :
 433     execute x h (r.withResult result).erase = execute x h r.erase := rfl
 434 
 435 theorem refusal_ledger (x : Public) (k : Nat) (r : SRun) (result : Reply) :
 436     occurrenceLedger x k (.call (r.withResult result)) = occurrenceLedger x k (.call r) := rfl
 437 
 438 /-- Replacing any earlier call's publication decision leaves the entire ledger
 439     of a continuation unchanged. History.replies still records the actual result. -/
 440 theorem replay_ledger (x : Public) (os : List Occurrence) (k : Nat)
 441     (s u : PrefixState) (same : s.ledger = u.ledger) :
 442     (replayFrom x k s os).ledger = (replayFrom x k u os).ledger := by
 443   induction os generalizing k s u with
 444   | nil => exact same
 445   | cons o os ih =>
 446     apply ih
 447     simp only [advance]
 448     exact congrArg (fun l => l ++ occurrenceLedger x k o) same
 449 
 450 theorem refusal_retry (x : Public) (k : Nat) (s : PrefixState) (r : SRun)
 451     (published : Reply) (tail : List Occurrence) :
 452     (replayFrom x (k+1) (advance x k s (.call (r.withResult none))) tail).ledger =
 453     (replayFrom x (k+1) (advance x k s (.call (r.withResult published))) tail).ledger := by
 454   apply replay_ledger
 455   rfl
 456 
 457 theorem refusal_classification (x : Public) (k : Nat) (s : PrefixState) (r : SRun)
 458     (published : Reply) (tail : List Occurrence) (a : Bytes) :
 459     report (replayFrom x (k+1) (advance x k s (.call (r.withResult none))) tail) a =
 460     report (replayFrom x (k+1) (advance x k s (.call (r.withResult published))) tail) a := by
 461   unfold report origins
 462   rw [refusal_retry]
 463 
 464 theorem cache_report (x : Public) (k : Nat) (s : PrefixState) (os : List Occurrence)
 465     (a : Bytes) (r : Read) (hit : first s.ledger a = some r) :
 466     report (replayFrom x k s os) a = some r.origin := by
 467   obtain ⟨more,hm⟩ := replay_extends x os k s
 468   simp only [report,origins,hm,cache_hit s.ledger more a r hit,Option.map_some]
 469 
 470 theorem retry_distinct (k n j e : Nat) (t u : Tag) (later : k ≠ n) :
 471     Origin.owned k j t ≠ Origin.owned n e u := by
 472   intro eq
 473   exact later (Origin.owned.inj eq).1
 474 
 475 #print axioms erasure_execute
 476 #print axioms commit_order
 477 #print axioms observers_erasure
 478 #print axioms prefix_aligned
 479 #print axioms table_origin_first
 480 #print axioms receipt_classification
 481 #print axioms refusal_classification
 482 #print axioms cache_report
 483 #print axioms origin_first
 484 #print axioms cache_hit
 485 #print axioms classification
 486 #print axioms refusal_retry
 487 #print axioms retry_distinct
 488 end PVSim.Round23.Provenance
 489 end
```
