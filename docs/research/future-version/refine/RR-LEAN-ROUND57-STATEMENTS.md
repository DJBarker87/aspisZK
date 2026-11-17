# Round 57 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR57ActualTransport.lean (complete source with line numbers)

```lean
   1 import AspisRR57ReplayTransport
   2 
   3 /-! Obligation 2 on the actual shared experiment. No semantic interpretation
   4 of ordinary, cross-instance, outside or missing-label cases is performed. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round57
   8 open FS AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace AspisR1 OraclePortStoredExperimentC4
  14 attribute [local instance] Classical.propDecidable
  15 
  16 /-- Exact whole shared replay, including prior queries and cache hits. -/
  17 theorem operational_replay (H : Bytes → State) (x0 : Public) (n c : Nat)
  18     (sample : Nat → Fin n → Program Bytes State Public)
  19     (runs : Public → History → Law SRun)
  20     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  21     (provider : ChronologicalProviderFixed n c code)
  22     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  23     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
  24     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  25     let s := drive x0 0 Provenance.empty (scan H T)
  26     s.history.table = finish emptyTable (eval H (VisitTrace.erase T)).1 ∧
  27     s.history.log = (eval H (VisitTrace.erase T)).1 ∧
  28     s.ledger.map (received H) = (eval H (VisitTrace.erase T)).1 ∧
  29     ∀ a r, Provenance.first s.ledger a = some r ↔
  30       FirstAt s.ledger a r ∧ (finish emptyTable (eval H (VisitTrace.erase T)).1) a = some r.answer ∧
  31       report s a = some r.origin := by
  32   intro T s
  33   obtain ⟨linear,logged⟩ := operational_linear H n c sample runs code provider law nc pc adv D d
  34   have actual : raw (scan H T) = (eval H (VisitTrace.erase T)).1 :=
  35     logged.trans (congrArg Prod.fst (VisitTrace.run_projection H T))
  36   have consistent : ∀ av ∈ raw (scan H T), av.2 = H av.1 := by
  37     rw [actual]; exact FS.eval_consistent H _
  38   have projected := drive_projection H x0 0 Provenance.empty (scan H T) linear
  39     (by intro a v hv; cases hv) consistent
  40   have tab : s.history.table = finish emptyTable (eval H (VisitTrace.erase T)).1 := by
  41     change (drive x0 0 Provenance.empty (scan H T)).history.table = finish (fun _ => none) (eval H (VisitTrace.erase T)).1
  42     simpa only [Provenance.empty,actual] using projected.1
  43   have log : s.history.log = (eval H (VisitTrace.erase T)).1 := by
  44     simpa only [s,Provenance.empty,actual,List.nil_append] using projected.2
  45   refine ⟨tab,log,?_,?_⟩
  46   · rw [← log]
  47     apply received_log
  48     rw [log]; exact FS.eval_consistent H _
  49   · intro a r
  50     simpa only [s,← tab] using first_definer x0 (scan H T) a r
  51 
  52 /-- Transport EVERY invocation-list index, preserving the entire private run
  53 and its absolute event indices, with its actual prior read table and log. -/
  54 theorem operational_invocation (H : Bytes → State) (x0 : Public) (n c : Nat)
  55     (sample : Nat → Fin n → Program Bytes State Public)
  56     (runs : Public → History → Law SRun)
  57     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  58     (provider : ChronologicalProviderFixed n c code)
  59     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  60     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
  61     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  62     ∀ k v, (VisitTrace.run H T).2.2.2[k]? = some v →
  63     ∃ m before after, coordinate (scan H T) k = some m ∧ before.length = m ∧ (calls before).length = k ∧
  64       scan H T = before ++ Cell.call v.publicInput v.history v.call :: after ∧
  65       stream H T = before.map Cell.occurrence ++ .call v.call.privateRun :: after.map Cell.occurrence ∧
  66       (drive x0 0 Provenance.empty before).history.table = v.history.table ∧
  67       (drive x0 0 Provenance.empty before).history.log = v.history.log ∧
  68       v.call = Round47.replay v.publicInput v.history v.call.privateRun ∧
  69       ∀ j, v.call.privateRun.eventAt j =
  70         (match (stream H T)[m]? with | some (.call r) => r.eventAt j | _ => none) := by
  71   intro T k v atCall
  72   obtain ⟨m,before,after,coord,eq,len,count,embedded,events⟩ := invocation_embedding H T k v atCall
  73   obtain ⟨linear,logged⟩ := operational_linear H n c sample runs code provider law nc pc adv D d
  74   have consistent : ∀ av ∈ raw (scan H T), av.2 = H av.1 := by
  75     rw [logged,congrArg Prod.fst (VisitTrace.run_projection H T)]
  76     exact FS.eval_consistent H _
  77   obtain ⟨tab,log,rep⟩ := invocation_prefix H x0 _ before after _ _ _ linear consistent eq
  78   exact ⟨m,before,after,coord,len,count,eq,embedded,tab,log,rep,events⟩
  79 
  80 /-- The SAME original leaf/node events from OpeningAlignment, re-keyed from
  81 local call k to chronological occurrence m. Ghost markers retain width zero;
  82 there is no change to the structured event list or to receivedAt. -/
  83 theorem opening_receipts (H : Bytes → State) (x : Public) (h : History) (r : SRun)
  84     (k m : Nat) (id : CommitmentId) (t : Tree) (root : State) (b : Round50.TreeBuild 18)
  85     (index : Nat) (address : Bytes) (inputs : List Bytes)
  86     (aligned : Round55.OpeningAlignment H x h r k id t root b index address inputs)
  87     (before after : List Occurrence) (atCall : before.length = m) :
  88     (∃ j l fallback pole commit origin,
  89       r.eventAt j = some (.commit t l fallback pole commit origin) ∧
  90       l.instanceId = id ∧ l.position = index ∧ l.address = address ∧ l.label = H address ∧
  91       Round50.receivedAt x h r j address fallback = H address ∧
  92       (Receipt.mk m j t l).at (before ++ .call r :: after) ∧
  93       (Receipt.mk m j t l).owner = .owned m j ⟨id,t,index⟩) ∧
  94     ∀ level, level < 18 → ∃ q : NodeReceipt,
  95       q.call = m ∧ q.instanceId = id ∧ q.tree = t ∧ q.level = level ∧ q.index = index / 2^(level+1) ∧
  96       inputs[level]? = some (q.address x) ∧ q.at (before ++ .call r :: after) ∧
  97       ∃ fallback, Round50.receivedAt x h r q.event (q.address x) fallback = H (q.address x) := by
  98   constructor
  99   · obtain ⟨j,l,fallback,pole,commit,origin,_,instanceEq,_,pos,addr,label,event,received,_⟩ := aligned.1
 100     obtain ⟨es,fs,events,len⟩ := Round50.eventAt_split r j _ event
 101     refine ⟨j,l,fallback,pole,commit,origin,event,instanceEq,pos,addr,label,received,?_,?_⟩
 102     · exact ⟨before,after,r,es,fs,fallback,pole,commit,origin,rfl,atCall,events,len⟩
 103     · simp [Receipt.owner,instanceEq,pos]
 104   · intro level bound
 105     obtain ⟨q,le,re,fallback,pole,commit,origin,_,_,idEq,treeEq,lev,idx,input,event,received,_⟩ := aligned.2 level bound
 106     obtain ⟨es,fs,events,len⟩ := Round50.eventAt_split r q.event _ event
 107     let q' : NodeReceipt := { q with call := m }
 108     refine ⟨q',rfl,idEq,treeEq,lev,idx,input,?_,fallback,received⟩
 109     refine ⟨before,after,r,es,fs,le,re,fallback,pole,commit,origin,rfl,atCall,?_,len⟩
 110     simpa only [q',idEq,treeEq,lev,idx] using events
 111 
 112 #print axioms operational_replay
 113 #print axioms operational_invocation
 114 #print axioms opening_receipts
 115 end AspisRR.Round57
 116 end
```

## AspisRR57OccurrenceStream.lean (complete source with line numbers)

```lean
   1 import AspisRR56ExperimentAttachment
   2 
   3 /-! Chronological occurrence DATA of the unchanged operational trace.
   4 Simulator asks are represented by their completed structured call, exactly once.
   5 All other asks, including sampler and verifier cache hits, are outside occurrences.
   6 No source conformance or semantic first-definer classification is asserted. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Round57
  10 open FS AspisV8PairedCommitment
  11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13 open AspisRR.Repaired AspisRR.Operational
  14 open PVSim.Round23 PVSim.Round23.Provenance
  15 open AspisRR.VisitTrace
  16 variable {O R : Type}
  17 attribute [local instance] Classical.propDecidable
  18 
  19 inductive Cell where
  20   | outside (source : VisitTrace.Origin) (address : Bytes) (answer : State)
  21   | call (publicInput : Public) (history : History) (call : JointCall SRun)
  22 
  23 /-- The original Provenance constructor and original absolute event list. -/
  24 def Cell.occurrence : Cell → Occurrence
  25   | .outside _ a v => .outside a v
  26   | .call _ _ c => .call c.privateRun
  27 
  28 /-- x0 is unused for outside reads. Each call uses its own actual public input. -/
  29 def Cell.publicInput (x0 : Public) : Cell → Public
  30   | .outside _ _ _ => x0
  31   | .call x _ _ => x
  32 
  33 def scan (H : Bytes → State) : Trace SRun O → List Cell
  34   | .done _ => []
  35   | .ask source a next =>
  36       if source = .simulator then scan H (next (H a))
  37       else .outside source a (H a) :: scan H (next (H a))
  38   | .visit x h c next => .call x h c :: scan H next
  39 
  40 def stream (H : Bytes → State) (T : Trace SRun O) : List Occurrence :=
  41   (scan H T).map Cell.occurrence
  42 
  43 def drive (x0 : Public) : Nat → PrefixState → List Cell → PrefixState
  44   | _, s, [] => s
  45   | k, s, e :: es => drive x0 (k+1) (advance (e.publicInput x0) k s e.occurrence) es
  46 
  47 def raw : List Cell → List (Bytes × State) := List.flatMap fun e =>
  48   match e with | .outside _ a v => [(a,v)] | .call _ _ c => c.log
  49 
  50 def calls : List Cell → List (Public × History × JointCall SRun) :=
  51   List.filterMap fun e => match e with | .outside _ _ _ => none | .call x h c => some (x,h,c)
  52 
  53 def invocationData (v : Invocation SRun) : Public × History × JointCall SRun :=
  54   (v.publicInput,v.history,v.call)
  55 
  56 /-- Local invocation-list coordinate to ALL-occurrence coordinate. -/
  57 def coordinate : List Cell → Nat → Option Nat
  58   | [], _ => none
  59   | .outside _ _ _ :: es, k => (coordinate es k).map (·+1)
  60   | .call _ _ _ :: _, 0 => some 0
  61   | .call _ _ _ :: es, k+1 => (coordinate es k).map (·+1)
  62 
  63 theorem calls_scan (H : Bytes → State) (T : Trace SRun O) :
  64     calls (scan H T) = (VisitTrace.run H T).2.2.2.map invocationData := by
  65   induction T with
  66   | done o => rfl
  67   | ask source a next ih =>
  68     simp only [scan,VisitTrace.run]
  69     split <;> simpa [calls] using ih (H a)
  70   | visit x h c next ih => simpa [scan,calls,VisitTrace.run,invocationData] using congrArg (List.cons (x,h,c)) ih
  71 
  72 theorem coordinate_spec (es : List Cell) (k : Nat)
  73     (v : Public × History × JointCall SRun) (atCall : (calls es)[k]? = some v) :
  74     ∃ m before after, coordinate es k = some m ∧
  75       es = before ++ Cell.call v.1 v.2.1 v.2.2 :: after ∧
  76       before.length = m ∧ (calls before).length = k := by
  77   induction es generalizing k with
  78   | nil => simp [calls] at atCall
  79   | cons e es ih =>
  80     cases e with
  81     | outside source a w =>
  82       obtain ⟨m,before,after,coord,eq,len,count⟩ := ih k (by simpa [calls] using atCall)
  83       refine ⟨m+1,.outside source a w :: before,after,?_,by simp [eq],by simp [len],?_⟩
  84       · simp [coordinate,coord]
  85       · simpa [calls] using count
  86     | call x h c =>
  87       cases k with
  88       | zero =>
  89         have eq : (x,h,c) = v := by simpa [calls] using atCall
  90         cases eq
  91         exact ⟨0,[],es,rfl,rfl,rfl,rfl⟩
  92       | succ k =>
  93         obtain ⟨m,before,after,coord,eq,len,count⟩ := ih k (by simpa [calls] using atCall)
  94         refine ⟨m+1,.call x h c :: before,after,?_,by simp [eq],by simp [len],?_⟩
  95         · simp [coordinate,coord]
  96         · change (calls before).length + 1 = k + 1
  97           omega
  98 
  99 /-- Every original absolute structured-event index survives unchanged. -/
 100 theorem invocation_embedding (H : Bytes → State) (T : Trace SRun O)
 101     (k : Nat) (v : Invocation SRun) (atCall : (VisitTrace.run H T).2.2.2[k]? = some v) :
 102     ∃ m before after, coordinate (scan H T) k = some m ∧
 103       scan H T = before ++ Cell.call v.publicInput v.history v.call :: after ∧
 104       before.length = m ∧ (calls before).length = k ∧
 105       stream H T = before.map Cell.occurrence ++ .call v.call.privateRun :: after.map Cell.occurrence ∧
 106       ∀ j, v.call.privateRun.eventAt j =
 107         (match (stream H T)[m]? with | some (.call r) => r.eventAt j | _ => none) := by
 108   have atData : (calls (scan H T))[k]? = some (invocationData v) := by
 109     rw [calls_scan,List.getElem?_map,atCall]; rfl
 110   obtain ⟨m,before,after,coord,eq,len,count⟩ := coordinate_spec _ k _ atData
 111   refine ⟨m,before,after,coord,eq,len,count,?_,?_⟩
 112   · simp [stream,eq,Cell.occurrence,invocationData]
 113   · intro j
 114     simp [stream,eq,← len,Cell.occurrence,invocationData]
 115 
 116 theorem scan_seq (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R) :
 117     scan H (VisitTrace.seq P k) = scan H P ++ scan H (k (eval H (VisitTrace.erase P)).2) := by
 118   induction P with
 119   | done o => rfl
 120   | ask source a next ih =>
 121     simp only [VisitTrace.seq,scan,VisitTrace.erase,eval]
 122     split <;> simp_all
 123   | visit x h c next ih => simpa [VisitTrace.seq,scan,VisitTrace.erase] using congrArg (List.cons (.call x h c)) ih
 124 
 125 theorem scan_lift_simulator (H : Bytes → State) (P : Program Bytes State O) :
 126     scan H (VisitTrace.lift (Tape := SRun) .simulator P) = [] := by
 127   induction P with
 128   | done o => rfl
 129   | ask a next ih => simpa [VisitTrace.lift,scan] using ih (H a)
 130 
 131 theorem scan_lift_outside (H : Bytes → State) (source : VisitTrace.Origin)
 132     (outside : source ≠ .simulator) (P : Program Bytes State O) :
 133     scan H (VisitTrace.lift (Tape := SRun) source P) =
 134       (eval H P).1.map (fun av => Cell.outside source av.1 av.2) := by
 135   induction P with
 136   | done o => rfl
 137   | ask a next ih => simp [VisitTrace.lift,scan,outside,eval,ih (H a)]
 138 
 139 theorem trace_log_seq (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R) :
 140     (VisitTrace.run H (VisitTrace.seq P k)).1 =
 141       (VisitTrace.run H P).1 ++ (VisitTrace.run H (k (eval H (VisitTrace.erase P)).2)).1 := by
 142   rw [congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_seq,eval_bind]
 143   dsimp only
 144   rw [← congrArg Prod.fst (VisitTrace.run_projection H P),← congrArg Prod.fst (VisitTrace.run_projection H _)]
 145 
 146 theorem drive_append (x0 : Public) (k : Nat) (s : PrefixState) (a b : List Cell) :
 147     drive x0 k s (a ++ b) = drive x0 (k+a.length) (drive x0 k s a) b := by
 148   induction a generalizing k s with
 149   | nil => simp [drive]
 150   | cons e es ih => simp [drive,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
 151 
 152 #print axioms calls_scan
 153 #print axioms coordinate_spec
 154 #print axioms invocation_embedding
 155 #print axioms scan_seq
 156 #print axioms scan_lift_simulator
 157 #print axioms scan_lift_outside
 158 #print axioms trace_log_seq
 159 #print axioms drive_append
 160 end AspisRR.Round57
 161 end
```

## AspisRR57OpeningLedger.lean (complete source with line numbers)

```lean
   1 import AspisRR57ActualTransport
   2 
   3 /-! The Round55 owning receipts now use actual occurrence coordinates and
   4 actual first-definer reports. This does not interpret or charge those reports. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round57
   8 open FS AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace AspisR1 OraclePortStoredExperimentC4
  14 attribute [local instance] Classical.propDecidable
  15 
  16 /-- Replay only appends reads, including rejected/cached work. -/
  17 theorem drive_extends (x0 : Public) (k : Nat) (s : PrefixState) (es : List Cell) :
  18     ∃ more, (drive x0 k s es).ledger = s.ledger ++ more := by
  19   induction es generalizing k s with
  20   | nil => exact ⟨[],by simp [drive]⟩
  21   | cons e es ih =>
  22     obtain ⟨more,eq⟩ := ih (k+1) (Provenance.advance (e.publicInput x0) k s e.occurrence)
  23     refine ⟨occurrenceLedger (e.publicInput x0) k e.occurrence ++ more,?_⟩
  24     change (drive x0 (k+1) (Provenance.advance (e.publicInput x0) k s e.occurrence) es).ledger = _
  25     rw [eq]
  26     simp only [Provenance.advance,List.append_assoc]
  27 
  28 /-- A read in an embedded call has one actual FIRST definer. This theorem
  29 retains the whole origin, which can be ordinary or prior outside. -/
  30 theorem embedded_first (x0 : Public) (before after : List Cell) (x : Public)
  31     (h : History) (c : JointCall SRun) (a : Bytes)
  32     (read : Provenance.first (callLedger x before.length 0 c.privateRun.events) a ≠ none) :
  33     let s := drive x0 0 Provenance.empty (before ++ Cell.call x h c :: after)
  34     ∃ r, Provenance.first s.ledger a = some r ∧ FirstAt s.ledger a r ∧
  35       s.history.table a = some r.answer ∧ report s a = some r.origin := by
  36   intro s
  37   let pre := drive x0 0 Provenance.empty before
  38   obtain ⟨more,eq⟩ := drive_extends x0 (before.length+1)
  39     (Provenance.advance x before.length pre (.call c.privateRun)) after
  40   have ledger : s.ledger = pre.ledger ++ callLedger x before.length 0 c.privateRun.events ++ more := by
  41     simpa only [s,drive_append,Nat.zero_add,drive,Cell.publicInput,Cell.occurrence,
  42       Provenance.advance,occurrenceLedger,pre] using eq
  43   have hn : Provenance.first s.ledger a ≠ none := by
  44     rw [ledger,Provenance.first_append,Provenance.first_append]
  45     intro absent
  46     exact read (Option.or_eq_none_iff.mp (Option.or_eq_none_iff.mp absent).1).2
  47   cases hit : Provenance.first s.ledger a with
  48   | none => exact False.elim (hn hit)
  49   | some r => exact ⟨r,rfl,(first_definer x0 _ a r).mp hit⟩
  50 
  51 /-- The actual first-definer output for any original leaf or node event of
  52 an actual invocation. The prior table and log are not supplied as premises. -/
  53 theorem operational_event_first (H : Bytes → State) (x0 : Public) (n c : Nat)
  54     (sample : Nat → Fin n → Program Bytes State Public)
  55     (runs : Public → History → Law SRun)
  56     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  57     (provider : ChronologicalProviderFixed n c code)
  58     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  59     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
  60     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  61     let s := drive x0 0 Provenance.empty (scan H T)
  62     ∀ k v, (VisitTrace.run H T).2.2.2[k]? = some v →
  63     ∃ m, coordinate (scan H T) k = some m ∧
  64       (∀ j t l fallback pole commit origin,
  65         v.call.privateRun.eventAt j = some (.commit t l fallback pole commit origin) →
  66         (Receipt.mk m j t l).at (stream H T) ∧
  67         ∃ r, Provenance.first s.ledger l.address = some r ∧
  68           FirstAt s.ledger l.address r ∧ s.history.table l.address = some r.answer ∧ report s l.address = some r.origin) ∧
  69       (∀ j id t level index le re left right fallback pole commit origin,
  70         v.call.privateRun.eventAt j = some (.buildNode id t level index le re left right fallback pole commit origin) →
  71         (NodeReceipt.mk m j id t level index left right).at (stream H T) ∧
  72         ∃ r, Provenance.first s.ledger (Fixed.nodeAddress left right) = some r ∧
  73           FirstAt s.ledger (Fixed.nodeAddress left right) r ∧
  74           s.history.table (Fixed.nodeAddress left right) = some r.answer ∧
  75           report s (Fixed.nodeAddress left right) = some r.origin) := by
  76   intro T s k v atCall
  77   obtain ⟨m,before,after,coord,len,_,eq,embedded,_,_,_,_⟩ :=
  78     operational_invocation H x0 n c sample runs code provider law nc pc adv D d k v atCall
  79   have same : scan H T = before ++ Cell.call v.publicInput v.history v.call :: after := eq
  80   refine ⟨m,coord,?_,?_⟩
  81   · intro j t l fallback pole commit origin event
  82     obtain ⟨es,fs,events,eventLen⟩ := Round50.eventAt_split v.call.privateRun j _ event
  83     constructor
  84     · rw [embedded]
  85       exact ⟨before.map Cell.occurrence,after.map Cell.occurrence,v.call.privateRun,
  86         es,fs,fallback,pole,commit,origin,rfl,by simpa using len,events,eventLen⟩
  87     · have nonempty := Provenance.commit_nonempty v.publicInput before.length 0 es fs t l fallback pole commit origin
  88       rw [← events] at nonempty
  89       simpa only [s,same] using embedded_first x0 before after v.publicInput v.history v.call l.address nonempty
  90   · intro j id t level index le re left right fallback pole commit origin event
  91     obtain ⟨es,fs,events,eventLen⟩ := Round50.eventAt_split v.call.privateRun j _ event
  92     constructor
  93     · rw [embedded]
  94       exact ⟨before.map Cell.occurrence,after.map Cell.occurrence,v.call.privateRun,
  95         es,fs,le,re,fallback,pole,commit,origin,rfl,by simpa using len,events,eventLen⟩
  96     · have nonempty := Provenance.node_nonempty v.publicInput before.length 0 es fs id t level index le re left right fallback pole commit origin
  97       rw [← events] at nonempty
  98       simpa only [s,same,frameAddress] using embedded_first x0 before after v.publicInput v.history v.call (Fixed.nodeAddress left right) nonempty
  99 
 100 /-- All of Round55's owning opening receipts, simultaneously, have actual
 101 first definers after coordinate transport. No first origin is equated to owner. -/
 102 theorem alignment_first (H : Bytes → State) (x0 : Public) (n c : Nat)
 103     (sample : Nat → Fin n → Program Bytes State Public)
 104     (runs : Public → History → Law SRun)
 105     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 106     (provider : ChronologicalProviderFixed n c code)
 107     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
 108     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
 109     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 110     let s := drive x0 0 Provenance.empty (scan H T)
 111     ∀ k v, (VisitTrace.run H T).2.2.2[k]? = some v →
 112     ∀ id t root b index address inputs,
 113       Round55.OpeningAlignment H v.publicInput v.history v.call.privateRun k id t root b index address inputs →
 114     ∃ m, coordinate (scan H T) k = some m ∧
 115       (∃ j l, l.instanceId = id ∧ l.position = index ∧ l.address = address ∧
 116         (Receipt.mk m j t l).at (stream H T) ∧
 117         ∃ r, Provenance.first s.ledger address = some r ∧ FirstAt s.ledger address r ∧
 118           s.history.table address = some r.answer ∧ report s address = some r.origin) ∧
 119       ∀ level, level < 18 → ∃ q : NodeReceipt,
 120         q.call = m ∧ q.instanceId = id ∧ q.tree = t ∧ q.level = level ∧ q.index = index / 2^(level+1) ∧
 121         inputs[level]? = some (q.address v.publicInput) ∧ q.at (stream H T) ∧
 122         ∃ r, Provenance.first s.ledger (q.address v.publicInput) = some r ∧
 123           FirstAt s.ledger (q.address v.publicInput) r ∧
 124           s.history.table (q.address v.publicInput) = some r.answer ∧ report s (q.address v.publicInput) = some r.origin := by
 125   intro T s k v atCall id t root b index address inputs aligned
 126   obtain ⟨m,coord,leaves,nodes⟩ := operational_event_first H x0 n c sample runs code provider law nc pc adv D d k v atCall
 127   refine ⟨m,coord,?_,?_⟩
 128   · obtain ⟨j,l,fallback,pole,commit,origin,_,instanceEq,_,pos,addr,_,event,_,_⟩ := aligned.1
 129     obtain ⟨receipt,first⟩ := leaves j t l fallback pole commit origin event
 130     exact ⟨j,l,instanceEq,pos,addr,receipt,by simpa only [addr] using first⟩
 131   · intro level bound
 132     obtain ⟨q,le,re,fallback,pole,commit,origin,_,_,idEq,treeEq,lev,idx,input,event,_,_⟩ := aligned.2 level bound
 133     obtain ⟨receipt,first⟩ := nodes q.event id t level (index / 2^(level+1)) le re q.left q.right fallback pole commit origin event
 134     let q' : NodeReceipt := ⟨m,q.event,id,t,level,index / 2^(level+1),q.left,q.right⟩
 135     exact ⟨q',rfl,rfl,rfl,rfl,rfl,input,receipt,by simpa only [q',NodeReceipt.address,frameAddress] using first⟩
 136 
 137 /-- Round53's owning-cache equation and Provenance's persistent first report
 138 on the SAME prior prefix. Neither fallback nor ownership replaces the definer. -/
 139 theorem owner_cache_transport (x0 x : Public) (before after : List Cell)
 140     (id : CommitmentId) (t : Tree) (level index le re : Nat)
 141     (left right fallback : State) (pole commit : Bool) (origin : State × List Bytes)
 142     (r : Read)
 143     (hit : Provenance.first (drive x0 0 Provenance.empty before).ledger
 144       (Fixed.nodeAddress left right) = some r) :
 145     let pre := drive x0 0 Provenance.empty before
 146     (sstep x ⟨pre.history.table,[],[],[],false⟩
 147       (.buildNode id t level index le re left right fallback pole commit origin)).log =
 148         [(Fixed.nodeAddress left right,r.answer)] ∧
 149     report (drive x0 before.length pre after) (Fixed.nodeAddress left right) = some r.origin := by
 150   intro pre
 151   have values := drive_values x0 0 Provenance.empty before (by intro a; rfl)
 152   have cached : pre.history.table (Fixed.nodeAddress left right) = some r.answer := by
 153     rw [values,hit]; rfl
 154   exact ⟨(Round53.owning_cache_read x _ id t level index le re left right fallback r.answer
 155     pole commit origin cached).1,drive_cache_report x0 before.length pre after _ r hit⟩
 156 
 157 /-- Two outside reads shift the second invocation to occurrence 3. -/
 158 theorem coordinate_diagnostic (x : Public) (h : History) (c : JointCall SRun)
 159     (a : Bytes) (v : State) :
 160     coordinate [.outside .adversary a v,.call x h c,.outside .sampler a v,.call x h c] 0 = some 1 ∧
 161     coordinate [.outside .adversary a v,.call x h c,.outside .sampler a v,.call x h c] 1 = some 3 := by
 162   exact ⟨rfl,rfl⟩
 163 
 164 #print axioms owner_cache_transport
 165 #print axioms coordinate_diagnostic
 166 #print axioms drive_extends
 167 #print axioms embedded_first
 168 #print axioms operational_event_first
 169 #print axioms alignment_first
 170 end AspisRR.Round57
 171 end
```

## AspisRR57OperationalLedger.lean (complete source with line numbers)

```lean
   1 import AspisRR57OccurrenceStream
   2 
   3 /-! Provider/joint-law attachment of the chronological occurrence stream.
   4 Linear is a proof invariant, derived for the actual game, not a new contract. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round57
   8 open FS AspisV8PairedCommitment AspisR1 OraclePortStoredExperimentC4
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace
  14 variable {O R : Type}
  15 attribute [local instance] Classical.propDecidable
  16 
  17 abbrev finish (tab : Bytes → Option State) (log : List (Bytes × State)) :=
  18   AspisRR.LazyContext.finalTable tab log
  19 
  20 def Linear (H : Bytes → State) : (Bytes → Option State) → List (Bytes × State) → List Cell → Prop
  21   | _, _, [] => True
  22   | tab, log, .outside _ a v :: es =>
  23       v = H a ∧ Linear H (put tab a v) (log ++ [(a,v)]) es
  24   | tab, log, .call x h c :: es =>
  25       tab = h.table ∧ log = h.log ∧ c = Round47.replay x h c.privateRun ∧
  26       c.table = finish tab c.log ∧ Linear H c.table (log ++ c.log) es
  27 
  28 theorem finish_append (tab : Bytes → Option State) (a b : List (Bytes × State)) :
  29     finish tab (a ++ b) = finish (finish tab a) b := by
  30   exact List.foldl_append
  31 
  32 theorem raw_append (a b : List Cell) : raw (a ++ b) = raw a ++ raw b :=
  33   List.flatMap_append
  34 
  35 theorem linear_append (H : Bytes → State) (tab : Bytes → Option State)
  36     (log : List (Bytes × State)) (a b : List Cell) :
  37     Linear H tab log (a ++ b) ↔
  38       Linear H tab log a ∧ Linear H (finish tab (raw a)) (log ++ raw a) b := by
  39   induction a generalizing tab log with
  40   | nil => simp [Linear,raw,AspisRR.LazyContext.finalTable]
  41   | cons e es ih =>
  42     cases e with
  43     | outside source a v =>
  44       simp [Linear,raw,ih,finish_append,AspisRR.LazyContext.finalTable,List.append_assoc,and_assoc]
  45     | call x h c =>
  46       simp only [List.cons_append,Linear,raw,List.flatMap_cons]
  47       constructor
  48       · rintro ⟨ht,hl,rep,ft,tail⟩
  49         obtain ⟨head,rest⟩ := (ih c.table (log ++ c.log)).mp tail
  50         refine ⟨⟨ht,hl,rep,ft,head⟩,?_⟩
  51         simpa only [finish_append,← ft,List.append_assoc,raw] using rest
  52       · rintro ⟨⟨ht,hl,rep,ft,head⟩,rest⟩
  53         refine ⟨ht,hl,rep,ft,(ih _ _).mpr ⟨head,?_⟩⟩
  54         simpa only [finish_append,← ft,List.append_assoc,raw] using rest
  55 
  56 theorem outside_raw (source : VisitTrace.Origin) (log : List (Bytes × State)) :
  57     raw (log.map (fun av => Cell.outside source av.1 av.2)) = log := by
  58   induction log with
  59   | nil => rfl
  60   | cons av log ih =>
  61     change av :: raw (log.map (fun av => Cell.outside source av.1 av.2)) = av :: log
  62     rw [ih]
  63 
  64 theorem outside_linear (H : Bytes → State) (source : VisitTrace.Origin)
  65     (reads : List (Bytes × State)) (consistent : ∀ av ∈ reads, av.2 = H av.1)
  66     (tab : Bytes → Option State) (log : List (Bytes × State)) :
  67     Linear H tab log (reads.map (fun av => Cell.outside source av.1 av.2)) := by
  68   induction reads generalizing tab log with
  69   | nil => trivial
  70   | cons av reads ih =>
  71     exact ⟨consistent av (by simp),ih (fun q hq => consistent q (by simp [hq])) _ _⟩
  72 
  73 /-- One actual simulator block: the code's ordinary log is replaced by its
  74 ORIGINAL structured call, whose replay equality follows from joint support. -/
  75 theorem invoke_linear (H : Bytes → State) (n c : Nat)
  76     (runs : Public → History → Law SRun)
  77     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  78     (provider : ChronologicalProviderFixed n c code)
  79     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  80     (t : Fin n) (x : Public) (h : History) (agree : TableAgrees H h.table)
  81     (k : Reply → History → Trace SRun O)
  82     (tail : ∀ reply hh, TableAgrees H hh.table →
  83       Linear H hh.table hh.log (scan H (k reply hh)) ∧ raw (scan H (k reply hh)) = (VisitTrace.run H (k reply hh)).1) :
  84     Linear H h.table h.log (scan H (VisitTrace.invoke (code t) x h k)) ∧
  85       raw (scan H (VisitTrace.invoke (code t) x h k)) = (VisitTrace.run H (VisitTrace.invoke (code t) x h k)).1 := by
  86   have logged := provider.2 t x h H
  87   rw [complete_agrees H h.table agree] at logged
  88   have supported := joint_eval_supported H n (Round47.simulator runs) code law t x h agree
  89   obtain ⟨weight,mem,_⟩ := supported
  90   have rep := Round50.supported_replay runs x h (eval H (code t x h)).2 weight mem
  91   have good := track_agrees H (code t x h) h agree
  92   rw [track_eval] at good
  93   have rest := tail (eval H (code t x h)).2.reply
  94     ⟨finish h.table (eval H (code t x h)).1,h.log ++ (eval H (code t x h)).1,h.replies⟩ good
  95   simp only [VisitTrace.invoke,scan_seq,scan_lift_simulator,List.nil_append,VisitTrace.erase_lift,track_eval,scan]
  96   constructor
  97   · exact ⟨rfl,rfl,rep,by simpa only [logged.1] using logged.2.1,by simpa only [logged.1,logged.2.1,finish,AspisRR.LazyContext.finalTable] using rest.1⟩
  98   · rw [raw,List.flatMap_cons,trace_log_seq,congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_lift,track_eval]
  99     simp only [logged.1,scan,VisitTrace.run]
 100     congr 1
 101     simpa only [raw,finish,AspisRR.LazyContext.finalTable] using rest.2
 102 
 103 theorem game_linear (H : Bytes → State) (n c : Nat)
 104     (sample : Nat → Fin n → Program Bytes State Public)
 105     (runs : Public → History → Law SRun)
 106     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 107     (provider : ChronologicalProviderFixed n c code)
 108     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
 109     (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
 110     (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
 111     let T := VisitTrace.game sample code nc pc adv j xs hs q h
 112     Linear H h.table h.log (scan H T) ∧ raw (scan H T) = (VisitTrace.run H T).1 := by
 113   induction adv generalizing j xs hs q h with
 114   | output f => exact ⟨True.intro,rfl⟩
 115   | hash a k ih =>
 116     have rest := ih (H a) j xs hs (q+1)
 117       ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩ (agrees_put H h.table agree a)
 118     exact ⟨⟨rfl,rest.1⟩,congrArg (List.cons (a,H a)) rest.2⟩
 119   | prove x w k ih =>
 120     by_cases rel : LiteralProtocol.relation x w
 121     · simp only [VisitTrace.game,if_pos rel]
 122       apply invoke_linear H n c runs code provider law (pc j) x h agree
 123       intro reply hh good
 124       exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
 125     · simp only [VisitTrace.game,if_neg rel]
 126       exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
 127   | prove_h i k ih =>
 128     simp only [VisitTrace.game,scan_seq,VisitTrace.erase_lift,track_eval]
 129     have good := track_agrees H (sample i (nc j)) h agree
 130     rw [track_eval] at good
 131     have rest := invoke_linear H n c runs code provider law (pc j) (eval H (sample i (nc j))).2
 132       ⟨finish h.table (eval H (sample i (nc j))).1,h.log ++ (eval H (sample i (nc j))).1,h.replies⟩ good
 133       (fun reply hh => VisitTrace.game sample code nc pc (k reply) (j+1)
 134         ((eval H (sample i (nc j))).2::xs) ((eval H (sample i (nc j))).2::hs) q
 135         ⟨hh.table,hh.log,hh.replies ++ [reply]⟩)
 136       (fun reply hh good' => ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good')
 137     rw [scan_lift_outside H .sampler (by decide),track_eval]
 138     constructor
 139     · apply (linear_append H h.table h.log _ _).mpr
 140       exact ⟨outside_linear H .sampler _ (FS.eval_consistent H _) _ _,by simpa only [outside_raw,finish,AspisRR.LazyContext.finalTable] using rest.1⟩
 141     · rw [raw_append,outside_raw,trace_log_seq]
 142       rw [congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_lift,track_eval]
 143       dsimp only
 144       congr 1
 145       simpa only [finish,AspisRR.LazyContext.finalTable] using rest.2
 146 
 147 /-- The ONE actual experiment. Only the existing provider and joint-law rows
 148 are retained. No budget, well-formed-tree, visibility or freshness premise. -/
 149 theorem operational_linear (H : Bytes → State) (n c : Nat)
 150     (sample : Nat → Fin n → Program Bytes State Public)
 151     (runs : Public → History → Law SRun)
 152     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 153     (provider : ChronologicalProviderFixed n c code)
 154     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
 155     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
 156     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 157     Linear H emptyTable [] (scan H T) ∧ raw (scan H T) = (VisitTrace.run H T).1 := by
 158   intro T
 159   have head := game_linear H n c sample runs code provider law nc pc adv 0 [] [] 0
 160     ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv)
 161   simp only [T,VisitTrace.experiment,scan_seq,VisitTrace.erase_lift,scan]
 162   rw [scan_lift_outside H .verifier (by decide)]
 163   simp only [List.append_nil]
 164   constructor
 165   · apply (linear_append H _ _ _ _).mpr
 166     exact ⟨head.1,outside_linear H .verifier _ (FS.eval_consistent H _) _ _⟩
 167   · rw [raw_append,head.2,outside_raw,trace_log_seq,trace_log_seq]
 168     rw [congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_lift]
 169     simp only [VisitTrace.run,List.append_nil]
 170     congr 1
 171     rw [congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_lift]
 172 
 173 #print axioms finish_append
 174 #print axioms raw_append
 175 #print axioms linear_append
 176 #print axioms outside_raw
 177 #print axioms outside_linear
 178 #print axioms invoke_linear
 179 #print axioms game_linear
 180 #print axioms operational_linear
 181 end AspisRR.Round57
 182 end
```

## AspisRR57ReadCoordinates.lean (complete source with line numbers)

```lean
   1 import AspisRR57OpeningLedger
   2 
   3 /-! Exact read coordinates for the Round56 LeafRead event, with all prior
   4 outside reads and all structured erasure widths accounted for. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round57
   8 open FS AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace AspisR1 OraclePortStoredExperimentC4
  14 attribute [local instance] Classical.propDecidable
  15 
  16 theorem callLedger_append (x : Public) (k j : Nat) (a b : List SEvent) :
  17     callLedger x k j (a ++ b) = callLedger x k j a ++ callLedger x k (j+a.length) b := by
  18   induction a generalizing j with
  19   | nil => simp [callLedger]
  20   | cons e es ih => simp [callLedger,ih,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  21 
  22 /-- Within-call event j is absolute STRUCTURED j, not a read offset. -/
  23 theorem embedded_event_coordinate (x0 : Public) (before after : List Cell)
  24     (x : Public) (h : History) (c : JointCall SRun) (es fs : List SEvent) (e : SEvent)
  25     (events : c.privateRun.events = es ++ e :: fs) (i : Nat) (q : Read)
  26     (read : (eventLedger x before.length es.length e)[i]? = some q) :
  27     let pre := drive x0 0 Provenance.empty before
  28     let s := drive x0 0 Provenance.empty (before ++ Cell.call x h c :: after)
  29     s.ledger[pre.ledger.length + (callLedger x before.length 0 es).length + i]? = some q := by
  30   intro pre s
  31   obtain ⟨more,eq⟩ := drive_extends x0 (before.length+1)
  32     (Provenance.advance x before.length pre (.call c.privateRun)) after
  33   have ledger : s.ledger = pre.ledger ++ callLedger x before.length 0 c.privateRun.events ++ more := by
  34     simpa only [s,drive_append,Nat.zero_add,drive,Cell.publicInput,Cell.occurrence,
  35       Provenance.advance,occurrenceLedger,pre] using eq
  36   rw [ledger,events,callLedger_append]
  37   simp only [Nat.zero_add,callLedger]
  38   have inside : i < (eventLedger x before.length es.length e).length :=
  39 by
  40       by_contra bound
  41       rw [List.getElem?_eq_none (by omega)] at read
  42       contradiction
  43   simpa [List.getElem?_append,inside,List.append_assoc,Nat.add_assoc] using read
  44 
  45 /-- Both the raw provenance read (including its actual owner origin) and
  46 its RECEIVED actual-log value occupy precisely Round56.readOffset. -/
  47 theorem operational_leaf_coordinate (H : Bytes → State) (x0 : Public) (n c : Nat)
  48     (sample : Nat → Fin n → Program Bytes State Public)
  49     (runs : Public → History → Law SRun)
  50     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  51     (provider : ChronologicalProviderFixed n c code)
  52     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  53     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
  54     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  55     let s := drive x0 0 Provenance.empty (scan H T)
  56     ∀ k v, (VisitTrace.run H T).2.2.2[k]? = some v →
  57     ∃ m, coordinate (scan H T) k = some m ∧
  58       ∀ j t l fallback pole commit origin,
  59         v.call.privateRun.eventAt j = some (.commit t l fallback pole commit origin) →
  60         s.ledger[Round56.readOffset v j]? =
  61           some ⟨l.address,fallback,.owned m j ⟨l.instanceId,t,l.position⟩⟩ ∧
  62         (VisitTrace.run H T).1[Round56.readOffset v j]? = some (l.address,H l.address) := by
  63   intro T s k v atCall
  64   obtain ⟨m,before,after,coord,len,_,eq,_,_,priorLog,_,_⟩ :=
  65     operational_invocation H x0 n c sample runs code provider law nc pc adv D d k v atCall
  66   have same : scan H T = before ++ Cell.call v.publicInput v.history v.call :: after := eq
  67   have logEq : (drive x0 0 Provenance.empty before).history.log = v.history.log := priorLog
  68   have preLen : (drive x0 0 Provenance.empty before).ledger.length = v.history.log.length := by
  69     have addresses := drive_addresses x0 0 Provenance.empty before rfl
  70     have lengths := congrArg List.length addresses
  71     simpa only [List.length_map,logEq] using lengths
  72   refine ⟨m,coord,?_⟩
  73   intro j t l fallback pole commit origin event
  74   obtain ⟨es,fs,events,eventLen⟩ := Round50.eventAt_split v.call.privateRun j _ event
  75   have widths : (callLedger v.publicInput before.length 0 es).length =
  76       (allReads v.publicInput (es.flatMap SEvent.erase)).length := by
  77     have widths := congrArg List.length (call_addresses v.publicInput before.length 0 es)
  78     simpa only [List.length_map,allReads] using widths
  79   have read : (eventLedger v.publicInput before.length es.length (.commit t l fallback pole commit origin))[0]? =
  80       some ⟨l.address,fallback,.owned m j ⟨l.instanceId,t,l.position⟩⟩ := by
  81     simp [eventLedger,SEvent.erase,eventReads,eventOrigin,frameAddress,Leaf.address,len,eventLen]
  82   have rawRead := embedded_event_coordinate x0 before after v.publicInput v.history v.call es fs
  83     (.commit t l fallback pole commit origin) events 0 _ read
  84   have offset : Round56.readOffset v j =
  85       (drive x0 0 Provenance.empty before).ledger.length + (callLedger v.publicInput before.length 0 es).length + 0 := by
  86     simp [Round56.readOffset,preLen,widths,events,← eventLen,allReads]
  87   have atRead : s.ledger[Round56.readOffset v j]? =
  88       some ⟨l.address,fallback,.owned m j ⟨l.instanceId,t,l.position⟩⟩ := by
  89     simpa only [s,same,offset] using rawRead
  90   refine ⟨atRead,?_⟩
  91   have receivedEq : s.ledger.map (received H) = (eval H (VisitTrace.erase T)).1 :=
  92     (operational_replay H x0 n c sample runs code provider law nc pc adv D d).2.2.1
  93   have receivedAt := congrArg (fun log : List (Bytes × State) => log[Round56.readOffset v j]?) receivedEq
  94   rw [List.getElem?_map,atRead] at receivedAt
  95   have logProjection := congrArg Prod.fst (VisitTrace.run_projection H T)
  96   rw [← logProjection] at receivedAt
  97   exact receivedAt.symm
  98 
  99 #print axioms callLedger_append
 100 #print axioms embedded_event_coordinate
 101 #print axioms operational_leaf_coordinate
 102 end AspisRR.Round57
 103 end
```

## AspisRR57ReplayTransport.lean (complete source with line numbers)

```lean
   1 import AspisRR57OperationalLedger
   2 
   3 /-! Shared-table/log and first-definer transport. The raw Provenance ledger
   4 retains fallback operands; received values are read from the actual shared H.
   5 An owner at a later coordinate is deliberately not identified with its definer. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round57
   9 open FS AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisRR.VisitTrace
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- Cache reads agree with H; this includes an earlier ordinary/outside definer. -/
  18 theorem outside_step (H : Bytes → State) (x0 : Public) (k : Nat) (s : PrefixState)
  19     (a : Bytes) (agree : TableAgrees H s.history.table) :
  20     (Provenance.advance x0 k s (.outside a (H a))).history.table = put s.history.table a (H a) ∧
  21     (Provenance.advance x0 k s (.outside a (H a))).history.log = s.history.log ++ [(a,H a)] := by
  22   have value : (s.history.table a).getD (H a) = H a := by
  23     cases hit : s.history.table a with
  24     | none => rfl
  25     | some v => exact agree a v hit
  26   constructor
  27   · funext b
  28     by_cases eq : b = a
  29     · subst b; simp [Provenance.advance,readOne,Repaired.completeEntry,put,value]
  30     · simp [Provenance.advance,readOne,Repaired.completeEntry,put,eq]
  31   · simp [Provenance.advance,readOne,value]
  32 
  33 theorem finish_agrees (H : Bytes → State) (tab : Bytes → Option State)
  34     (agree : TableAgrees H tab) (log : List (Bytes × State))
  35     (consistent : ∀ av ∈ log, av.2 = H av.1) : TableAgrees H (finish tab log) := by
  36   induction log generalizing tab with
  37   | nil => exact agree
  38   | cons av log ih =>
  39     change TableAgrees H (finish (put tab av.1 av.2) log)
  40     have value := consistent av (by simp)
  41     rw [value]
  42     exact ih _ (agrees_put H tab agree av.1) (fun q hq => consistent q (by simp [hq]))
  43 
  44 /-- Exact read-table and ordered-log equality, from an arbitrary prior prefix. -/
  45 theorem drive_projection (H : Bytes → State) (x0 : Public) (k : Nat)
  46     (s : PrefixState) (es : List Cell) (linear : Linear H s.history.table s.history.log es)
  47     (agree : TableAgrees H s.history.table)
  48     (consistent : ∀ av ∈ raw es, av.2 = H av.1) :
  49     (drive x0 k s es).history.table = finish s.history.table (raw es) ∧
  50     (drive x0 k s es).history.log = s.history.log ++ raw es := by
  51   induction es generalizing k s with
  52   | nil => exact ⟨rfl,by simp [drive,raw]⟩
  53   | cons e es ih =>
  54     cases e with
  55     | outside source a v =>
  56       obtain ⟨value,tail⟩ := linear
  57       subst v
  58       have nextStep := outside_step H x0 k s a agree
  59       have rest := ih (k+1) (Provenance.advance x0 k s (.outside a (H a)))
  60         (by simpa only [nextStep.1,nextStep.2] using tail)
  61         (by rw [nextStep.1]; exact agrees_put H _ agree a)
  62         (fun q hq => consistent q (by
  63           change q ∈ _ ++ raw es
  64           exact List.mem_append_right _ hq))
  65       simpa [drive,Cell.publicInput,Cell.occurrence,raw,nextStep.1,nextStep.2,finish_append,
  66         AspisRR.LazyContext.finalTable,List.append_assoc] using rest
  67     | call x h c =>
  68       obtain ⟨tab,log,rep,ft,tail⟩ := linear
  69       have nextStep : (Provenance.advance x k s (.call c.privateRun)).history.table = c.table ∧
  70           (Provenance.advance x k s (.call c.privateRun)).history.log = s.history.log ++ c.log := by
  71         have tableEq : (execute x s.history c.privateRun.erase).table = c.table := by
  72           conv_rhs => rw [rep]
  73           simpa only [Round47.replay,PVSim.Round23.replay,execute,tab] using (rfl :
  74             (execute x s.history c.privateRun.erase).table = (execute x s.history c.privateRun.erase).table)
  75         have logEq : (execute x s.history c.privateRun.erase).log = c.log := by
  76           conv_rhs => rw [rep]
  77           simp only [Round47.replay,PVSim.Round23.replay,execute,tab]
  78         exact ⟨tableEq,congrArg (List.append s.history.log) logEq⟩
  79       have nextAgree : TableAgrees H c.table := by
  80         rw [ft]; exact finish_agrees H _ agree _ (fun q hq => consistent q (by
  81           change q ∈ _ ++ raw es
  82           exact List.mem_append_left _ hq))
  83       have rest := ih (k+1) (Provenance.advance x k s (.call c.privateRun))
  84         (by simpa only [nextStep.1,nextStep.2] using tail)
  85         (by simpa only [nextStep.1] using nextAgree)
  86         (fun q hq => consistent q (by
  87           change q ∈ _ ++ raw es
  88           exact List.mem_append_right _ hq))
  89       simpa only [drive,Cell.publicInput,Cell.occurrence,raw,List.flatMap_cons,
  90         nextStep.1,nextStep.2,finish_append,← ft,List.append_assoc] using rest
  91 
  92 /-- At every embedded invocation the replay has its actual prior table/log,
  93 including ALL earlier outside occurrences. No assertion about History.replies:
  94 failed relation gates append replies without an invocation. -/
  95 theorem invocation_prefix (H : Bytes → State) (x0 : Public) (es before after : List Cell)
  96     (x : Public) (h : History) (c : JointCall SRun)
  97     (linear : Linear H emptyTable [] es)
  98     (consistent : ∀ av ∈ raw es, av.2 = H av.1)
  99     (atCall : es = before ++ Cell.call x h c :: after) :
 100     (drive x0 0 Provenance.empty before).history.table = h.table ∧
 101     (drive x0 0 Provenance.empty before).history.log = h.log ∧
 102     c = Round47.replay x h c.privateRun := by
 103   subst es
 104   obtain ⟨head,tail⟩ := (linear_append H emptyTable [] before _).mp linear
 105   have projected := drive_projection H x0 0 Provenance.empty before head
 106     (by intro a v hv; cases hv) (fun q hq => consistent q (by simp [raw_append,hq]))
 107   exact ⟨projected.1.trans tail.1,by simpa only [Provenance.empty,List.nil_append] using projected.2.trans tail.2.1,tail.2.2.1⟩
 108 
 109 /-- The table reads only the address/answer operands; opening bookkeeping
 110 and save/ghost events do not change this shared-table equation. -/
 111 theorem readOne_table (s : Acc) (av : Bytes × State) (a : Bytes) :
 112     (readOne s av).table a =
 113       (s.table a).or (if av.1 = a then some av.2 else none) := by
 114   by_cases eq : av.1 = a
 115   · subst a; cases hit : s.table av.1 <;> simp [readOne,Repaired.completeEntry,hit]
 116   · simp [readOne,Repaired.completeEntry,Ne.symm eq,eq,Option.or_none]
 117 
 118 theorem reads_table (s : Acc) (rs : List (Bytes × State)) (a : Bytes) :
 119     (rs.foldl readOne s).table a =
 120       (s.table a).or ((rs.find? (fun av => av.1 = a)).map Prod.snd) := by
 121   induction rs generalizing s with
 122   | nil => simp
 123   | cons av rs ih =>
 124     rw [List.foldl_cons,ih,readOne_table]
 125     by_cases eq : av.1 = a <;> simp [List.find?,eq,Option.or_assoc]
 126 
 127 theorem step_table_reads (x : Public) (s : Acc) (e : Event) :
 128     (PVSim.Round23.step x s e).table = ((eventReads x e).foldl readOne s).table := by
 129   cases e with
 130   | save l => rfl
 131   | «prefix» a d b => rfl
 132   | query f v p c o => rfl
 133   | opening l =>
 134     funext a
 135     cases hit : s.table l.address with
 136     | none =>
 137       by_cases eq : a = l.address <;> simp [PVSim.Round23.step,eventReads,readOne,Repaired.completeEntry,hit,eq]
 138     | some v => simp [PVSim.Round23.step,eventReads,readOne,Repaired.completeEntry,hit]
 139 
 140 /-- First raw ledger answer is exactly the table value, even when LATER
 141 annotations disagree with cache answers. -/
 142 def ValueAligned (s : PrefixState) : Prop :=
 143   ∀ a, s.history.table a = (Provenance.first s.ledger a).map Read.answer
 144 
 145 theorem first_map_answer (rs : List (Bytes × State)) (origin : Provenance.Origin) (a : Bytes) :
 146     (Provenance.first (rs.map (fun av => Read.mk av.1 av.2 origin)) a).map Read.answer =
 147       (rs.find? (fun av => av.1 = a)).map Prod.snd := by
 148   induction rs with
 149   | nil => rfl
 150   | cons av rs ih =>
 151     by_cases eq : av.1 = a <;> simp [Provenance.first,List.find?,eq,ih]
 152 
 153 theorem event_table_ledger (x : Public) (k j : Nat) (e : SEvent) (s : Acc) (a : Bytes) :
 154     (sstep x s e).table a =
 155       (s.table a).or ((Provenance.first (eventLedger x k j e) a).map Read.answer) := by
 156   cases e with
 157   | ordinary e =>
 158     rw [sstep,SEvent.erase,List.foldl_cons,List.foldl_nil,step_table_reads,reads_table]
 159     simp only [eventLedger,SEvent.erase,List.flatMap_cons,List.flatMap_nil,List.append_nil,first_map_answer]
 160   | commit t l v p c o =>
 161     simp [sstep,SEvent.erase,PVSim.Round23.step,eventReads,eventLedger,Provenance.first,readOne_table]
 162   | buildNode id t level index le re l r v p c o =>
 163     simp [sstep,SEvent.erase,PVSim.Round23.step,eventReads,eventLedger,Provenance.first,readOne_table]
 164   | treeBuilt id t height rootEvent root => simp [sstep,SEvent.erase,eventLedger,Provenance.first]
 165 
 166 theorem call_table_ledger (x : Public) (k j : Nat) (es : List SEvent) (s : Acc) (a : Bytes) :
 167     ((es.flatMap SEvent.erase).foldl (PVSim.Round23.step x) s).table a =
 168       (s.table a).or ((Provenance.first (callLedger x k j es) a).map Read.answer) := by
 169   induction es generalizing j s with
 170   | nil => simp [callLedger,Provenance.first]
 171   | cons e es ih =>
 172     rw [List.flatMap_cons,List.foldl_append,ih (j+1),callLedger,Provenance.first_append]
 173     change ((sstep x s e).table a).or _ = _
 174     rw [event_table_ledger]
 175     cases Provenance.first (eventLedger x k j e) a <;> simp [Option.or_assoc]
 176 
 177 theorem advance_values (x : Public) (k : Nat) (s : PrefixState) (o : Occurrence)
 178     (aligned : ValueAligned s) : ValueAligned (Provenance.advance x k s o) := by
 179   intro a
 180   cases o with
 181   | outside b v =>
 182     change (readOne ⟨s.history.table,[],[],[],false⟩ (b,v)).table a = _
 183     rw [readOne_table]
 184     simp only [Provenance.advance,Provenance.first_append]
 185     have ht := aligned a
 186     by_cases eq : b = a <;> simp [occurrenceLedger,Provenance.first,eq,Option.map_or,ht]
 187     cases hf : Provenance.first s.ledger a <;> simp [hf] at ht ⊢
 188   | call r =>
 189     change ((r.events.flatMap SEvent.erase).foldl (PVSim.Round23.step x) ⟨s.history.table,[],[],[],false⟩).table a = _
 190     rw [call_table_ledger x k 0]
 191     simp [Provenance.advance,occurrenceLedger,Provenance.first_append,aligned a,Option.map_or]
 192 
 193 theorem drive_values (x0 : Public) (k : Nat) (s : PrefixState) (es : List Cell)
 194     (aligned : ValueAligned s) : ValueAligned (drive x0 k s es) := by
 195   induction es generalizing k s with
 196   | nil => exact aligned
 197   | cons e es ih => exact ih (k+1) _ (advance_values _ _ s e.occurrence aligned)
 198 
 199 /-- Report and full first-definer output are the unchanged Provenance functions;
 200 the found answer equals the shared replay table, not a later owning fallback. -/
 201 theorem first_definer (x0 : Public) (es : List Cell) (a : Bytes) (r : Read) :
 202     let s := drive x0 0 Provenance.empty es
 203     Provenance.first s.ledger a = some r ↔
 204       FirstAt s.ledger a r ∧ s.history.table a = some r.answer ∧
 205       report s a = some r.origin := by
 206   intro s
 207   constructor
 208   · intro hit
 209     have values := drive_values x0 0 Provenance.empty es (by intro b; rfl)
 210     exact ⟨(Provenance.first_spec _ _ _).mp hit,by rw [values,hit]; rfl,by simp [report,origins,hit]⟩
 211   · intro h; exact (Provenance.first_spec _ _ _).mpr h.1
 212 
 213 /-- Erased reads and the call ledger have the same length/order of addresses.
 214 Absolute structured indices are independent of erased widths. -/
 215 theorem call_addresses (x : Public) (k j : Nat) (es : List SEvent) :
 216     (callLedger x k j es).map Read.address =
 217       ((es.flatMap SEvent.erase).flatMap (eventReads x)).map Prod.fst := by
 218   induction es generalizing j with
 219   | nil => rfl
 220   | cons e es ih =>
 221     simp [callLedger,eventLedger,ih,List.flatMap_append,List.map_append,List.map_map]
 222 
 223 theorem reads_addresses (s : Acc) (rs : List (Bytes × State)) :
 224     (rs.foldl readOne s).log.map Prod.fst = s.log.map Prod.fst ++ rs.map Prod.fst := by
 225   induction rs generalizing s with
 226   | nil => simp
 227   | cons av rs ih => simp [List.foldl_cons,ih,readOne,List.map_append,List.append_assoc]
 228 
 229 theorem step_addresses (x : Public) (s : Acc) (e : Event) :
 230     (PVSim.Round23.step x s e).log.map Prod.fst = s.log.map Prod.fst ++ (eventReads x e).map Prod.fst := by
 231   cases e with
 232   | save l => simp [PVSim.Round23.step,eventReads]
 233   | «prefix» a d b => exact reads_addresses _ _
 234   | query f v p c o => exact reads_addresses _ _
 235   | opening l =>
 236     cases hit : s.table l.address <;> simp [PVSim.Round23.step,eventReads,hit,readOne,List.map_append]
 237 
 238 theorem events_addresses (x : Public) (s : Acc) (es : List Event) :
 239     (es.foldl (PVSim.Round23.step x) s).log.map Prod.fst =
 240       s.log.map Prod.fst ++ (es.flatMap (eventReads x)).map Prod.fst := by
 241   induction es generalizing s with
 242   | nil => simp
 243   | cons e es ih => simp [List.foldl_cons,ih,step_addresses,List.map_append,List.append_assoc]
 244 
 245 theorem drive_addresses (x0 : Public) (k : Nat) (s : PrefixState) (es : List Cell)
 246     (aligned : s.ledger.map Read.address = s.history.log.map Prod.fst) :
 247     (drive x0 k s es).ledger.map Read.address = (drive x0 k s es).history.log.map Prod.fst := by
 248   induction es generalizing k s with
 249   | nil => exact aligned
 250   | cons e es ih =>
 251     apply ih
 252     cases e with
 253     | outside source a v => simp [Provenance.advance,Cell.occurrence,Cell.publicInput,occurrenceLedger,readOne,List.map_append,aligned]
 254     | call x h c =>
 255       simp only [Provenance.advance,Cell.occurrence,Cell.publicInput,List.map_append,occurrenceLedger]
 256       rw [call_addresses,execute,events_addresses]
 257       simp only [SRun.erase,List.map_nil,List.nil_append,aligned]
 258 
 259 def received (H : Bytes → State) (r : Read) : Bytes × State := (r.address,H r.address)
 260 
 261 theorem received_log (H : Bytes → State) (x0 : Public) (es : List Cell)
 262     (consistent : ∀ av ∈ (drive x0 0 Provenance.empty es).history.log, av.2 = H av.1) :
 263     (drive x0 0 Provenance.empty es).ledger.map (received H) =
 264       (drive x0 0 Provenance.empty es).history.log := by
 265   have addresses := drive_addresses x0 0 Provenance.empty es rfl
 266   have eq : ((drive x0 0 Provenance.empty es).history.log.map Prod.fst).map
 267       (fun a => (a,H a)) = (drive x0 0 Provenance.empty es).history.log := by
 268     rw [List.map_map]
 269     conv_rhs => rw [← List.map_id (drive x0 0 Provenance.empty es).history.log]
 270     apply List.map_congr_left
 271     intro av mem
 272     exact Prod.ext rfl (consistent av mem).symm
 273   rw [← eq,← addresses,List.map_map]
 274   rfl
 275 
 276 /-- All prior first definers survive the complete continuation, including
 277 cached calls. Uses the same cache law as Round53; no freshness premise. -/
 278 theorem drive_cache_report (x0 : Public) (k : Nat) (s : PrefixState)
 279     (es : List Cell) (a : Bytes) (r : Read) (hit : Provenance.first s.ledger a = some r) :
 280     report (drive x0 k s es) a = some r.origin := by
 281   induction es generalizing k s with
 282   | nil => simp [drive,report,origins,hit]
 283   | cons e es ih =>
 284     apply ih
 285     exact Provenance.cache_hit _ _ a r hit
 286 
 287 #print axioms call_addresses
 288 #print axioms reads_addresses
 289 #print axioms step_addresses
 290 #print axioms events_addresses
 291 #print axioms drive_addresses
 292 #print axioms received_log
 293 #print axioms drive_cache_report
 294 #print axioms first_map_answer
 295 #print axioms outside_step
 296 #print axioms finish_agrees
 297 #print axioms drive_projection
 298 #print axioms invocation_prefix
 299 #print axioms readOne_table
 300 #print axioms reads_table
 301 #print axioms step_table_reads
 302 #print axioms event_table_ledger
 303 #print axioms call_table_ledger
 304 #print axioms advance_values
 305 #print axioms drive_values
 306 #print axioms first_definer
 307 end AspisRR.Round57
 308 end
```
