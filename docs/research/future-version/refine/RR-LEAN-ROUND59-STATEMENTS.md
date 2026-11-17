# Round 59 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR59AcceptedDefiners.lean (complete source with line numbers)

```lean
   1 import AspisRR59OpeningSemantics
   2 
   3 /-! Operational interpretation of every authenticated leaf/path receipt.
   4 The original semantic events are not weakened to turn a residual into a charge. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round59
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace Round57 Round58 Round50
  14 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  15 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
  16 attribute [local instance] Classical.propDecidable
  17 
  18 /-- Same accepted parse, reused builds, typed associations and all 22 openings.
  19 Every leaf and all 18 nodes retain their actual first definer. No semantic
  20 event inclusion, recovery implication or probability bound is asserted. -/
  21 theorem accepted_definer_interpretation (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
  22     (sample : Nat → Fin n → Program Bytes State Public)
  23     (runs : Public → History → Law SRun)
  24     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  25     (honest : Round54.HonestCodeWellFormed2 code)
  26     (provider : ChronologicalProviderFixed n c code)
  27     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  28     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  29     (coins : HonestIdeal.Coins) :
  30     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  31     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  32     let es := scan H T
  33     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  34     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  35     ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
  36       AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
  37       (BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) ∨
  38       ∀ kind, kind < 3 → committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) →
  39         ∃ (v : Invocation SRun) (k m done : Nat) (id : CommitmentId) (t : Tree)
  40           (rootEvent : Nat) (b : TreeBuild 18),
  41           (VisitTrace.run H T).2.2.2[k]? = some v ∧ coordinate es k = some m ∧
  42           es[m]? = some (.call v.publicInput v.history v.call) ∧
  43           v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
  44           b.event = rootEvent ∧ b.root = committedRoot p kind ∧
  45           b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
  46           (∀ cut, m < cut →
  47             (∀ j l, (j,l) ∈ b.leaves → l.instanceId = id ∧ l.root = committedRoot p kind ∧
  48               HistoricalSave es cut t l ∧
  49               (l ∈ historicalInformation es cut id t (committedRoot p kind) ↔
  50                 l ∈ information es cut id (committedRoot p kind))) ∧
  51             (∀ node ∈ b.nodes m id t 0, node.call = m ∧ node.instanceId = id ∧ node.tree = t) ∧
  52             ∀ pos, pos < 22 → ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
  53               Round55.OpeningAlignment H v.publicInput v.history v.call.privateRun k id t
  54                 (committedRoot p kind) b (index q kind pos) (leaf p kind pos)
  55                 (inputTrace H ap (H (leaf p kind pos))) ∧
  56               AssociatedOpening H es cut m v.publicInput id t (committedRoot p kind) kind
  57                 (index q kind pos) (leaf p kind pos) (inputTrace H ap (H (leaf p kind pos))) ∧
  58               InterpretedOpening x0 es cut m v.publicInput id t (committedRoot p kind)
  59                 (index q kind pos) (leaf p kind pos) (inputTrace H ap (H (leaf p kind pos))))) := by
  60   intro G T es budget accepted
  61   obtain ⟨p,q,parsed,result⟩ := accepted_historical_information H iv n c Q sample runs code
  62     honest provider law nc pc adv D coins budget accepted
  63   refine ⟨p,q,parsed,?_⟩
  64   rcases result with collision | builds
  65   · exact Or.inl collision
  66   right
  67   intro kind bound reused
  68   obtain ⟨v,k,m,done,id,t,rootEvent,b,hit,coord,atCall,marker,eventEq,rootEq,valid,inventory⟩ :=
  69     builds kind bound reused
  70   refine ⟨v,k,m,done,id,t,rootEvent,b,hit,coord,atCall,marker,eventEq,rootEq,valid,?_⟩
  71   intro cut prior
  72   obtain ⟨leaves,nodes,paths⟩ := inventory cut prior
  73   refine ⟨leaves,nodes,?_⟩
  74   intro pos posBound
  75   obtain ⟨ap,aligned,associated⟩ := paths pos posBound
  76   obtain ⟨m',coord',interpreted⟩ := interpret_alignment H x0 n c sample runs code provider law
  77     nc pc adv D AspisR33.dV_aspisR33 k v hit id t (committedRoot p kind) b
  78     (index q kind pos) (leaf p kind pos) (inputTrace H ap (H (leaf p kind pos))) aligned
  79   have same : m' = m := Option.some.inj (coord'.symm.trans coord)
  80   subst m'
  81   exact ⟨ap,aligned,associated,interpreted cut prior⟩
  82 
  83 #print axioms accepted_definer_interpretation
  84 end AspisRR.Round59
  85 end
```

## AspisRR59DefinerLocation.lean (complete source with line numbers)

```lean
   1 import AspisRR58AcceptedInformation
   2 import AspisRR58HistoricalCuts
   3 
   4 /-! Inverse location of actual first reads. All outside sources and ordinary
   5 structured events remain present; location does not imply public visibility. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round59
   9 open FS AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisRR.VisitTrace Round57 Round58
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- Exact structured-event location, including an erased event's read width. -/
  18 theorem call_read_location (x : Public) (k j : Nat) (events : List SEvent) (r : Read)
  19     (mem : r ∈ callLedger x k j events) :
  20     ∃ before e after, events = before ++ e :: after ∧
  21       r ∈ eventLedger x k (j + before.length) e := by
  22   induction events generalizing j with
  23   | nil => simp [callLedger] at mem
  24   | cons e es ih =>
  25     rcases List.mem_append.mp mem with hit | hit
  26     · exact ⟨[],e,es,rfl,by simpa using hit⟩
  27     · obtain ⟨before,e',after,eq,hit⟩ := ih (j+1) hit
  28       exact ⟨e::before,e',after,by simp [eq],by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit⟩
  29 
  30 /-- Every appended raw read comes from one actual occurrence. No call-only
  31 coordinate is substituted for an occurrence coordinate. -/
  32 theorem drive_read_location (x0 : Public) (k : Nat) (s : PrefixState)
  33     (es : List Cell) (r : Read) (mem : r ∈ (drive x0 k s es).ledger) :
  34     r ∈ s.ledger ∨ ∃ before e after, es = before ++ e :: after ∧
  35       r ∈ occurrenceLedger (e.publicInput x0) (k + before.length) e.occurrence := by
  36   induction es generalizing k s with
  37   | nil => exact Or.inl mem
  38   | cons e es ih =>
  39     rcases ih (k+1) (Provenance.advance (e.publicInput x0) k s e.occurrence) mem with hit | hit
  40     · rcases List.mem_append.mp hit with old | here
  41       · exact Or.inl old
  42       · exact Or.inr ⟨[],e,es,rfl,by simpa using here⟩
  43     · obtain ⟨before,e',after,eq,hit⟩ := hit
  44       exact Or.inr ⟨e::before,e',after,by simp [eq],by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit⟩
  45 
  46 /-- Full data witness for a first definer. Ordinary events are not retyped as
  47 commits; outside sampler/verifier reads are not retyped as adversary reads. -/
  48 def Located (x0 : Public) (es : List Cell) (r : Read) : Prop :=
  49   (∃ before after source a v, es = before ++ .outside source a v :: after ∧
  50     r = ⟨a,v,.outside before.length⟩) ∨
  51   (∃ before after x h c pre e post, es = before ++ .call x h c :: after ∧
  52     c.privateRun.events = pre ++ e :: post ∧
  53     r ∈ eventLedger x before.length pre.length e ∧
  54     r.origin = eventOrigin before.length pre.length e)
  55 
  56 /-- Inverse provenance on Round57's actual drive, not an assumed association. -/
  57 theorem first_location (x0 : Public) (es : List Cell) (a : Bytes) (r : Read)
  58     (first : FirstAt (drive x0 0 Provenance.empty es).ledger a r) : Located x0 es r := by
  59   obtain ⟨pre,post,eq,addr,fresh⟩ := first
  60   have mem : r ∈ (drive x0 0 Provenance.empty es).ledger := by rw [eq]; simp
  61   rcases drive_read_location x0 0 Provenance.empty es r mem with impossible | located
  62   · cases impossible
  63   obtain ⟨before,e,after,eq,hit⟩ := located
  64   cases e with
  65   | outside source a v =>
  66     left
  67     exact ⟨before,after,source,a,v,eq,by simpa [Cell.occurrence,Cell.publicInput,occurrenceLedger] using hit⟩
  68   | call x h c =>
  69     right
  70     obtain ⟨pre,e,post,events,atEvent⟩ := call_read_location x before.length 0 c.privateRun.events r
  71       (by simpa [Cell.occurrence,Cell.publicInput,occurrenceLedger] using hit)
  72     have origin : r.origin = eventOrigin before.length pre.length e := by
  73       obtain ⟨av,_,same⟩ := List.mem_map.mp atEvent
  74       simpa using congrArg Read.origin same.symm
  75     exact ⟨before,after,x,h,c,pre,e,post,eq,events,by simpa using atEvent,origin⟩
  76 
  77 #print axioms call_read_location
  78 #print axioms drive_read_location
  79 #print axioms first_location
  80 end AspisRR.Round59
  81 end
```

## AspisRR59MissingInterpretation.lean (complete source with line numbers)

```lean
   1 import AspisRR59AcceptedDefiners
   2 
   3 /-! Exact interpretation of the unchanged missing-label event. In particular
   4 its inventory ranges over every historical root of the same instance. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round59
   8 open FS AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace Round57 Round58
  14 attribute [local instance] Classical.propDecidable
  15 
  16 def KnownLabel (calls : List (Invocation SRun)) (id : CommitmentId) (label : State) : Prop :=
  17   ∃ k v l, k < calls.length ∧ calls[k]? = some v ∧ Round56.Visible v l ∧
  18     l.instanceId = id ∧ l.label = label
  19 
  20 /-- Exact same-instance label union at the actual full cut, including repeated
  21 roots/instances. No fixed-root absence is silently strengthened to this. -/
  22 theorem known_label_exact {O : Type} (H : Bytes → State) (T : Trace SRun O)
  23     (id : CommitmentId) (label : State) :
  24     KnownLabel (VisitTrace.run H T).2.2.2 id label ↔
  25       ∃ root, label ∈ labels (scan H T) (scan H T).length id root := by
  26   constructor
  27   · rintro ⟨k,v,l,bound,hit,visible,hi,lab⟩
  28     have available : Round56.Available (VisitTrace.run H T).2.2.2
  29         (VisitTrace.run H T).2.2.2.length id l.root l.position l.address label :=
  30       ⟨k,v,l,bound,hit,visible,hi,rfl,rfl,rfl,lab⟩
  31     obtain ⟨m,mem,_,_,labelEq⟩ :=
  32       (actual_available H T id l.root l.position l.address label).mpr available
  33     exact ⟨l.root,Finset.mem_image.mpr ⟨m,mem,labelEq⟩⟩
  34   · rintro ⟨root,mem⟩
  35     obtain ⟨l,inUnion,lab⟩ := Finset.mem_image.mp mem
  36     obtain ⟨k,v,m,bound,hit,visible,hi,_,_,_,labelEq⟩ :=
  37       (actual_available H T id root l.position l.address label).mp ⟨l,inUnion,rfl,rfl,lab⟩
  38     exact ⟨k,v,m,bound,hit,visible,hi,labelEq⟩
  39 
  40 /-- The exact semantic event on the SAME actual observation: authenticated
  41 owning read, supplied stored-proof label, and absence from ALL same-instance
  42 historical root unions. There is no additional operational/source hypothesis. -/
  43 theorem missing_on_actual (H : Bytes → State) (T : Trace SRun (Outcome × Bool))
  44     (v : Invocation SRun) (id : CommitmentId) (t : Tree) (root : State) :
  45     Round56.MissingAt (VisitTrace.run H T) v id t root ↔
  46       ∃ event l, Round56.LeafRead (VisitTrace.run H T) v event t l ∧
  47         l.instanceId = id ∧ l.root = root ∧
  48         Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label ∧
  49         ∀ historicalRoot, l.label ∉ labels (scan H T) (scan H T).length id historicalRoot := by
  50   change (∃ event l, Round56.LeafRead (VisitTrace.run H T) v event t l ∧
  51     l.instanceId = id ∧ l.root = root ∧
  52     Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label ∧
  53     ¬ KnownLabel (VisitTrace.run H T).2.2.2 id l.label) ↔ _
  54   simp only [known_label_exact,not_exists]
  55 
  56 #print axioms known_label_exact
  57 #print axioms missing_on_actual
  58 end AspisRR.Round59
  59 end
```

## AspisRR59OpeningSemantics.lean (complete source with line numbers)

```lean
   1 import AspisRR59SemanticDefiners
   2 
   3 /-! Operational interpretation of every authenticated leaf/path receipt.
   4 The original semantic events are not weakened to turn a residual into a charge. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round59
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace Round57 Round58 Round50
  14 open AspisR1 OraclePortStoredExperimentC4
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- First-read interpretation on exactly the same stream, cut and instance.
  18 The inventory and first-origin alternatives are independent; neither implies
  19 recovery in the final stored proof. This predicate is only a conclusion. -/
  20 def InterpretedOpening (x0 : Public) (es : List Cell) (cut m : Nat) (x : Public)
  21     (id : CommitmentId) (t : Tree) (root : State) (index : Nat)
  22     (address : Bytes) (inputs : List Bytes) : Prop :=
  23   let s := drive x0 0 Provenance.empty es
  24   (∃ j l r, l.instanceId = id ∧ l.root = root ∧ l.position = index ∧ l.address = address ∧
  25     (Receipt.mk m j t l).at (es.map Cell.occurrence) ∧ HistoricalSave es cut t l ∧
  26     (l ∈ historicalInformation es cut id t root ↔ l ∈ information es cut id root) ∧
  27     Provenance.first s.ledger address = some r ∧ FirstAt s.ledger address r ∧
  28     s.history.table address = some r.answer ∧ report s address = some r.origin ∧
  29     (LeafDefinition es r id ∨ (∃ other, other ≠ id ∧ LeafDefinition es r other) ∨
  30       OrdinaryDefinition es r ∨ OutsideDefinition es r) ∧
  31     ((∃ known ∈ information es cut id root, known.label = l.label) ∨ l.label ∉ labels es cut id root)) ∧
  32   ∀ level, level < 18 → ∃ q : NodeReceipt,
  33     q.call = m ∧ q.instanceId = id ∧ q.tree = t ∧ q.level = level ∧
  34     q.index = index / 2^(level+1) ∧ inputs[level]? = some (q.address x) ∧
  35     q.at (es.map Cell.occurrence) ∧
  36     ∃ r, Provenance.first s.ledger (q.address x) = some r ∧
  37       FirstAt s.ledger (q.address x) r ∧ s.history.table (q.address x) = some r.answer ∧
  38       report s (q.address x) = some r.origin ∧
  39       (LeafDefinition es r id ∨ (∃ other, other ≠ id ∧ LeafDefinition es r other) ∨
  40         OrdinaryDefinition es r ∨ NodeDefinition es r ∨ OutsideDefinition es r)
  41 
  42 /-- No new source contract. The provider/joint-law rows supply actual event
  43 and first-read transport. The opening alignment supplies the original receipt. -/
  44 theorem interpret_alignment (H : Bytes → State) (x0 : Public) (n c : Nat)
  45     (sample : Nat → Fin n → Program Bytes State Public)
  46     (runs : Public → History → Law SRun)
  47     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  48     (provider : ChronologicalProviderFixed n c code)
  49     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  50     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
  51     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  52     let es := scan H T
  53     ∀ k v, (VisitTrace.run H T).2.2.2[k]? = some v →
  54     ∀ id t root b index address inputs,
  55       Round55.OpeningAlignment H v.publicInput v.history v.call.privateRun k id t root b index address inputs →
  56     ∃ m, coordinate es k = some m ∧ ∀ cut, m < cut →
  57       InterpretedOpening x0 es cut m v.publicInput id t root index address inputs := by
  58   intro T es k v atCall id t root b index address inputs aligned
  59   obtain ⟨m,coord,leaves,nodes⟩ := operational_event_first H x0 n c sample runs code provider law nc pc adv D d k v atCall
  60   obtain ⟨m',before,after,coord',eq,len,count,embedded,events⟩ := invocation_embedding H T k v atCall
  61   have same : m' = m := Option.some.inj (coord'.symm.trans coord)
  62   have beforeLength : before.length = m := len.trans same
  63   have atCell : es[m]? = some (.call v.publicInput v.history v.call) := by
  64     simp only [es,eq,← beforeLength]; simp
  65   refine ⟨m,coord,?_⟩
  66   intro cut prior
  67   constructor
  68   · obtain ⟨j,l,fallback,pole,commit,origin,member,hi,hr,pos,addr,lab,event,received,owner⟩ := aligned.1
  69     obtain ⟨receipt,r,first,firstAt,table,reported⟩ := leaves j t l fallback pole commit origin event
  70     have casesFound := leaf_definer_cases x0 es l r (by simpa only [addr] using firstAt)
  71     refine ⟨j,l,r,hi,hr,pos,addr,receipt,
  72       ⟨m,v.publicInput,v.history,v.call,j,fallback,pole,commit,origin,prior,atCell,event⟩,
  73       commit_information es cut m v.publicInput v.history v.call id t root j l fallback pole commit origin prior atCell event,
  74       ?_,?_,?_,?_,?_,label_cases es cut id root l.label⟩
  75     · simpa only [addr] using first
  76     · simpa only [addr] using firstAt
  77     · simpa only [addr] using table
  78     · simpa only [addr] using reported
  79     · simpa only [hi] using casesFound
  80   · intro level bound
  81     obtain ⟨q,le,re,fallback,pole,commit,origin,_,_,idEq,treeEq,lev,idx,input,event,_,_⟩ := aligned.2 level bound
  82     obtain ⟨receipt,r,first,firstAt,table,reported⟩ := nodes q.event id t level
  83       (index / 2^(level+1)) le re q.left q.right fallback pole commit origin event
  84     let q' : NodeReceipt := ⟨m,q.event,id,t,level,index / 2^(level+1),q.left,q.right⟩
  85     refine ⟨q',rfl,rfl,rfl,rfl,rfl,input,receipt,r,first,firstAt,table,reported,?_⟩
  86     exact definer_cases x0 es id (q'.address v.publicInput) r firstAt
  87 
  88 #print axioms interpret_alignment
  89 end AspisRR.Round59
  90 end
```

## AspisRR59SemanticDefiners.lean (complete source with line numbers)

```lean
   1 import AspisRR59DefinerLocation
   2 
   3 /-! Semantic interpretation retains exact first-read witnesses and separates
   4 availability from recovery. No generic provenance case receives a probability
   5 charge. In particular, node definitions are not salted-leaf guesses. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round59
   9 open FS AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisRR.VisitTrace Round57 Round58
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- An actual owning leaf definition, not merely an origin annotation. -/
  18 def LeafDefinition (es : List Cell) (r : Read) (id : CommitmentId) : Prop :=
  19   ∃ before after x h c pre post t l v pole commit origin,
  20     es = before ++ .call x h c :: after ∧
  21     c.privateRun.events = pre ++ .commit t l v pole commit origin :: post ∧
  22     l.instanceId = id ∧ r.address = l.address ∧ r.answer = v ∧
  23     r.origin = .owned before.length pre.length ⟨id,t,l.position⟩
  24 
  25 def NodeDefinition (es : List Cell) (r : Read) : Prop :=
  26   ∃ before after x h c pre post id t level index le re left right v pole commit origin,
  27     es = before ++ .call x h c :: after ∧
  28     c.privateRun.events = pre ++ .buildNode id t level index le re left right v pole commit origin :: post ∧
  29     r.address = Fixed.nodeAddress left right ∧ r.answer = v ∧
  30     r.origin = .ownedNode before.length pre.length id t level index
  31 
  32 def OrdinaryDefinition (es : List Cell) (r : Read) : Prop :=
  33   ∃ before after x h c pre e post,
  34     es = before ++ .call x h c :: after ∧
  35     c.privateRun.events = pre ++ .ordinary e :: post ∧
  36     r ∈ eventLedger x before.length pre.length (.ordinary e) ∧
  37     r.origin = .ordinary before.length pre.length
  38 
  39 def OutsideDefinition (es : List Cell) (r : Read) : Prop :=
  40   ∃ before after source, es = before ++ .outside source r.address r.answer :: after ∧
  41     r.origin = .outside before.length
  42 
  43 /-- Exhaustive first-definer data interpretation. Same-instance different
  44 occurrences are in the FIRST arm, never the cross-instance arm. Ordinary,
  45 node and non-adversarial outside work are exposed rather than charged. -/
  46 theorem definer_cases (x0 : Public) (es : List Cell) (id : CommitmentId)
  47     (a : Bytes) (r : Read) (first : FirstAt (drive x0 0 Provenance.empty es).ledger a r) :
  48     LeafDefinition es r id ∨
  49     (∃ other, other ≠ id ∧ LeafDefinition es r other) ∨
  50     OrdinaryDefinition es r ∨ NodeDefinition es r ∨ OutsideDefinition es r := by
  51   rcases first_location x0 es a r first with outside | inside
  52   · obtain ⟨before,after,source,a,v,eq,same⟩ := outside
  53     subst r
  54     exact Or.inr (Or.inr (Or.inr (Or.inr ⟨before,after,source,eq,rfl⟩)))
  55   obtain ⟨before,after,x,h,c,pre,e,post,eq,events,mem,origin⟩ := inside
  56   cases e with
  57   | ordinary e =>
  58     exact Or.inr (Or.inr (Or.inl ⟨before,after,x,h,c,pre,e,post,eq,events,mem,origin⟩))
  59   | treeBuilt instanceId tree height rootEvent root =>
  60     simp [eventLedger,SEvent.erase] at mem
  61   | commit t l v pole commit o =>
  62     have readEq : r = ⟨l.address,v,.owned before.length pre.length ⟨l.instanceId,t,l.position⟩⟩ := by
  63       simpa [eventLedger,SEvent.erase,eventReads,eventOrigin,frameAddress,Leaf.address] using mem
  64     have defined : LeafDefinition es r l.instanceId := by
  65       refine ⟨before,after,x,h,c,pre,post,t,l,v,pole,commit,o,eq,events,rfl,?_,?_,?_⟩
  66       · exact congrArg Read.address readEq
  67       · exact congrArg Read.answer readEq
  68       · exact congrArg Read.origin readEq
  69     by_cases same : l.instanceId = id
  70     · exact Or.inl (same ▸ defined)
  71     · exact Or.inr (Or.inl ⟨l.instanceId,same,defined⟩)
  72   | buildNode instanceId tree level index le re left right v pole commit o =>
  73     have readEq : r = ⟨Fixed.nodeAddress left right,v,
  74         .ownedNode before.length pre.length instanceId tree level index⟩ := by
  75       simpa [eventLedger,SEvent.erase,eventReads,eventOrigin,frameAddress] using mem
  76     exact Or.inr (Or.inr (Or.inr (Or.inl
  77       ⟨before,after,x,h,c,pre,post,instanceId,tree,level,index,le,re,left,right,v,pole,commit,o,
  78         eq,events,congrArg Read.address readEq,congrArg Read.answer readEq,congrArg Read.origin readEq⟩)))
  79 
  80 /-- The grammars distinguish node INPUTS from salted-leaf INPUTS. This is
  81 byte separation, not output injectivity or a collision hypothesis. -/
  82 theorem leaf_not_node (l : Leaf) (left right : State) :
  83     l.address ≠ Fixed.nodeAddress left right := by
  84   intro eq
  85   have head := congrArg (fun a : Bytes => a[0]?) eq
  86   norm_num [Leaf.address,Fixed.saltedLeafAddress,Fixed.nodeAddress,AspisR1.BinMerkle32Leaf.leafInput] at head
  87 
  88 /-- A first node definer cannot define the leaf address, even if outputs
  89 coincide. This removes a generic provenance case without an outside charge. -/
  90 theorem leaf_definer_cases (x0 : Public) (es : List Cell) (l : Leaf) (r : Read)
  91     (first : FirstAt (drive x0 0 Provenance.empty es).ledger l.address r) :
  92     LeafDefinition es r l.instanceId ∨
  93     (∃ other, other ≠ l.instanceId ∧ LeafDefinition es r other) ∨
  94     OrdinaryDefinition es r ∨ OutsideDefinition es r := by
  95   rcases definer_cases x0 es l.instanceId l.address r first with same | cross | ordinary | node | outside
  96   · exact Or.inl same
  97   · exact Or.inr (Or.inl cross)
  98   · exact Or.inr (Or.inr (Or.inl ordinary))
  99   · obtain ⟨before,after,x,h,c,pre,post,id,t,level,index,le,re,left,right,v,pole,commit,o,
 100       eq,events,address,answer,origin⟩ := node
 101     obtain ⟨_,_,_,atAddress,_⟩ := first
 102     exact False.elim (leaf_not_node l left right (atAddress.symm.trans address))
 103   · exact Or.inr (Or.inr (Or.inr outside))
 104 
 105 /-- Literal same-instance different-call reuse is generic Reuse, with no
 106 cross-instance discrepancy. It cannot be renamed epsilonAlias. -/
 107 theorem same_instance_different_occurrence (k j k' j' : Nat) (id : CommitmentId)
 108     (t : Tree) (position : Nat) (different : k' ≠ k) :
 109     Provenance.Reuse (.owned k j ⟨id,t,position⟩) (.owned k' j' ⟨id,t,position⟩) ∧
 110     ¬ (id ≠ id) := by
 111   refine ⟨Or.inr (Or.inl ⟨k',j',⟨id,t,position⟩,rfl,?_⟩),by simp⟩
 112   intro eq
 113   cases eq
 114   exact different rfl
 115 
 116 /-- Exact historical-label alternative. It retains the observer leaf and cut;
 117 absence alone does not assert recovery in the final stored proof. -/
 118 theorem label_cases (es : List Cell) (cut : Nat) (id : CommitmentId)
 119     (root label : State) :
 120     (∃ l ∈ information es cut id root, l.label = label) ∨
 121       label ∉ labels es cut id root := by
 122   by_cases known : label ∈ labels es cut id root
 123   · exact Or.inl (Finset.mem_image.mp known)
 124   · exact Or.inr known
 125 
 126 /-- The missing-label event requires BOTH actual supplied-label recovery and
 127 absence of every same-instance visible label, regardless of historical root.
 128 This is the unchanged Round56 event, not a weakened replacement. -/
 129 theorem missing_exact (z : Round56.Observation) (v : Invocation SRun)
 130     (id : CommitmentId) (t : Tree) (root : State) :
 131     Round56.MissingAt z v id t root ↔
 132       ∃ event l, Round56.LeafRead z v event t l ∧ l.instanceId = id ∧ l.root = root ∧
 133       Round56.SuppliedLabel z.2.1.1.forgery.stored l.label ∧
 134       ¬ ∃ k w m, k < z.2.2.2.length ∧ z.2.2.2[k]? = some w ∧ Round56.Visible w m ∧
 135         m.instanceId = id ∧ m.label = l.label := Iff.rfl
 136 
 137 /-- Empty stored bytes supply NO 32-byte label. Hence absence from an
 138 information union cannot by itself discharge the recovery conjunct above. -/
 139 theorem no_empty_recovery (label : State) : ¬ Round56.SuppliedLabel [] label := by
 140   rintro ⟨offset,bound,_⟩
 141   simp only [List.length_nil] at bound
 142   omega
 143 
 144 #print axioms definer_cases
 145 #print axioms leaf_not_node
 146 #print axioms leaf_definer_cases
 147 #print axioms same_instance_different_occurrence
 148 #print axioms label_cases
 149 #print axioms missing_exact
 150 #print axioms no_empty_recovery
 151 end AspisRR.Round59
 152 end
```
