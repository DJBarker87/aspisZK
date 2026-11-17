# Round 58 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR58AcceptedInformation.lean (complete source with line numbers)

```lean
   1 import AspisRR58TypedAssociation
   2 
   3 /-! Obligation 3 composed with the unchanged accepted-build theorem. All
   4 historical information predicates below are conclusions on the actual stream,
   5 not additional honest-code or source hypotheses. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round58
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
  13 open AspisRR.Repaired AspisRR.Operational
  14 open PVSim.Round23 PVSim.Round23.Provenance
  15 open AspisRR.VisitTrace Round57 Round50
  16 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  17 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
  18 attribute [local instance] Classical.propDecidable
  19 
  20 /-- Inspectable conclusion predicate: actual authenticated leaf, typed union
  21 membership iff public information membership, and historical-kind case split.
  22 Node receipts keep their actual occurrence/instance/tree/level/index. -/
  23 def AssociatedOpening (H : Bytes → State) (es : List Cell) (cut m : Nat) (x : Public)
  24     (id : CommitmentId) (t : Tree) (root : State) (kind index : Nat)
  25     (address : Bytes) (inputs : List Bytes) : Prop :=
  26   (∃ j l, l.instanceId = id ∧ l.root = root ∧ l.position = index ∧
  27     l.address = address ∧ l.label = H address ∧ l.tag = tag kind ∧
  28     (Receipt.mk m j t l).at (es.map Cell.occurrence) ∧ HistoricalSave es cut t l ∧
  29     (l ∈ historicalInformation es cut id t root ↔ l ∈ information es cut id root) ∧
  30     ((t = slotTree kind ∧ l.tag = treeTag t) ∨ KindDifference es cut id t root kind)) ∧
  31   ∀ level, level < 18 → ∃ q : NodeReceipt,
  32     q.call = m ∧ q.instanceId = id ∧ q.tree = t ∧ q.level = level ∧
  33     q.index = index / 2^(level+1) ∧ inputs[level]? = some (q.address x) ∧
  34     q.at (es.map Cell.occurrence)
  35 
  36 /-- Local dependency of the operational composition: no visibility assumed.
  37 The tag is derived from the accepted leaf bytes, never from equal roots. -/
  38 theorem associated_opening (H : Bytes → State) (before after : List Cell)
  39     (x : Public) (h : History) (c : JointCall SRun) (cut k : Nat)
  40     (id : CommitmentId) (t : Tree) (root : State) (b : TreeBuild 18)
  41     (kind index : Nat) (bound : kind < 3) (address : Bytes) (inputs : List Bytes)
  42     (payload salt : Bytes) (bytesEq : address = BinMerkle32Leaf.leafInput (tag kind) payload salt)
  43     (prior : before.length < cut)
  44     (aligned : Round55.OpeningAlignment H x h c.privateRun k id t root b index address inputs) :
  45     AssociatedOpening H (before ++ .call x h c :: after) cut before.length x
  46       id t root kind index address inputs := by
  47   let es := before ++ Cell.call x h c :: after
  48   have atCall : es[before.length]? = some (.call x h c) := by simp [es]
  49   obtain ⟨leaf,nodes⟩ := opening_receipts H x h c.privateRun k before.length id t root b
  50     index address inputs aligned (before.map Cell.occurrence) (after.map Cell.occurrence)
  51     (by simp)
  52   constructor
  53   · obtain ⟨j,l,fallback,pole,commit,origin,member,hi,hr,pos,addr,lab,event,received,owner⟩ := aligned.1
  54     obtain ⟨le,re,split,len⟩ := eventAt_split c.privateRun j _ event
  55     have receipt : (Receipt.mk before.length j t l).at (es.map Cell.occurrence) := by
  56       refine ⟨before.map Cell.occurrence,after.map Cell.occurrence,c.privateRun,le,re,
  57         fallback,pole,commit,origin,?_,by simp,split,len⟩
  58       simp [es,Cell.occurrence]
  59     have tagEq : l.tag = tag kind := address_tag l (tag kind) payload salt (addr.trans bytesEq)
  60     have saved : HistoricalSave es cut t l :=
  61       ⟨before.length,x,h,c,j,fallback,pole,commit,origin,prior,atCall,event⟩
  62     refine ⟨j,l,hi,hr,pos,addr,lab,tagEq,?_,saved,?_,kind_association es cut id t root kind bound l hi hr tagEq saved⟩
  63     · simpa only [es,List.map_append,List.map_cons,Cell.occurrence] using receipt
  64     · exact commit_information es cut before.length x h c id t root j l fallback pole commit origin prior atCall event
  65   · intro level le
  66     obtain ⟨q,hc,hi,ht,hl,hidx,inp,receipt,received⟩ := nodes level le
  67     refine ⟨q,hc,hi,ht,hl,hidx,?_,?_⟩
  68     · exact inp
  69     · simpa only [es,List.map_append,List.map_cons,Cell.occurrence] using receipt
  70 
  71 /-- ONE operational result. Same accepted parse/challenges, all reused kinds,
  72 all 22 positions and all build nodes; union is at ANY completed-call cut after
  73 the selected build. No union-coverage implication or probability is claimed. -/
  74 theorem accepted_historical_information (H : Bytes → State) (iv : State) (n c Q : Nat)
  75     (sample : Nat → Fin n → Program Bytes State Public)
  76     (runs : Public → History → Law SRun)
  77     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  78     (honest : Round54.HonestCodeWellFormed2 code)
  79     (provider : ChronologicalProviderFixed n c code)
  80     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  81     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  82     (coins : HonestIdeal.Coins) :
  83     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  84     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  85     let es := scan H T
  86     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  87     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  88     ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
  89       AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
  90       (BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) ∨
  91       ∀ kind, kind < 3 → committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) →
  92         ∃ (v : Invocation SRun) (k m done : Nat) (id : CommitmentId) (t : Tree)
  93           (rootEvent : Nat) (b : TreeBuild 18),
  94           (VisitTrace.run H T).2.2.2[k]? = some v ∧ coordinate es k = some m ∧
  95           es[m]? = some (.call v.publicInput v.history v.call) ∧
  96           v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
  97           b.event = rootEvent ∧ b.root = committedRoot p kind ∧
  98           b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
  99           (∀ cut, m < cut →
 100             (∀ j l, (j,l) ∈ b.leaves → l.instanceId = id ∧ l.root = committedRoot p kind ∧
 101               HistoricalSave es cut t l ∧
 102               (l ∈ historicalInformation es cut id t (committedRoot p kind) ↔
 103                 l ∈ information es cut id (committedRoot p kind))) ∧
 104             (∀ node ∈ b.nodes m id t 0, node.call = m ∧ node.instanceId = id ∧ node.tree = t) ∧
 105             ∀ pos, pos < 22 → ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
 106               Round55.OpeningAlignment H v.publicInput v.history v.call.privateRun k id t
 107                 (committedRoot p kind) b (index q kind pos) (leaf p kind pos)
 108                 (inputTrace H ap (H (leaf p kind pos))) ∧
 109               AssociatedOpening H es cut m v.publicInput id t (committedRoot p kind) kind
 110                 (index q kind pos) (leaf p kind pos) (inputTrace H ap (H (leaf p kind pos))))) := by
 111   intro G T es budget accepted
 112   obtain ⟨p,q,parsed,result⟩ := Round55.accepted_build_alignment H iv n c Q sample runs code
 113     honest provider law nc pc adv D coins budget accepted
 114   refine ⟨p,q,parsed,?_⟩
 115   rcases result with collision | builds
 116   · exact Or.inl collision
 117   right
 118   intro kind bound reused
 119   obtain ⟨v,k,hit,done,id,t,rootEvent,b,marker,eventEq,rootEq,valid,paths⟩ := builds kind bound reused
 120   obtain ⟨m,before,after,coord,eq,len,_,embedded,events⟩ := invocation_embedding H T k v hit
 121   have atCall : es[m]? = some (.call v.publicInput v.history v.call) := by
 122     simp only [es,eq,← len]; simp
 123   refine ⟨v,k,m,done,id,t,rootEvent,b,hit,coord,atCall,marker,eventEq,rootEq,valid,?_⟩
 124   intro cut prior
 125   obtain ⟨leaves,nodes⟩ := build_information es cut m v.publicInput v.history v.call id t
 126     (committedRoot p kind) b 0 prior atCall valid
 127   refine ⟨leaves,nodes,?_⟩
 128   intro pos posBound
 129   obtain ⟨ap,_,_,aligned⟩ := paths pos posBound
 130   refine ⟨ap,aligned,?_⟩
 131   have byteEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos bound posBound).1
 132   have association := associated_opening H before after v.publicInput v.history v.call cut k
 133     id t (committedRoot p kind) b kind (index q kind pos) bound (leaf p kind pos)
 134     (inputTrace H ap (H (leaf p kind pos))) _ _ byteEq (by omega) aligned
 135   simpa only [es,eq,len] using association
 136 
 137 #print axioms associated_opening
 138 #print axioms accepted_historical_information
 139 end AspisRR.Round58
 140 end
```

## AspisRR58HistoricalCuts.lean (complete source with line numbers)

```lean
   1 import AspisRR58AcceptedInformation
   2 
   3 /-! Chronological cut and address/label projections of the same information
   4 union. Terminal verifier queries cannot enlarge honest-call information. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round58
   8 open FS AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  12 open AspisRR.VisitTrace Round57
  13 open AspisR1 OraclePortStoredExperimentC4
  14 attribute [local instance] Classical.propDecidable
  15 
  16 /-- A chronological cut excludes every later call, not only later reads. -/
  17 theorem information_prefix (before after : List Cell) (id : CommitmentId) (root : State) :
  18     information (before ++ after) before.length id root =
  19       information before before.length id root := by
  20   simp [information]
  21 
  22 /-- Repeated calls contribute a set union; no deduplication of occurrence
  23 coordinates or assumption of root/instance uniqueness is used. -/
  24 theorem information_append (a b : List Cell) (id : CommitmentId) (root : State) :
  25     information (a ++ b) (a ++ b).length id root =
  26       information a a.length id root ∪ information b b.length id root := by
  27   ext l
  28   simp only [information,List.take_length,List.flatMap_append,List.filter_append,
  29     List.mem_toFinset,List.mem_append,Finset.mem_union]
  30 
  31 theorem outside_information (source : VisitTrace.Origin) (log : List (Bytes × State))
  32     (id : CommitmentId) (root : State) :
  33     information (log.map (fun av => Cell.outside source av.1 av.2)) log.length id root = ∅ := by
  34   have taken : (log.map (fun av => Cell.outside source av.1 av.2)).take log.length =
  35       log.map (fun av => Cell.outside source av.1 av.2) := by
  36     have len : log.length = (log.map (fun av => Cell.outside source av.1 av.2)).length := by simp
  37     rw [len,List.take_length]
  38   simp only [information,taken,List.flatMap_map,Cell.visible]
  39   simp
  40 
  41 /-- The precise terminal historical cut is before verifier work. Full-trace
  42 and pre-verifier unions agree even though all verifier occurrences remain in
  43 Round57's ledger and query budget. No reads or cache hits are erased. -/
  44 theorem terminal_information (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
  45     (d : Decision) (G : Trace SRun Outcome) (id : CommitmentId) (root : State) :
  46     let es := scan H (VisitTrace.experiment D d G)
  47     information es es.length id root = information (scan H G) (scan H G).length id root ∧
  48     information es (scan H G).length id root = information (scan H G) (scan H G).length id root := by
  49   intro es
  50   let log := (eval H (AspisR33.HitMass.verifier D d (eval H (VisitTrace.erase G)).2.forgery)).1
  51   have split : es = scan H G ++ log.map (fun av => Cell.outside .verifier av.1 av.2) := by
  52     simp only [es,VisitTrace.experiment,scan_seq,scan_lift_outside H .verifier (by decide),scan]
  53     simp only [List.append_nil,log]
  54   constructor
  55   · rw [split,information_append]
  56     have none := outside_information .verifier log id root
  57     simp only [List.length_map,none,Finset.union_empty]
  58   · rw [split,information_prefix]
  59 
  60 /-- Labels AND addresses available on the fixed observers are exact images of
  61 full instance-owned records, rather than private hash-log addresses. -/
  62 def addresses (es : List Cell) (cut : Nat) (id : CommitmentId) (root : State) : Finset Bytes :=
  63   (information es cut id root).image Leaf.address
  64 
  65 def labels (es : List Cell) (cut : Nat) (id : CommitmentId) (root : State) : Finset State :=
  66   (information es cut id root).image Leaf.label
  67 
  68 theorem address_inventory (es : List Cell) (cut : Nat) (id : CommitmentId)
  69     (root : State) (address : Bytes) :
  70     address ∈ addresses es cut id root ↔ ∃ l,
  71       l.instanceId = id ∧ l.root = root ∧ l.address = address ∧
  72       ∃ m x h c, m < cut ∧ es[m]? = some (.call x h c) ∧ Round56.Visible ⟨x,h,c,[]⟩ l := by
  73   simp only [addresses,Finset.mem_image,information_exact]
  74   constructor
  75   · rintro ⟨l,⟨hi,hr,history⟩,addr⟩; exact ⟨l,hi,hr,addr,history⟩
  76   · rintro ⟨l,hi,hr,addr,history⟩; exact ⟨l,⟨hi,hr,history⟩,addr⟩
  77 
  78 theorem label_inventory (es : List Cell) (cut : Nat) (id : CommitmentId)
  79     (root : State) (label : State) :
  80     label ∈ labels es cut id root ↔ ∃ l,
  81       l.instanceId = id ∧ l.root = root ∧ l.label = label ∧
  82       ∃ m x h c, m < cut ∧ es[m]? = some (.call x h c) ∧ Round56.Visible ⟨x,h,c,[]⟩ l := by
  83   simp only [labels,Finset.mem_image,information_exact]
  84   constructor
  85   · rintro ⟨l,⟨hi,hr,history⟩,lab⟩; exact ⟨l,hi,hr,lab,history⟩
  86   · rintro ⟨l,hi,hr,lab,history⟩; exact ⟨l,⟨hi,hr,history⟩,lab⟩
  87 
  88 #print axioms information_prefix
  89 #print axioms information_append
  90 #print axioms outside_information
  91 #print axioms terminal_information
  92 #print axioms address_inventory
  93 #print axioms label_inventory
  94 end AspisRR.Round58
  95 end
```

## AspisRR58HistoricalInformation.lean (complete source with line numbers)

```lean
   1 import AspisRR57ReadCoordinates
   2 
   3 /-! Historical information on the actual occurrence stream. Private saves and
   4 public openings are separate inventories. No private build label is declared
   5 public merely because it was saved. All carriers are execution data. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round58
   9 open FS AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisRR.VisitTrace Round57
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- Exact fixed opening inventory, filtered by the fixed saved-label observer.
  18 The entire Leaf is retained: instance/root/position/tag/payload/salt/label. -/
  19 def visibleLeaves (x : Public) (h : History) (c : JointCall SRun) : List Leaf :=
  20   (c.privateRun.erase.events.filterMap fun e => match e with
  21     | .opening l => some l | _ => none).filter
  22       (fun l => l.saved ∈ Round47.trace x h c)
  23 
  24 theorem visible_exact (x : Public) (h : History) (c : JointCall SRun) (l : Leaf) :
  25     l ∈ visibleLeaves x h c ↔ Round56.Visible ⟨x,h,c,[]⟩ l := by
  26   have opened : .opening l ∈ c.privateRun.erase.events →
  27       l.address ∈ Round47.opened x h c := by
  28     intro mem
  29     change l.address ∈ PVSim.Round23.opened c.privateRun.erase.events
  30     simp only [PVSim.Round23.opened, List.mem_toFinset, List.mem_filterMap]
  31     exact ⟨.opening l,mem,rfl⟩
  32   have inventory : l ∈ (c.privateRun.erase.events.filterMap fun e => match e with
  33       | .opening q => some q | _ => none) ↔ .opening l ∈ c.privateRun.erase.events := by
  34     simp only [List.mem_filterMap]
  35     constructor
  36     · rintro ⟨e,mem,eq⟩
  37       cases e <;> simp_all
  38     · intro mem; exact ⟨.opening l,mem,rfl⟩
  39   simp only [visibleLeaves,List.mem_filter,decide_eq_true_eq,inventory,Round56.Visible]
  40   exact ⟨fun h => ⟨h.1,opened h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  41 
  42 def Cell.visible : Cell → List Leaf
  43   | .outside _ _ _ => []
  44   | .call x h c => visibleLeaves x h c
  45 
  46 /-- Whole completed-call cut in ALL-occurrence coordinates; outside reads
  47 advance the cut but contribute no public leaf. Repeated calls form a union. -/
  48 def information (es : List Cell) (cut : Nat) (id : CommitmentId) (root : State) : Finset Leaf :=
  49   (((es.take cut).flatMap Cell.visible).filter
  50     (fun l => l.instanceId = id ∧ l.root = root)).toFinset
  51 
  52 /-- Exact observer semantics at the chronological cut, in both directions. -/
  53 theorem information_exact (es : List Cell) (cut : Nat) (id : CommitmentId)
  54     (root : State) (l : Leaf) :
  55     l ∈ information es cut id root ↔
  56       l.instanceId = id ∧ l.root = root ∧
  57       ∃ m x h c, m < cut ∧ es[m]? = some (.call x h c) ∧
  58         Round56.Visible ⟨x,h,c,[]⟩ l := by
  59   simp only [information,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  60   constructor
  61   · rintro ⟨mem,metadata⟩
  62     obtain ⟨cell,inPrefix,visible⟩ := List.mem_flatMap.mp mem
  63     obtain ⟨m,hit⟩ := List.mem_iff_getElem?.mp inPrefix
  64     have bound : m < cut := by
  65       by_contra bad
  66       rw [List.getElem?_eq_none (by have := List.length_take_le cut es; omega)] at hit
  67       cases hit
  68     have atCell : es[m]? = some cell := by simpa [List.getElem?_take,bound] using hit
  69     cases cell with
  70     | outside source a v => cases visible
  71     | call x h c => exact ⟨metadata.1,metadata.2,m,x,h,c,bound,atCell,(visible_exact x h c l).mp visible⟩
  72   · rintro ⟨hi,hr,m,x,h,c,bound,hit,visible⟩
  73     refine ⟨List.mem_flatMap.mpr ⟨.call x h c,?_,(visible_exact x h c l).mpr visible⟩,hi,hr⟩
  74     apply List.mem_of_getElem? (i := m)
  75     simpa [List.getElem?_take,bound] using hit
  76 
  77 /-- Monotone history, with no uniqueness/freshness premise. -/
  78 theorem information_mono (es : List Cell) (a b : Nat) (le : a ≤ b)
  79     (id : CommitmentId) (root : State) :
  80     information es a id root ⊆ information es b id root := by
  81   intro l mem
  82   obtain ⟨hi,hr,m,x,h,c,prior,hit,vis⟩ := (information_exact es a id root l).mp mem
  83   exact (information_exact es b id root l).mpr ⟨hi,hr,m,x,h,c,lt_of_lt_of_le prior le,hit,vis⟩
  84 
  85 /-- The union does not conflate same-root distinct instances. -/
  86 theorem information_instance (es : List Cell) (cut : Nat) (a b : CommitmentId)
  87     (root : State) (different : a ≠ b) :
  88     Disjoint (information es cut a root) (information es cut b root) := by
  89   apply Finset.disjoint_left.mpr
  90   intro l ha hb
  91   exact different (((information_exact es cut a root l).mp ha).1.symm.trans
  92     ((information_exact es cut b root l).mp hb).1)
  93 
  94 /-- Full-cut occurrence inventory equals the original Round56 availability
  95 predicate on the SAME invocation list. No provider row is needed for syntax. -/
  96 theorem actual_available {O : Type} (H : Bytes → State) (T : Trace SRun O)
  97     (id : CommitmentId) (root : State) (position : Nat) (address : Bytes) (label : State) :
  98     (∃ l ∈ information (scan H T) (scan H T).length id root,
  99       l.position = position ∧ l.address = address ∧ l.label = label) ↔
 100     Round56.Available (VisitTrace.run H T).2.2.2 (VisitTrace.run H T).2.2.2.length
 101       id root position address label := by
 102   have visible_calls (es : List Cell) :
 103       es.flatMap Cell.visible = (calls es).flatMap (fun v => visibleLeaves v.1 v.2.1 v.2.2) := by
 104     induction es with
 105     | nil => rfl
 106     | cons e es ih => cases e <;> simp [Cell.visible,Round57.calls,ih]
 107   simp only [information,List.take_length,visible_calls,calls_scan,List.flatMap_map,
 108     List.mem_toFinset,List.mem_filter,decide_eq_true_eq,List.mem_flatMap]
 109   constructor
 110   · rintro ⟨l,⟨⟨v,mem,vis⟩,hi,hr⟩,pos,addr,lab⟩
 111     obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
 112     have bound : k < (VisitTrace.run H T).2.2.2.length := by
 113       by_contra bad
 114       rw [List.getElem?_eq_none (by omega)] at hit
 115       cases hit
 116     exact ⟨k,v,l,bound,hit,
 117       (visible_exact v.publicInput v.history v.call l).mp vis,hi,hr,pos,addr,lab⟩
 118   · rintro ⟨k,v,l,_,hit,vis,hi,hr,pos,addr,lab⟩
 119     exact ⟨l,⟨⟨v,List.mem_of_getElem? hit,(visible_exact v.publicInput v.history v.call l).mpr vis⟩,
 120       hi,hr⟩,pos,addr,lab⟩
 121 
 122 #print axioms visible_exact
 123 #print axioms information_exact
 124 #print axioms information_mono
 125 #print axioms information_instance
 126 #print axioms actual_available
 127 end AspisRR.Round58
 128 end
```

## AspisRR58TypedAssociation.lean (complete source with line numbers)

```lean
   1 import AspisRR58HistoricalInformation
   2 
   3 /-! Typed association retains the historical Tree annotation separately from
   4 the authenticated byte tag. Their disagreement is an explicit semantic event,
   5 not an assumed impossibility or an alias/collision probability charge. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round58
   9 open FS AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisRR.VisitTrace Round57
  15 open AspisR1 OraclePortCompactDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
  16 attribute [local instance] Classical.propDecidable
  17 
  18 /-- A private historical save, at an actual owning commit, retaining kind.
  19 No public visibility, hash validity or first-definer assertion is hidden here. -/
  20 def HistoricalSave (es : List Cell) (cut : Nat) (t : Tree) (l : Leaf) : Prop :=
  21   ∃ m x h c j fallback pole commit origin,
  22     m < cut ∧ es[m]? = some (.call x h c) ∧
  23     c.privateRun.eventAt j = some (.commit t l fallback pole commit origin)
  24 
  25 /-- The typed part of the exact public union. The full information union is
  26 kept separately: an unassociated observer leaf is never silently dropped. -/
  27 def historicalInformation (es : List Cell) (cut : Nat) (id : CommitmentId)
  28     (t : Tree) (root : State) : Finset Leaf :=
  29   (information es cut id root).filter (HistoricalSave es cut t)
  30 
  31 theorem historical_exact (es : List Cell) (cut : Nat) (id : CommitmentId)
  32     (t : Tree) (root : State) (l : Leaf) :
  33     l ∈ historicalInformation es cut id t root ↔
  34       l ∈ information es cut id root ∧ HistoricalSave es cut t l := by
  35   simp only [historicalInformation,Finset.mem_filter]
  36 
  37 /-- An authenticated commit's visibility is EXACTLY membership of the full
  38 public union; the historical kind is supplied by its actual typed event. -/
  39 theorem commit_information (es : List Cell) (cut m : Nat) (x : Public)
  40     (h : History) (c : JointCall SRun) (id : CommitmentId) (t : Tree) (root : State)
  41     (j : Nat) (l : Leaf) (fallback : State) (pole commit : Bool)
  42     (origin : State × List Bytes) (prior : m < cut)
  43     (atCall : es[m]? = some (.call x h c))
  44     (atEvent : c.privateRun.eventAt j = some (.commit t l fallback pole commit origin)) :
  45     (l ∈ historicalInformation es cut id t root ↔ l ∈ information es cut id root) := by
  46   rw [historical_exact]
  47   exact and_iff_left ⟨m,x,h,c,j,fallback,pole,commit,origin,prior,atCall,atEvent⟩
  48 
  49 /-- Full observer inventory is split, without imposing a new code contract.
  50 Unassociated leaves remain explicit; later obligations may not assume them away. -/
  51 def Unassociated (es : List Cell) (cut : Nat) (id : CommitmentId) (root : State) : Prop :=
  52   ∃ l ∈ information es cut id root, ∀ t, ¬ HistoricalSave es cut t l
  53 
  54 theorem information_association (es : List Cell) (cut : Nat) (id : CommitmentId)
  55     (root : State) (l : Leaf) (mem : l ∈ information es cut id root) :
  56     (∃ t, l ∈ historicalInformation es cut id t root) ∨ Unassociated es cut id root := by
  57   by_cases saved : ∃ t, HistoricalSave es cut t l
  58   · obtain ⟨t,hit⟩ := saved
  59     exact Or.inl ⟨t,(historical_exact es cut id t root l).mpr ⟨mem,hit⟩⟩
  60   · exact Or.inr ⟨l,mem,fun t hit => saved ⟨t,hit⟩⟩
  61 
  62 def slotTree (kind : Nat) : Tree := if kind = 0 then .C1 else if kind = 1 then .C2 else .folded
  63 
  64 def treeTag : Tree → Fin 256
  65   | .C1 => tag 0 | .C2 => tag 1 | .folded => tag 2
  66 
  67 theorem slot_tag (kind : Nat) (bound : kind < 3) : treeTag (slotTree kind) = tag kind := by
  68   interval_cases kind <;> rfl
  69 
  70 /-- Byte-level equality does authenticate the literal tag field. It does NOT
  71 identify the historical instance or structured Tree annotation. -/
  72 theorem address_tag (l : Leaf) (tag : Fin 256) (payload salt : Bytes)
  73     (same : l.address = BinMerkle32Leaf.leafInput tag payload salt) : l.tag = tag := by
  74   have header := congrArg (fun a : Bytes => a[1]?) same
  75   simpa [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput] using header
  76 
  77 /-- Actual typed historical/accepted-kind difference at this cut. This event
  78 has a real owning commit and authenticated tag; no root-only inference. -/
  79 def KindDifference (es : List Cell) (cut : Nat) (id : CommitmentId)
  80     (t : Tree) (root : State) (kind : Nat) : Prop :=
  81   t ≠ slotTree kind ∧ ∃ l, l.instanceId = id ∧ l.root = root ∧
  82     l.tag = tag kind ∧ HistoricalSave es cut t l
  83 
  84 /-- A correctly associated kind has its byte tag; otherwise the exact typed
  85 historical difference is exposed in the semantic event. No new hypothesis. -/
  86 theorem kind_association (es : List Cell) (cut : Nat) (id : CommitmentId)
  87     (t : Tree) (root : State) (kind : Nat) (bound : kind < 3) (l : Leaf)
  88     (instanceEq : l.instanceId = id) (rootEq : l.root = root)
  89     (tagEq : l.tag = tag kind) (saved : HistoricalSave es cut t l) :
  90     (t = slotTree kind ∧ l.tag = treeTag t) ∨ KindDifference es cut id t root kind := by
  91   by_cases eq : t = slotTree kind
  92   · exact Or.inl ⟨eq,by rw [eq,slot_tag kind bound]; exact tagEq⟩
  93   · exact Or.inr ⟨eq,l,instanceEq,rootEq,tagEq,saved⟩
  94 
  95 /-- Complete build leaves inherit their exact historical kind and instance;
  96 being in a valid private build still does not establish public membership. -/
  97 theorem build_information (es : List Cell) (cut m : Nat) (x : Public)
  98     (h : History) (c : JointCall SRun) (id : CommitmentId) (t : Tree) (root : State)
  99     {height : Nat} (b : Round50.TreeBuild height) (i : Nat)
 100     (prior : m < cut) (atCall : es[m]? = some (.call x h c))
 101     (valid : b.valid x h c.privateRun id t root i) :
 102     (∀ j l, (j,l) ∈ b.leaves → l.instanceId = id ∧ l.root = root ∧
 103       HistoricalSave es cut t l ∧
 104       (l ∈ historicalInformation es cut id t root ↔ l ∈ information es cut id root)) ∧
 105     (∀ q ∈ b.nodes m id t i, q.call = m ∧ q.instanceId = id ∧ q.tree = t) := by
 106   constructor
 107   · intro j l member
 108     obtain ⟨hi,hr,fallback,pole,commit,origin,event,_⟩ :=
 109       Round50.covered_leaf_receipt x h c.privateRun id t root b i j l valid member
 110     exact ⟨hi,hr,⟨m,x,h,c,j,fallback,pole,commit,origin,prior,atCall,event⟩,
 111       commit_information es cut m x h c id t root j l fallback pole commit origin prior atCall event⟩
 112   · intro q member
 113     exact Round55.nodes_metadata b m id t i q member
 114 
 115 #print axioms historical_exact
 116 #print axioms commit_information
 117 #print axioms information_association
 118 #print axioms slot_tag
 119 #print axioms address_tag
 120 #print axioms kind_association
 121 #print axioms build_information
 122 end AspisRR.Round58
 123 end
```
