# Round 55 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR55AcceptedAlignment.lean (complete source with line numbers)

```lean
   1 import AspisRR55Positions
   2 
   3 /-! Actual accepted openings of every reused root align with its completed
   4 historical build. All witnesses are derived; no caller supplies dimensions. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round55
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
  12 open AspisV8R19.UniformStateFirstHit
  13 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  15 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  16 open OraclePortAllSelectedRecoveryC6
  17 open AspisRR.Operational VisitTrace Round50 Round51
  18 attribute [local instance] Classical.propDecidable
  19 
  20 theorem nodes_metadata {n : Nat} (b : TreeBuild n) (k : Nat)
  21     (id : CommitmentId) (t : Tree) (i : Nat) (q : NodeReceipt)
  22     (member : q ∈ b.nodes k id t i) :
  23     q.call = k ∧ q.instanceId = id ∧ q.tree = t := by
  24   induction b generalizing i with
  25   | leaf => cases member
  26   | node j a b v ia ib =>
  27     rcases List.mem_cons.mp member with eq | mem
  28     · subst q; exact ⟨rfl,rfl,rfl⟩
  29     · rcases List.mem_append.mp mem with mem | mem
  30       · exact ia (2*i) mem
  31       · exact ib (2*i+1) mem
  32 
  33 /-- Explicit conclusion about the owning reads, not their first definers.
  34 Every path input at level d is the read of an owned node with index i/2^(d+1).
  35 Leaf labels and received node values are genuine H values in the actual log. -/
  36 def OpeningAlignment (H : Bytes → State) (x : Public) (h : History) (r : SRun)
  37     (k : Nat) (id : CommitmentId) (t : Tree) (root : State) (b : TreeBuild 18)
  38     (index : Nat) (address : Bytes) (inputs : List Bytes) : Prop :=
  39   (∃ j l fallback pole commit origin,
  40     (j,l) ∈ b.leaves ∧ l.instanceId = id ∧ l.root = root ∧ l.position = index ∧
  41     l.address = address ∧ l.label = H address ∧
  42     r.eventAt j = some (.commit t l fallback pole commit origin) ∧
  43     receivedAt x h r j address fallback = H address ∧
  44     eventOrigin k j (.commit t l fallback pole commit origin) = .owned k j ⟨id,t,index⟩) ∧
  45   ∀ level, level < 18 → ∃ q : NodeReceipt, ∃ le re fallback pole commit origin,
  46     q ∈ b.nodes k id t 0 ∧ q.call = k ∧ q.instanceId = id ∧ q.tree = t ∧
  47     q.level = level ∧ q.index = index / 2^(level+1) ∧
  48     inputs[level]? = some (q.address x) ∧
  49     r.eventAt q.event = some (.buildNode id t level (index / 2^(level+1))
  50       le re q.left q.right fallback pole commit origin) ∧
  51     receivedAt x h r q.event (q.address x) fallback = H (q.address x) ∧
  52     q.owner = .ownedNode k q.event id t level (index / 2^(level+1))
  53 
  54 theorem opening_alignment (H : Bytes → State) (x : Public) (h : History) (r : SRun)
  55     (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
  56     (k : Nat) (id : CommitmentId) (t : Tree) (root : State) (b : TreeBuild 18)
  57     (valid : b.valid x h r id t root 0) (index : Nat) (bound : index < 2^18)
  58     (address : Bytes) (inputs : List Bytes)
  59     (route : BuildRoute b (BinMultiproof.slots 18 index) address inputs) :
  60     OpeningAlignment H x h r k id t root b index address inputs := by
  61   obtain ⟨_,_,⟨j,l,member,pos,addr⟩,nodes⟩ := route_positions x h r k id t root b 0 route valid
  62   rw [position_index 18 index bound] at pos
  63   obtain ⟨instanceEq,rootEq,fallback,pole,commit,origin,event,received⟩ :=
  64     covered_leaf_receipt x h r id t root b 0 j l valid member
  65   have logged := commit_logged x h r j t l fallback pole commit origin event
  66   rw [received] at logged
  67   have label : l.label = H address := by simpa only [addr] using consistent _ logged
  68   refine ⟨⟨j,l,fallback,pole,commit,origin,member,instanceEq,rootEq,pos,addr,label,event,?_,?_⟩,?_⟩
  69   · simpa only [addr,label] using received
  70   · simp only [eventOrigin,instanceEq,pos]
  71   · intro level levelBound
  72     obtain ⟨q,mem,lev,idx,read⟩ := nodes level (by simpa only [BinMultiproof.slots_length] using levelBound)
  73     rw [position_drop 18 index (level+1) bound] at idx
  74     obtain ⟨callEq,idEq,treeEq⟩ := nodes_metadata b k id t 0 q mem
  75     obtain ⟨_,le,re,fallback,pole,commit,origin,event⟩ :=
  76       covered_node_event x h r k id t root b 0 q valid mem
  77     have logged := node_logged x h r q.event q.instanceId q.tree q.level q.index
  78       le re q.left q.right fallback pole commit origin event
  79     have answer : receivedAt x h r q.event (q.address x) fallback = H (q.address x) :=
  80       consistent _ logged
  81     refine ⟨q,le,re,fallback,pole,commit,origin,mem,callEq,idEq,treeEq,lev,idx,read,?_,answer,?_⟩
  82     · simpa only [idEq,treeEq,lev,idx] using event
  83     · simp only [NodeReceipt.owner,callEq,idEq,treeEq,lev,idx]
  84 
  85 /-- The delivered operational statement. Every reused root has one actual
  86 completed build; outside the existing collision event its height is 18 and
  87 ALL 22 checked leaf/path positions have exact owning build receipts. No
  88 missing-label alternative is needed for this complete recorded-build predicate. -/
  89 theorem accepted_build_alignment (H : Bytes → State) (iv : State) (n c Q : Nat)
  90     (sample : Nat → Fin n → Program Bytes State Public)
  91     (runs : Public → History → Law SRun)
  92     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  93     (honest : Round54.HonestCodeWellFormed2 code)
  94     (provider : ChronologicalProviderFixed n c code)
  95     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  96     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  97     (coins : HonestIdeal.Coins) :
  98     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  99     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
 100     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
 101     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
 102     ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
 103       AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
 104       (BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) ∨
 105       ∀ kind, kind < 3 → committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) →
 106         ∃ (v : Invocation SRun) (k : Nat), (VisitTrace.run H T).2.2.2[k]? = some v ∧
 107         ∃ done id t rootEvent, ∃ b : TreeBuild 18,
 108           v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
 109           b.event = rootEvent ∧ b.root = committedRoot p kind ∧
 110           b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
 111           ∀ pos, pos < 22 → ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
 112             foldPath H ap (H (leaf p kind pos)) = committedRoot p kind ∧
 113             RecordedInputs H (eval H (VisitTrace.erase T)).1
 114               (BinMerkle32Leaf.fullTrace H ap (leaf p kind pos)) ∧
 115             OpeningAlignment H v.publicInput v.history v.call.privateRun k id t
 116               (committedRoot p kind) b (index q kind pos) (leaf p kind pos)
 117               (inputTrace H ap (H (leaf p kind pos)))) := by
 118   intro G T budget accepted
 119   have projection : VisitTrace.erase T =
 120       AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G) :=
 121     VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
 122   have accept : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33
 123       (VisitTrace.erase G))).2.2 = true := by rw [← projection]; exact accepted.1
 124   obtain ⟨p,q,parsed,paths⟩ := accepted_paths D (VisitTrace.erase G) H accept
 125   refine ⟨p,q,parsed,?_⟩
 126   by_cases collision : BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))
 127   · exact Or.inl collision
 128   right
 129   intro kind kindBound reused
 130   obtain ⟨v,invoked,reader,_⟩ := Round54.operational_root_reads H n c Q sample runs code
 131     honest provider law nc pc adv D AspisR33.dV_aspisR33 budget _ reused
 132   obtain ⟨k,atCall⟩ := List.mem_iff_getElem?.mp invoked
 133   have good : WellFormedVisits H T := by
 134     apply wellformed_seq H _ _ (wellformed_game H sample code honest.1 nc pc adv
 135       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
 136     apply wellformed_lift
 137     trivial
 138   have wf := (wellformed_member H T good v invoked).2
 139   obtain ⟨done,id,t,height,rootEvent,marker,_⟩ := reader
 140   obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
 141   have included := operational_shared_log H n c sample runs code provider law nc pc adv
 142     D AspisR33.dV_aspisR33 v invoked
 143   have consistent : ∀ z ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun,
 144       z.2 = H z.1 := fun z mem => FS.eval_consistent H _ z (included.subset mem)
 145   have align (pos : Nat) (posBound : pos < 22) :
 146       ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
 147         foldPath H ap (H (leaf p kind pos)) = committedRoot p kind ∧
 148         RecordedInputs H (eval H (VisitTrace.erase T)).1
 149           (BinMerkle32Leaf.fullTrace H ap (leaf p kind pos)) ∧
 150         BuildRoute b (BinMultiproof.slots 18 (index q kind pos)) (leaf p kind pos)
 151           (inputTrace H ap (H (leaf p kind pos))) := by
 152     obtain ⟨ap,root,reads⟩ := paths kind kindBound pos posBound
 153     rw [← projection] at reads
 154     have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos kindBound posBound).1
 155     have route := build_alignment iv Q H (eval H (VisitTrace.erase T)) (FS.eval_consistent H _)
 156       (budget H) v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
 157       b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) ap
 158       (by rw [← leafEq]; exact reads) (by rw [← leafEq]; exact root.trans rootEq.symm)
 159     rw [← leafEq] at route
 160     rcases route with route | bad
 161     · exact ⟨ap,root,reads,route⟩
 162     · exact False.elim (collision bad)
 163   obtain ⟨ap0,_,_,route0⟩ := align 0 (by omega)
 164   have heightEq : height = 18 := by
 165     simpa only [BinMultiproof.slots_length] using
 166       (route_positions v.publicInput v.history v.call.privateRun k id t _ b 0 route0 valid).1
 167   subst height
 168   refine ⟨v,k,atCall,done,id,t,rootEvent,b,marker,eventEq,rootEq,valid,?_⟩
 169   intro pos posBound
 170   obtain ⟨ap,root,reads,route⟩ := align pos posBound
 171   refine ⟨ap,root,reads,opening_alignment H v.publicInput v.history v.call.privateRun
 172     consistent k id t _ b valid (index q kind pos) ?_ _ _ route⟩
 173   have bound := (q ⟨pos%22,Nat.mod_lt _ (by omega)⟩).isLt
 174   change (if kind = 2 then (q ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val / 4
 175     else (q ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
 176   split <;> omega
 177 
 178 #print axioms nodes_metadata
 179 #print axioms opening_alignment
 180 #print axioms accepted_build_alignment
 181 end AspisRR.Round55
 182 end
```

## AspisRR55BuildAlignment.lean (complete source with line numbers)

```lean
   1 import AspisRR54RootsBuilt
   2 
   3 /-! Accepted-path/build alignment, for arbitrary completed heights. Model only.
   4 Routes are derived conclusions, never an honest-code precondition. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round55
   8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9 open AspisV8R19.MemoizedProgramLaw
  10 open FS FS2 AspisV8PairedCommitment
  11 open AspisV8R19.UniformStateFirstHit
  12 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
  13 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisR1 BinMerkle32Path
  15 open Round50 Round51
  16 open AspisRefine.HonestMerkleTree (appendPath fold_append)
  17 attribute [local instance] Classical.propDecidable
  18 
  19 /-- A route through the actual owned build. Slots and inputs are low-to-high.
  20 The constructors retain the actual event pointers and both child values. -/
  21 inductive BuildRoute : {n : Nat} → TreeBuild n → List (Fin 2) → Bytes → List Bytes → Prop
  22   | leaf (j : Nat) (l : Leaf) : BuildRoute (.leaf j l) [] l.address []
  23   | left {n : Nat} {j : Nat} {a b : TreeBuild n} {v : State}
  24       {ss : List (Fin 2)} {address : Bytes} {inputs : List Bytes}
  25       (child : BuildRoute a ss address inputs) :
  26       BuildRoute (.node j a b v) (ss++[0]) address
  27         (inputs++[Fixed.nodeAddress a.root b.root])
  28   | right {n : Nat} {j : Nat} {a b : TreeBuild n} {v : State}
  29       {ss : List (Fin 2)} {address : Bytes} {inputs : List Bytes}
  30       (child : BuildRoute b ss address inputs) :
  31       BuildRoute (.node j a b v) (ss++[1]) address
  32         (inputs++[Fixed.nodeAddress a.root b.root])
  33 
  34 /-- Split a checked path at its root-side node, retaining the exact inputs. -/
  35 theorem path_unsnoc {ss : List (Fin 2)} {s : Fin 2} (p : Path (ss++[s])) :
  36     ∃ stem : Path ss, ∃ siblings : Children,
  37       p = appendPath stem (.cons siblings .nil) := by
  38   induction ss with
  39   | nil =>
  40     cases p with
  41     | cons siblings tail =>
  42       cases tail
  43       exact ⟨.nil,siblings,rfl⟩
  44   | cons t ts ih =>
  45     cases p with
  46     | cons siblings tail =>
  47       obtain ⟨stem,last,eq⟩ := ih tail
  48       exact ⟨.cons siblings stem,last,by rw [eq]; rfl⟩
  49 
  50 /-- Every nonempty slot list has a root-side last slot. -/
  51 theorem slots_cases (ss : List (Fin 2)) :
  52     ss = [] ∨ ∃ ts s, ss = ts++[s] := by
  53   induction ss with
  54   | nil => exact Or.inl rfl
  55   | cons s ss ih =>
  56     right
  57     rcases ih with eq | ⟨ts,t,eq⟩
  58     · subst ss; exact ⟨[],s,rfl⟩
  59     · exact ⟨s::ts,t,by rw [eq]; rfl⟩
  60 
  61 /-- Root-down authentication simultaneously selects the historical route and
  62 forces its height. Leaf/node domain separation handles unequal heights; no
  63 production-height or position-equality premise is supplied. -/
  64 theorem build_alignment {O : Type} (iv : State) (Q : Nat)
  65     (H : Bytes → State) (view : View Bytes State O)
  66     (consistent : ∀ q ∈ view.1, q.2 = H q.1)
  67     (budget : firstReads emptyTable view.1 ≤ Q)
  68     (x : Public) (h : History) (r : SRun)
  69     (included : (Round49.sharedLog x h r).Sublist view.1)
  70     (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
  71     (b : TreeBuild n) (i : Nat) (valid : b.valid x h r id t root i)
  72     (tag : Fin 256) (packed salt : Bytes) {ss : List (Fin 2)} (p : Path ss)
  73     (recorded : RecordedInputs H view.1
  74       (BinMerkle32Leaf.fullTrace H p (BinMerkle32Leaf.leafInput tag packed salt)))
  75     (same : foldPath H p (H (BinMerkle32Leaf.leafInput tag packed salt)) = b.root) :
  76     BuildRoute b ss (BinMerkle32Leaf.leafInput tag packed salt)
  77       (inputTrace H p (H (BinMerkle32Leaf.leafInput tag packed salt))) ∨
  78       BinCombinedMerkleCollision.Coll iv Q view := by
  79   by_cases collision : BinCombinedMerkleCollision.Coll iv Q view
  80   · exact Or.inr collision
  81   left
  82   have inject (a c : Bytes) (ha : (a,H a) ∈ view.1) (hc : (c,H c) ∈ view.1)
  83       (eq : H a = H c) : a = c := by
  84     rcases recorded_equal_or_collision iv Q H view consistent budget a c ha hc eq with eq | bad
  85     · exact eq
  86     · exact False.elim (collision bad)
  87   induction b generalizing ss i with
  88   | leaf j l =>
  89     obtain ⟨_,_,_,fallback,pole,commit,origin,event,received⟩ := valid
  90     have logged := included.subset (commit_logged x h r j t l fallback pole commit origin event)
  91     rw [received] at logged
  92     have label : l.label = H l.address := consistent _ logged
  93     have leafRead : (l.address,H l.address) ∈ view.1 := by simpa only [label] using logged
  94     rcases slots_cases ss with eq | ⟨ts,s,eq⟩
  95     · subst ss
  96       cases p
  97       have addressEq := inject _ _ (recorded _ List.mem_cons_self) leafRead (same.trans label)
  98       simpa only [inputTrace,addressEq] using BuildRoute.leaf j l
  99     · subst ss
 100       obtain ⟨stem,siblings,eq⟩ := path_unsnoc p
 101       subst p
 102       have reads := recorded
 103       simp only [BinMerkle32Leaf.fullTrace,trace_append,inputTrace,List.append_nil] at reads
 104       have topRead : (nodeInput (fillChild s siblings (foldPath H stem
 105           (H (BinMerkle32Leaf.leafInput tag packed salt)))),
 106           H (nodeInput (fillChild s siblings (foldPath H stem
 107           (H (BinMerkle32Leaf.leafInput tag packed salt)))))) ∈ view.1 :=
 108         reads _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp)))
 109       have topEq := inject _ _ topRead leafRead (by
 110         simpa only [fold_append,foldPath] using same.trans label)
 111       have heads := congrArg List.head? topEq
 112       rw [PVSim.Round23.leaf_exact] at heads
 113       norm_num [nodeInput] at heads
 114   | @node n j a b value ia ib =>
 115     obtain ⟨fallback,pole,commit,origin,event,received⟩ := valid.2.2.1
 116     have logged := included.subset (node_logged x h r j id t n i a.event b.event
 117       a.root b.root fallback pole commit origin event)
 118     rw [received] at logged
 119     have valueEq : value = H (Fixed.nodeAddress a.root b.root) := consistent _ logged
 120     have nodeRead : (Fixed.nodeAddress a.root b.root,H (Fixed.nodeAddress a.root b.root)) ∈ view.1 := by
 121       simpa only [valueEq] using logged
 122     rcases slots_cases ss with eq | ⟨ts,s,eq⟩
 123     · subst ss
 124       cases p
 125       have addressEq := inject _ _ (recorded _ List.mem_cons_self) nodeRead (same.trans valueEq)
 126       have heads := congrArg List.head? addressEq
 127       norm_num [BinMerkle32Leaf.leafInput,Fixed.nodeAddress] at heads
 128     · subst ss
 129       obtain ⟨stem,siblings,eq⟩ := path_unsnoc p
 130       subst p
 131       have reads := recorded
 132       simp only [BinMerkle32Leaf.fullTrace,trace_append,inputTrace,List.append_nil] at reads
 133       have topRead : (nodeInput (fillChild s siblings (foldPath H stem
 134           (H (BinMerkle32Leaf.leafInput tag packed salt)))),
 135           H (nodeInput (fillChild s siblings (foldPath H stem
 136           (H (BinMerkle32Leaf.leafInput tag packed salt)))))) ∈ view.1 :=
 137         reads _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp)))
 138       have topEq := inject _ _ topRead nodeRead (by
 139         simpa only [fold_append,foldPath] using same.trans valueEq)
 140       have childEq := congrFun (nodeInput_injective (topEq.trans (node_address a.root b.root).symm)) s
 141       have stemReads : RecordedInputs H view.1 (BinMerkle32Leaf.fullTrace H stem
 142           (BinMerkle32Leaf.leafInput tag packed salt)) := by
 143         intro q hq
 144         rcases List.mem_cons.mp hq with eq | mem
 145         · subst q; exact recorded _ List.mem_cons_self
 146         · exact reads _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
 147       have traceEq : inputTrace H (appendPath stem (.cons (slot := s) siblings .nil))
 148           (H (BinMerkle32Leaf.leafInput tag packed salt)) =
 149           inputTrace H stem (H (BinMerkle32Leaf.leafInput tag packed salt)) ++
 150             [Fixed.nodeAddress a.root b.root] := by
 151         simp only [trace_append,inputTrace,topEq]
 152       have split : s = 0 ∨ s = 1 := by fin_cases s <;> simp
 153       rcases split with eq | eq
 154       · subst s
 155         have childRoot : foldPath H stem (H (BinMerkle32Leaf.leafInput tag packed salt)) = a.root := by
 156           simpa [fillChild] using childEq
 157         rw [traceEq]
 158         exact BuildRoute.left (ia (2*i) valid.2.2.2.1 stem stemReads childRoot)
 159       · subst s
 160         have childRoot : foldPath H stem (H (BinMerkle32Leaf.leafInput tag packed salt)) = b.root := by
 161           simpa [fillChild] using childEq
 162         rw [traceEq]
 163         exact BuildRoute.right (ib (2*i+1) valid.2.2.2.2 stem stemReads childRoot)
 164 
 165 #print axioms path_unsnoc
 166 #print axioms slots_cases
 167 #print axioms build_alignment
 168 end AspisRR.Round55
 169 end
```

## AspisRR55Positions.lean (complete source with line numbers)

```lean
   1 import AspisRR55BuildAlignment
   2 
   3 /-! Explicit level/index receipts for the derived build route. -/
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Round55
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw
   9 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  10 open AspisR1 BinMerkle32Path
  11 open Round50 Round51
  12 
  13 /-- Read every level of the authenticated route at the exact owned index.
  14 The level convention is buildNode's CHILD height, so the parent of a leaf is 0. -/
  15 theorem route_positions (x : Public) (h : History) (r : SRun)
  16     (k : Nat) (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
  17     (b : TreeBuild n) (i : Nat) {ss : List (Fin 2)} {address : Bytes} {inputs : List Bytes}
  18     (route : BuildRoute b ss address inputs) (valid : b.valid x h r id t root i) :
  19     n = ss.length ∧ inputs.length = ss.length ∧
  20     (∃ j l, (j,l) ∈ b.leaves ∧ l.position = position ss i ∧ l.address = address) ∧
  21     ∀ level, level < ss.length → ∃ q : NodeReceipt,
  22       q ∈ b.nodes k id t i ∧ q.level = level ∧
  23       q.index = position (ss.drop (level+1)) i ∧ inputs[level]? = some (q.address x) := by
  24   induction route generalizing i with
  25   | leaf j l =>
  26     refine ⟨rfl,rfl,⟨j,l,by simp [TreeBuild.leaves],valid.2.2.1,rfl⟩,?_⟩
  27     intro level bound
  28     simp at bound
  29   | @left n j a b v ss address inputs child ih =>
  30     obtain ⟨height,len,⟨event,l,member,pos,addr⟩,nodes⟩ := ih (2*i) valid.2.2.2.1
  31     refine ⟨by simp [height],by simp [len],⟨event,l,List.mem_append_left _ member,?_,addr⟩,?_⟩
  32     · simpa [position,List.foldr_append] using pos
  33     · intro level bound
  34       by_cases below : level < ss.length
  35       · obtain ⟨q,mem,lev,idx,read⟩ := nodes level below
  36         refine ⟨q,List.mem_cons_of_mem _ (List.mem_append_left _ mem),lev,?_,?_⟩
  37         · simpa [List.drop_append, Nat.sub_eq_zero_of_le (by omega : level+1 ≤ ss.length),
  38             position,List.foldr_append] using idx
  39         · simpa [List.getElem?_append, len,below] using read
  40       · have eq : level = ss.length := by simp only [List.length_append,List.length_singleton] at bound; omega
  41         subst level
  42         refine ⟨⟨k,j,id,t,n,i,a.root,b.root⟩,List.mem_cons_self, height,?_,?_⟩
  43         · simp [position]
  44         · simp [List.getElem?_append,len,NodeReceipt.address,frameAddress]
  45   | @right n j a b v ss address inputs child ih =>
  46     obtain ⟨height,len,⟨event,l,member,pos,addr⟩,nodes⟩ := ih (2*i+1) valid.2.2.2.2
  47     refine ⟨by simp [height],by simp [len],⟨event,l,List.mem_append_right _ member,?_,addr⟩,?_⟩
  48     · simpa [position,List.foldr_append] using pos
  49     · intro level bound
  50       by_cases below : level < ss.length
  51       · obtain ⟨q,mem,lev,idx,read⟩ := nodes level below
  52         refine ⟨q,List.mem_cons_of_mem _ (List.mem_append_right _ mem),lev,?_,?_⟩
  53         · simpa [List.drop_append, Nat.sub_eq_zero_of_le (by omega : level+1 ≤ ss.length),
  54             position,List.foldr_append] using idx
  55         · simpa [List.getElem?_append,len,below] using read
  56       · have eq : level = ss.length := by simp only [List.length_append,List.length_singleton] at bound; omega
  57         subst level
  58         refine ⟨⟨k,j,id,t,n,i,a.root,b.root⟩,List.mem_cons_self,height,?_,?_⟩
  59         · simp [position]
  60         · simp [List.getElem?_append,len,NodeReceipt.address,frameAddress]
  61 
  62 /-- Decoding checked low bits recovers the absolute index within the tree. -/
  63 theorem position_index (depth index : Nat) (bound : index < 2^depth) :
  64     position (BinMultiproof.slots depth index) 0 = index := by
  65   induction depth generalizing index with
  66   | zero =>
  67     simp only [pow_zero] at bound
  68     have eq : index = 0 := by omega
  69     subst index
  70     rfl
  71   | succ depth ih =>
  72     have half : index/2 < 2^depth := by
  73       rw [pow_succ] at bound
  74       omega
  75     change 2 * position (BinMultiproof.slots depth (index/2)) 0 + index%2 = index
  76     rw [ih _ half]
  77     omega
  78 
  79 /-- The verifier's level index is exactly integer division by the corresponding
  80 power of two, not a position inferred from digest equality. -/
  81 theorem position_drop (depth index level : Nat) (bound : index < 2^depth) :
  82     position ((BinMultiproof.slots depth index).drop level) 0 = index / 2^level := by
  83   induction level generalizing depth index with
  84   | zero => simpa using position_index depth index bound
  85   | succ level ih =>
  86     cases depth with
  87     | zero =>
  88       have : index = 0 := by simpa using bound
  89       subst index
  90       simp [BinMultiproof.slots,position]
  91     | succ depth =>
  92       have half : index/2 < 2^depth := by rw [pow_succ] at bound; omega
  93       change position ((BinMultiproof.slots depth (index/2)).drop level) 0 = _
  94       rw [ih depth (index/2) half,Nat.div_div_eq_div_mul,pow_succ]
  95       congr 1
  96       omega
  97 
  98 #print axioms route_positions
  99 #print axioms position_index
 100 #print axioms position_drop
 101 end AspisRR.Round55
 102 end
```
