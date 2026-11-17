# Round 54 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR54RootsBuilt.lean (complete source with line numbers)

```lean
   1 import AspisRR53OwningRead
   2 
   3 /-! Guarded honest-code root coverage. Source attachment: every published
   4 commitment root is the root of a tree the prover built (structured-stream
   5 conformance, client pin aee17fea8c4). No Rust attachment is asserted here. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round54
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
  13 open AspisV8R19.UniformStateFirstHit
  14 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  15 open AspisR1 OraclePortStoredExperimentC4
  16 open AspisRR.Operational VisitTrace Round50
  17 
  18 /-- A marker in THIS call, retaining its instance, kind, height and root pointer.
  19 The fixed drawn observer has no instance/kind fields; those are recovered from
  20 this marker and checked against the actual reader by WellFormedTree. -/
  21 def BuiltRoot (r : SRun) (root : State) : Prop :=
  22   ∃ done id t height rootEvent,
  23     r.eventAt done = some (.treeBuilt id t height rootEvent root)
  24 
  25 /-- Every received/reported root of the actual returned call has a completion.
  26 This quantifies over the SAME code and completed history as the Fixed premises.
  27 It neither assumes an owning read nor carries a partition or probability law. -/
  28 def RootsBuilt {Seed : Type}
  29     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  30   ∀ seed x h H,
  31     let call := (eval (complete h.table H) (code seed x h)).2
  32     ∀ root ∈ (Round47.drawn x h call).roots, BuiltRoot call.privateRun root
  33 
  34 def HonestCodeWellFormed2 {Seed : Type}
  35     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  36   Round50.HonestCodeWellFormed code ∧ RootsBuilt code
  37 
  38 /-- The owning READ, including the degenerate height-zero leaf case. Marker
  39 and reader carry the SAME instance/kind; received values, not annotations,
  40 are compared with the reported root. A treeBuilt ghost is not a read. -/
  41 def RootRead (x : Public) (h : History) (r : SRun) (root : State) : Prop :=
  42   ∃ done id t height rootEvent,
  43     r.eventAt done = some (.treeBuilt id t height rootEvent root) ∧
  44     ((height = 0 ∧ ∃ l v p c o,
  45         r.eventAt rootEvent = some (.commit t l v p c o) ∧
  46         l.instanceId = id ∧ l.position = 0 ∧ l.root = root ∧
  47         receivedAt x h r rootEvent l.address v = root) ∨
  48       (∃ level le re a b v p c o, height = level+1 ∧
  49         r.eventAt rootEvent = some (.buildNode id t level 0 le re a b v p c o) ∧
  50         receivedAt x h r rootEvent (Fixed.nodeAddress a b) v = root))
  51 
  52 theorem built_root_read (x : Public) (h : History) (r : SRun) (root : State)
  53     (good : WellFormedTree x h r) (built : BuiltRoot r root) :
  54     RootRead x h r root := by
  55   obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  56   refine ⟨done,id,t,height,rootEvent,marker,?_⟩
  57   cases height with
  58   | zero =>
  59     left
  60     obtain ⟨b,eventEq,rootEq,valid,_⟩ := good.2.2 done id t 0 rootEvent root marker
  61     cases b with
  62     | leaf j l =>
  63       change j = rootEvent at eventEq
  64       change l.label = root at rootEq
  65       subst j
  66       obtain ⟨instanceEq,rootField,pos,v,p,c,o,atEvent,received⟩ := valid
  67       exact ⟨rfl,l,v,p,c,o,atEvent,instanceEq,pos,rootField,received.trans rootEq⟩
  68   | succ level =>
  69     right
  70     obtain ⟨le,re,a,b,v,p,c,o,atEvent,received,_⟩ :=
  71       Round53.completed_root_read x h r good done id t level rootEvent root marker
  72     exact ⟨level,le,re,a,b,v,p,c,o,rfl,atEvent,received⟩
  73 
  74 /-- A recovered owning read is a real entry of this call's replay log. -/
  75 theorem root_read_logged (x : Public) (h : History) (r : SRun) (root : State)
  76     (reader : RootRead x h r root) :
  77     ∃ address, (address,root) ∈ Round49.sharedLog x h r := by
  78   obtain ⟨done,id,t,height,rootEvent,marker,leaf | node⟩ := reader
  79   · obtain ⟨_,l,v,p,c,o,atEvent,_,_,_,received⟩ := leaf
  80     refine ⟨l.address,?_⟩
  81     simpa only [received] using commit_logged x h r rootEvent t l v p c o atEvent
  82   · obtain ⟨level,le,re,a,b,v,p,c,o,_,atEvent,received⟩ := node
  83     refine ⟨Fixed.nodeAddress a b,?_⟩
  84     simpa only [received] using node_logged x h r rootEvent id t level 0 le re a b v p c o atEvent
  85 
  86 /-- Exact round-52 run, including its collision-free chosen value, violates
  87 root coverage; this remains a diagnostic, not an accepted forgery. -/
  88 theorem ordinary_violator (x : Public) (a b v : State) :
  89     ¬ (∀ root ∈ (Round47.drawn x Provenance.empty.history
  90       (Round47.replay x Provenance.empty.history (Round49.nodeOnly a b v))).roots,
  91       BuiltRoot (Round49.nodeOnly a b v) root) := by
  92   intro all
  93   have built := all v (by rw [Round49.node_only_received]; simp)
  94   obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  95   exact (Round53.ordinary_has_no_owning_read a b v).2
  96     done id t height rootEvent v marker
  97 
  98 /-- The exact old honest-code premise permits this code at every history. -/
  99 def ordinaryCode (a b v : State) :
 100     Unit → Public → History → Program Bytes State (JointCall SRun) :=
 101   fun _ x h => .done (Round47.replay x h (Round49.nodeOnly a b v))
 102 
 103 theorem ordinary_code_wellformed (a b v : State) :
 104     Round50.HonestCodeWellFormed (ordinaryCode a b v) := by
 105   intro seed x h H
 106   exact Round52.ordinary_wellformed x h a b v
 107 
 108 theorem ordinary_code_violator (x : Public) (a b v : State) :
 109     ¬ RootsBuilt (ordinaryCode a b v) := by
 110   intro good
 111   exact ordinary_violator x a b v (good () x Provenance.empty.history (fun _ => v))
 112 
 113 /-- Nonempty root-coverage satisfier: the received leaf has its own marker.
 114 The root=label and position premises are exactly the depth-zero build shape. -/
 115 theorem completed_single_roots (x : Public) (t : Tree) (l : Leaf)
 116     (root : l.label = l.root) :
 117     ∀ value ∈ (Round47.drawn x Provenance.empty.history
 118       (Round47.replay x Provenance.empty.history (completedSingle t l))).roots,
 119       BuiltRoot (completedSingle t l) value := by
 120   intro value member
 121   have eq : value = l.label := by
 122     simpa [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
 123       PVSim.Round23.drawn,drawData,receivedRoots,completedSingle,SRun.erase,
 124       SEvent.erase,Provenance.empty] using member
 125   subst value
 126   exact ⟨1,l.instanceId,t,0,0,by simpa [root] using
 127     (show (completedSingle t l).eventAt 1 =
 128       some (.treeBuilt l.instanceId t 0 0 l.root) from rfl)⟩
 129 
 130 /-- HonestCodeWellFormed2 is satisfiable on every history, including cache hits. -/
 131 theorem honest_satisfier : HonestCodeWellFormed2 Round49.emptyCode := by
 132   constructor
 133   · intro seed x h H
 134     refine ⟨?_,?_,?_,?_⟩
 135     · intro before after t l v p c o eq
 136       have len := congrArg List.length eq
 137       simp [Round49.emptyCode,eval,Round47.replay] at len
 138     · intro t l saved
 139       simp [Round49.emptyCode,eval,Round47.replay,Round49.Saved] at saved
 140     · intro j id t level index le re a b v p c o hit
 141       simp [Round49.emptyCode,eval,Round47.replay,SRun.eventAt] at hit
 142     · intro done id t n rootEvent root hit
 143       simp [Round49.emptyCode,eval,Round47.replay,SRun.eventAt] at hit
 144   · intro seed x h H
 145     dsimp only
 146     intro root member
 147     simp [Round49.emptyCode,eval,Round47.drawn,Round47.eraseCall,Round47.replay,
 148       PVSim.Round23.replay,PVSim.Round23.drawn,drawData,receivedRoots,SRun.erase] at member
 149 
 150 /-- Proof-local induction predicate; no new assumption on arbitrary runs. -/
 151 def RootVisits (H : Bytes → State) {O : Type} : VisitTrace.Trace SRun O → Prop
 152   | .done _ => True
 153   | .ask _ a next => RootVisits H (next (H a))
 154   | .visit x h call next =>
 155       (∀ root ∈ (Round47.drawn x h call).roots, BuiltRoot call.privateRun root) ∧
 156         RootVisits H next
 157 
 158 variable {Seed O R : Type}
 159 
 160 theorem roots_lift (H : Bytes → State) (origin : VisitTrace.Origin)
 161     (P : Program Bytes State O) (k : O → VisitTrace.Trace SRun R)
 162     (tail : RootVisits H (k (eval H P).2)) :
 163     RootVisits H (seq (lift origin P) k) := by
 164   induction P with
 165   | done o => exact tail
 166   | ask a next ih => exact ih (H a) tail
 167 
 168 theorem roots_seq (H : Bytes → State) (P : VisitTrace.Trace SRun O)
 169     (k : O → VisitTrace.Trace SRun R) (head : RootVisits H P)
 170     (tail : RootVisits H (k (eval H (VisitTrace.erase P)).2)) :
 171     RootVisits H (seq P k) := by
 172   induction P with
 173   | done o => exact tail
 174   | ask origin a next ih => exact ih (H a) head tail
 175   | visit x h call next ih => exact ⟨head.1,ih head.2 tail⟩
 176 
 177 theorem roots_invoke (H : Bytes → State)
 178     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 179     (honest : RootsBuilt code) (seed : Seed) (x : Public) (h : History)
 180     (agree : TableAgrees H h.table) (k : Reply → History → VisitTrace.Trace SRun O)
 181     (tail : ∀ reply hh, TableAgrees H hh.table → RootVisits H (k reply hh)) :
 182     RootVisits H (invoke (code seed) x h k) := by
 183   unfold invoke
 184   apply roots_lift
 185   have good := track_agrees H (code seed x h) h agree
 186   have roots := honest seed x h H
 187   rw [complete_agrees H h.table agree] at roots
 188   rw [track_eval] at good ⊢
 189   exact ⟨roots,tail _ _ good⟩
 190 
 191 theorem roots_game (H : Bytes → State)
 192     (sample : Nat → Seed → Program Bytes State Public)
 193     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 194     (honest : RootsBuilt code) (nc pc : Nat → Seed) (adv : Adversary)
 195     (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
 196     (agree : TableAgrees H h.table) :
 197     RootVisits H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
 198   induction adv generalizing j xs hs q h with
 199   | output f => trivial
 200   | hash a k ih =>
 201     exact ih (H a) j xs hs (q+1)
 202       ⟨put h.table a (H a),h.log++[(a,H a)],h.replies⟩ (agrees_put H h.table agree a)
 203   | prove x w k ih =>
 204     by_cases rel : LiteralProtocol.relation x w
 205     · rw [VisitTrace.game,if_pos rel]
 206       apply roots_invoke H code honest (pc j) x h agree
 207       intro reply hh good
 208       exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good
 209     · rw [VisitTrace.game,if_neg rel]
 210       exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies++[none]⟩ agree
 211   | prove_h i k ih =>
 212     unfold VisitTrace.game
 213     apply roots_lift
 214     have good := track_agrees H (sample i (nc j)) h agree
 215     rw [track_eval] at good ⊢
 216     apply roots_invoke H code honest (pc j) _ _ good
 217     intro reply hh good'
 218     exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good'
 219 
 220 theorem roots_member (H : Bytes → State) (T : VisitTrace.Trace SRun O)
 221     (good : RootVisits H T) (v : Invocation SRun)
 222     (member : v ∈ (VisitTrace.run H T).2.2.2) :
 223     ∀ root ∈ (Round47.drawn v.publicInput v.history v.call).roots,
 224       BuiltRoot v.call.privateRun root := by
 225   induction T with
 226   | done o => cases member
 227   | ask origin a next ih => exact ih (H a) good member
 228   | visit x h call next ih =>
 229     rcases List.mem_cons.mp member with eq | mem
 230     · subst v; exact good.1
 231     · exact ih good.2 mem
 232 
 233 /-- EVERY reused root (not just one selected witness) has an owning read in
 234 an actual invocation. Provider/joint law/total-first-read budget remain explicit
 235 in this operational interface. Provider and joint law transport the owning
 236 read to the ACTUAL shared log; the budget is retained for the collision
 237 consumer. None is discharged or replaced by a coverage callback. -/
 238 theorem operational_root_reads (H : Bytes → State) (n c Q : Nat)
 239     (sample : Nat → Fin n → Program Bytes State Public)
 240     (runs : Public → History → Law SRun)
 241     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 242     (honest : HonestCodeWellFormed2 code)
 243     (provider : ChronologicalProviderFixed n c code)
 244     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
 245     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
 246     (d : Decision) :
 247     let T := VisitTrace.experiment D d
 248       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 249     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
 250     ∀ root ∈ Round47.own T (eval H (VisitTrace.erase T)),
 251       ∃ v ∈ (VisitTrace.run H T).2.2.2,
 252         RootRead v.publicInput v.history v.call.privateRun root ∧
 253         ∃ address, (address,root) ∈ (eval H (VisitTrace.erase T)).1 ∧ H address = root := by
 254   intro T _budget root member
 255   have roots : RootVisits H T := by
 256     apply roots_seq H _ _ (roots_game H sample code honest.2 nc pc adv
 257       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
 258     apply roots_lift
 259     trivial
 260   have good : Round51.WellFormedVisits H T := by
 261     apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code honest.1 nc pc adv
 262       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
 263     apply Round51.wellformed_lift
 264     trivial
 265   change root ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T)) at member
 266   rw [Round37.produced_at] at member
 267   obtain ⟨v,invoked,reported⟩ := List.mem_flatMap.mp member
 268   have reader := built_root_read _ _ _ root
 269     (Round51.wellformed_member H T good v invoked).2
 270     (roots_member H T roots v invoked root reported)
 271   obtain ⟨address,logged⟩ := root_read_logged _ _ _ root reader
 272   have included := operational_shared_log H n c sample runs code provider law nc pc adv D d v invoked
 273   have actual := included.subset logged
 274   exact ⟨v,invoked,reader,address,actual,(FS.eval_consistent H _ _ actual).symm⟩
 275 
 276 /-- Direct attachment of ReusedAccept to a completion and its owning read;
 277 no caller supplies a marker or an association equation. -/
 278 theorem accepted_root_read (H : Bytes → State) (n c Q : Nat)
 279     (sample : Nat → Fin n → Program Bytes State Public)
 280     (runs : Public → History → Law SRun)
 281     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 282     (honest : HonestCodeWellFormed2 code)
 283     (provider : ChronologicalProviderFixed n c code)
 284     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
 285     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
 286     (coins : HonestIdeal.Coins) :
 287     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
 288       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 289     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
 290     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
 291     ∃ p, AspisOneTx.parseSummed (eval H (VisitTrace.erase T)).2.1.forgery.stored = some p ∧
 292       ∃ kind < 3, ∃ v ∈ (VisitTrace.run H T).2.2.2,
 293         RootRead v.publicInput v.history v.call.privateRun
 294           (OraclePortBatchDraft.committedRoot p kind) ∧
 295         ∃ address, (address,OraclePortBatchDraft.committedRoot p kind) ∈
 296           (eval H (VisitTrace.erase T)).1 ∧
 297           H address = OraclePortBatchDraft.committedRoot p kind := by
 298   intro T budget accepted
 299   obtain ⟨p,parsed,kind,bound,member⟩ := accepted.2.2
 300   obtain ⟨v,invoked,reader⟩ := operational_root_reads H n c Q sample runs code
 301     honest provider law nc pc adv D AspisR33.dV_aspisR33 budget _ member
 302   exact ⟨p,parsed,kind,bound,v,invoked,reader⟩
 303 
 304 /-- Root coverage does not impose production dimensions. A valid nonempty
 305 completed tree can have height zero and no buildNode at ANY index. This is
 306 not a ReusedAccept counterexample; the accepted-path association must still
 307 be derived rather than inferred from the name RootsBuilt. -/
 308 theorem completed_single_no_node (t : Tree) (l : Leaf) :
 309     ∀ j id u level index le re a b v p c o,
 310       (completedSingle t l).eventAt j ≠
 311         some (.buildNode id u level index le re a b v p c o) := by
 312   intro j id u level index le re a b v p c o
 313   cases j with
 314   | zero => simp [SRun.eventAt,completedSingle]
 315   | succ j =>
 316     cases j with
 317     | zero => simp [SRun.eventAt,completedSingle]
 318     | succ j => simp [SRun.eventAt,completedSingle]
 319 
 320 #print axioms built_root_read
 321 #print axioms root_read_logged
 322 #print axioms ordinary_violator
 323 #print axioms ordinary_code_wellformed
 324 #print axioms ordinary_code_violator
 325 #print axioms completed_single_roots
 326 #print axioms honest_satisfier
 327 #print axioms roots_lift
 328 #print axioms roots_seq
 329 #print axioms roots_invoke
 330 #print axioms roots_game
 331 #print axioms roots_member
 332 #print axioms operational_root_reads
 333 #print axioms accepted_root_read
 334 #print axioms completed_single_no_node
 335 end AspisRR.Round54
 336 end
```
