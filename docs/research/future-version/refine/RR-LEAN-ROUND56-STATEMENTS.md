# Round 56 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR56EventDiagnostics.lean (complete source with line numbers)

```lean
   1 import AspisRR56SemanticEvents
   2 
   3 /-! Small semantic satisfiers/violators. These exercise the exact bodies used
   4 by the five events, not reachability of an accepted forgery. Decoder/candidate
   5 attachment remains mandatory in the outer four predicates. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round56
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
  13 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisR1 AspisRR.VisitTrace
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- A private save followed by an actual opening. The read is a cache hit. -/
  18 def shown (x : Public) (l : Leaf) : Invocation SRun :=
  19   let r : SRun := ⟨[],[.commit .C1 l l.label false false (l.label,[]),
  20     .ordinary (.opening l)],none⟩
  21   ⟨x,Provenance.empty.history,Round47.replay x Provenance.empty.history r,[]⟩
  22 
  23 def hidden (x : Public) (l : Leaf) : Invocation SRun :=
  24   let r : SRun := ⟨[],[.commit .C1 l l.label false false (l.label,[])],none⟩
  25   ⟨x,Provenance.empty.history,Round47.replay x Provenance.empty.history r,[]⟩
  26 
  27 theorem visible_satisfier (x : Public) (l : Leaf) : Visible (shown x l) l := by
  28   simp [Visible,shown,Round47.opened,Round47.trace,Round47.eraseCall,Round47.replay,
  29     SRun.erase,SEvent.erase,PVSim.Round23.openedObserver,PVSim.Round23.trace,opened,execute,PVSim.Round23.step,readOne,Provenance.empty,
  30     eventReads,Repaired.frameAddress,Repaired.completeEntry,Leaf.address]
  31 
  32 theorem visible_violator (x : Public) (l : Leaf) : ¬ Visible (hidden x l) l := by
  33   simp [Visible,hidden,Round47.replay,SRun.erase,SEvent.erase]
  34 
  35 theorem owned_satisfier (x : Public) (l : Leaf) :
  36     Covered [shown x l] l.instanceId l.root (fun _ => (l.position,l.address,l.label)) := by
  37   intro pos
  38   exact ⟨0,shown x l,l,by simp,by simp,visible_satisfier x l,rfl,rfl,rfl,rfl,rfl⟩
  39 
  40 theorem owned_violator (l : Leaf) :
  41     ¬ Covered [] l.instanceId l.root (fun _ => (l.position,l.address,l.label)) := by
  42   intro good
  43   obtain ⟨k,v,m,lt,_⟩ := good 0
  44   simp at lt
  45 
  46 /-- Outcome is DATA only; none of these core tests asserts terminal acceptance. -/
  47 def testObservation (o : Outcome) (log : List (Bytes × State))
  48     (origins : List VisitTrace.Origin) (calls : List (Invocation SRun)) : Observation :=
  49   (log,(o,false),origins,calls)
  50 
  51 theorem hidden_read (o : Outcome) (x : Public) (l : Leaf) :
  52     LeafRead (testObservation o [(l.address,l.label)] [.simulator] [hidden x l])
  53       (hidden x l) 0 .C1 l := by
  54   refine ⟨l.label,false,false,(l.label,[]),rfl,?_,rfl⟩
  55   simp [Round50.receivedAt,hidden,Round47.replay,Provenance.empty,
  56     readOffset]
  57 
  58 theorem reuse_satisfier (o : Outcome) (x : Public) (l : Leaf) :
  59     ReuseAt (testObservation o [(l.address,l.label)] [.simulator] [hidden x l])
  60       { l.instanceId with attempt := l.instanceId.attempt + 1 } l.address := by
  61   refine ⟨0,hidden x l,0,.C1,l,rfl,hidden_read o x l,?_,rfl,?_⟩
  62   · intro eq
  63     have := congrArg CommitmentId.attempt eq
  64     simp at this
  65   · intro i lt
  66     simp [readOffset,hidden,Round47.replay,Provenance.empty] at lt
  67 
  68 theorem reuse_violator (o : Outcome) (id : CommitmentId) (address : Bytes) :
  69     ¬ ReuseAt (testObservation o [] [] []) id address := by
  70   rintro ⟨k,v,e,t,l,atCall,_⟩
  71   simp [testObservation] at atCall
  72 
  73 /-- The outside read plants a cache entry before the owning read. -/
  74 def planted (x : Public) (l : Leaf) : Invocation SRun :=
  75   { hidden x l with history :=
  76       ⟨fun a => if a = l.address then some l.label else none,[(l.address,l.label)],[]⟩ }
  77 
  78 theorem outside_satisfier (o : Outcome) (x : Public) (l : Leaf) :
  79     OutsideAt (testObservation o [(l.address,l.label),(l.address,l.label)]
  80       [.adversary,.simulator] [planted x l]) (planted x l) l.instanceId .C1 l.address := by
  81   refine ⟨0,l,0,l.label,?_,rfl,rfl,?_,rfl,rfl,?_⟩
  82   · refine ⟨l.label,false,false,(l.label,[]),rfl,?_,?_⟩
  83     · simp [Round50.receivedAt,planted,hidden,Round47.replay]
  84     · rfl
  85   · simp [readOffset,planted]
  86   · intro j lt; omega
  87 
  88 theorem outside_violator (o : Outcome) (x : Public) (l : Leaf) :
  89     ¬ OutsideAt (testObservation o [(l.address,l.label)] [.simulator] [hidden x l])
  90       (hidden x l) l.instanceId .C1 l.address := by
  91   rintro ⟨e,m,i,a,read,_,_,lt,_,origin,_⟩
  92   have : i = 0 := by
  93     by_contra ne
  94     have : i ≥ 1 := by omega
  95     simp [testObservation,List.getElem?_cons,this] at origin
  96   subst i
  97   simp [testObservation] at origin
  98 
  99 /-- A full supplied label and an empty visible history; private saves do not
 100 make the label visible. This tests the exact MissingAt recovery mechanism. -/
 101 theorem supplied_satisfier (label : State) : SuppliedLabel (bytes label) label := by
 102   exact ⟨0,by simp [bytes_length],by simp [bytes_length]⟩
 103 
 104 theorem supplied_violator (label : State) : ¬ SuppliedLabel [] label := by
 105   rintro ⟨offset,lt,_⟩
 106   simp at lt
 107 
 108 theorem missing_satisfier (o : Outcome) (x : Public) (l : Leaf) :
 109     MissingAt (testObservation { o with forgery := { o.forgery with stored := bytes l.label } }
 110       [(l.address,l.label)] [.simulator] [hidden x l])
 111       (hidden x l) l.instanceId .C1 l.root := by
 112   refine ⟨0,l,hidden_read _ x l,rfl,rfl,supplied_satisfier l.label,?_⟩
 113   rintro ⟨k,w,m,_,atCall,visible,_,_⟩
 114   cases k with
 115   | zero =>
 116     simp only [testObservation,List.getElem?_cons_zero,Option.some.injEq] at atCall
 117     subst w
 118     simp [Visible,hidden,Round47.replay,SRun.erase,SEvent.erase] at visible
 119   | succ k => simp [testObservation] at atCall
 120 
 121 theorem missing_violator (o : Outcome) (x : Public) (l : Leaf) :
 122     ¬ MissingAt (testObservation { o with forgery := { o.forgery with stored := [] } }
 123       [(l.address,l.label)] [.simulator] [hidden x l])
 124       (hidden x l) l.instanceId .C1 l.root := by
 125   rintro ⟨event,m,_,_,_,supplied,_⟩
 126   exact supplied_violator m.label supplied
 127 
 128 /-- A complete event-level collision satisfier/violator, on the same view type. -/
 129 theorem collision_satisfier (o : Outcome) (iv : State) :
 130     Collision iv 1 (testObservation o [([],iv)] [.adversary] []) := by
 131   change hitsBad _ _ _
 132   left
 133   refine ⟨rfl,?_,Or.inl rfl⟩
 134   exact ⟨∅,by simp,by simp [emptyTable]⟩
 135 
 136 theorem collision_violator (o : Outcome) (iv : State) (Q : Nat) :
 137     ¬ Collision iv Q (testObservation o [] [] []) := by
 138   exact id
 139 
 140 #print axioms missing_satisfier
 141 #print axioms missing_violator
 142 #print axioms visible_satisfier
 143 #print axioms visible_violator
 144 #print axioms owned_satisfier
 145 #print axioms owned_violator
 146 #print axioms hidden_read
 147 #print axioms reuse_satisfier
 148 #print axioms reuse_violator
 149 #print axioms outside_satisfier
 150 #print axioms outside_violator
 151 #print axioms supplied_satisfier
 152 #print axioms supplied_violator
 153 #print axioms collision_satisfier
 154 #print axioms collision_violator
 155 end AspisRR.Round56
 156 end
```

## AspisRR56ExperimentAttachment.lean (complete source with line numbers)

```lean
   1 import AspisRR56EventDiagnostics
   2 
   3 /-! Decoder/candidate attachment for the canonical experiment. No partition. -/
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Round56
   7 open FS FS2 AspisV8PairedCommitment
   8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  11 open AspisR1 OraclePortCompactDraft OraclePortBatchDraft
  12 open AspisRR.VisitTrace
  13 
  14 /-- ReusedAccept supplies the actual common candidate, with the challenge
  15 vector decoded from the SAME recorded experiment, never a caller's vector. -/
  16 theorem accepted_candidate (D : LiteralByteProtocol.Decoder)
  17     (G : Trace SRun Outcome) (H : Bytes → State) (coins : HonestIdeal.Coins) :
  18     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  19     let z := VisitTrace.run H T
  20     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  21       ∃ p q kind k v, Candidate D z p q kind k v := by
  22   intro T z accepted
  23   let J := oracle z
  24   have replay : eval J (VisitTrace.erase T) = eval H (VisitTrace.erase T) := by
  25     rw [← run_projection J T,← run_projection H T]
  26     exact congrArg (fun w : Observation => view w) (Round37.replay_run T H)
  27   have out : (eval J (VisitTrace.erase G)).2 = z.2.1.1 := by
  28     have projected := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T).symm
  29     have unchanged : (eval J (VisitTrace.erase T)).2.1 = (eval J (VisitTrace.erase G)).2 := by
  30       simp only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval]
  31     rw [← unchanged,replay]
  32     exact projected
  33   let F := Round51.forgeryProgram (VisitTrace.erase G)
  34   have input : AspisR33.Run.input F J = z.2.1.1.forgery := by
  35     simp only [AspisR33.Run.input,F,Round51.forgeryProgram,eval_bind,eval]
  36     rw [out]
  37   have accept40 : (AspisR33.Run.run40 D F J).2.2 = true := by
  38     rw [Round51.accepted_projection]
  39     change (eval J (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true
  40     rw [← VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G,replay]
  41     exact accepted.1
  42   obtain ⟨_,_,p',q,_,_,query,_,_,_⟩ :=
  43     AspisR33.accepted_detailsSR33 _ _ _ J (AspisR33.Run.accepted40 D F J accept40)
  44   have decoded : queries D z = some q := by
  45     simpa only [queries,AspisR33.Run.reached40,input,J] using query
  46   obtain ⟨p,parsed,kind,bound,member⟩ := accepted.2.2
  47   change committedRoot p kind ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T)) at member
  48   rw [Round37.produced_at] at member
  49   obtain ⟨v,invoked,drawn⟩ := List.mem_flatMap.mp member
  50   obtain ⟨k,atCall⟩ := List.mem_iff_getElem?.mp invoked
  51   refine ⟨p,q,kind,k,v,?_,decoded,bound,atCall,drawn⟩
  52   have projection := congrArg Prod.snd (run_projection H T)
  53   rw [← projection] at parsed
  54   exact parsed
  55 
  56 #print axioms accepted_candidate
  57 end AspisRR.Round56
  58 end
```

## AspisRR56SemanticEvents.lean (complete source with line numbers)

```lean
   1 import AspisRR55AcceptedAlignment
   2 
   3 /-! Five analysis events on ONE fixed execution. This is model instrumentation,
   4 not source attachment, a partition, or a probability law. In particular a save
   5 in the private build is NOT, by itself, public availability of its label. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round56
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisR1 OraclePortStoredExperimentC4 OraclePortBatchDraft
  14 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
  15 open AspisRR.Round50
  16 open OraclePortAllSelectedRecoveryC6 AspisRR.VisitTrace
  17 attribute [local instance] Classical.propDecidable
  18 
  19 /-- Only execution DATA. No witness, law, ownership, or security field. -/
  20 abbrev Observation := List (Bytes × State) × (Outcome × Bool) ×
  21   List VisitTrace.Origin × List (Invocation SRun)
  22 
  23 def view (z : Observation) : AspisRR.Run := (z.1,z.2.1)
  24 def oracle (z : Observation) : Bytes → State := OracleProgramReplay.oracleOf z.1
  25 
  26 def queries (D : LiteralByteProtocol.Decoder) (z : Observation) :=
  27   let f := z.2.1.1.forgery
  28   OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
  29     (AspisR33.transcriptR33 (AspisR33.pr D) f.stored (oracle z) f.statement f.proof 40)))
  30 
  31 /-- The SAME parsed proof, actual decoded challenge vector, and reused-root
  32 candidate as RootSplit.ReusedAccept. Call index is the invocation-list index;
  33 no claim that it is an occurrence-ledger coordinate is made. -/
  34 def Candidate (D : LiteralByteProtocol.Decoder) (z : Observation)
  35     (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
  36     (kind k : Nat) (v : Invocation SRun) : Prop :=
  37   AspisOneTx.parseSummed z.2.1.1.forgery.stored = some p ∧ queries D z = some q ∧
  38   kind < 3 ∧ z.2.2.2[k]? = some v ∧
  39   committedRoot p kind ∈ (Round47.drawn v.publicInput v.history v.call).roots
  40 
  41 /-- A selected actual instance has an explicit completed-build marker.
  42 This predicate does not assert well-formedness of the build. -/
  43 def Instance (v : Invocation SRun) (id : CommitmentId) (t : Tree)
  44     (root : State) : Prop :=
  45   ∃ done height rootEvent,
  46     v.call.privateRun.eventAt done = some (.treeBuilt id t height rootEvent root)
  47 
  48 /-- Exact source opening at a completed call, linked to BOTH fixed observers.
  49 The private completion trace's save alone does not satisfy this predicate. -/
  50 def Visible (v : Invocation SRun) (l : Leaf) : Prop :=
  51   .opening l ∈ v.call.privateRun.erase.events ∧
  52   l.address ∈ Round47.opened v.publicInput v.history v.call ∧
  53   l.saved ∈ Round47.trace v.publicInput v.history v.call
  54 
  55 /-- Historical public information at an explicit completed-call cut. Calls
  56 are enumerated in their actual order; repeated instances contribute a union.
  57 Position, root, address AND label are retained, rather than just a root match. -/
  58 def Available (calls : List (Invocation SRun)) (cut : Nat)
  59     (id : CommitmentId) (root : State) (position : Nat) (address : Bytes)
  60     (label : State) : Prop :=
  61   ∃ k v l, k < cut ∧ calls[k]? = some v ∧ Visible v l ∧
  62     l.instanceId = id ∧ l.root = root ∧ l.position = position ∧
  63     l.address = address ∧ l.label = label
  64 
  65 /-- All 22 requirements, retaining duplicates, on one instance and one cut. -/
  66 def Covered (calls : List (Invocation SRun)) (id : CommitmentId) (root : State)
  67     (requirements : Fin 22 → Nat × Bytes × State) : Prop :=
  68   ∀ pos, Available calls calls.length id root (requirements pos).1
  69     (requirements pos).2.1 (requirements pos).2.2
  70 
  71 /-- The cut is the end of the actual honest-call history, before the terminal
  72 verifier. Selecting earlier adaptive candidates/cuts is obligation 8. -/
  73 def OwnedAt (z : Observation) (p : OraclePortCompactDraft.Parsed)
  74     (q : Fin 22 → Fin 262144) (kind : Nat) (id : CommitmentId) : Prop :=
  75   Covered z.2.2.2 id (committedRoot p kind) (fun pos =>
  76     (index q kind pos.val, leaf p kind pos.val, oracle z (leaf p kind pos.val)))
  77 
  78 /-- Absolute read offset of a structured event within its actual call.
  79 Ghosts and two-event commits use their erasure widths, not event indices. -/
  80 def readOffset (v : Invocation SRun) (event : Nat) : Nat :=
  81   v.history.log.length +
  82     ((v.call.privateRun.events.take event).flatMap SEvent.erase |>.flatMap
  83       (eventReads v.publicInput)).length
  84 
  85 /-- Actual owning leaf read. Its answer is recovered with the memoized
  86 interpreter, and is also required at the corresponding global log position.
  87 The equality is part of the EVENT, not a new transport hypothesis. -/
  88 def LeafRead (z : Observation) (v : Invocation SRun) (event : Nat)
  89     (t : Tree) (l : Leaf) : Prop :=
  90   ∃ fallback pole commit origin,
  91     v.call.privateRun.eventAt event = some (.commit t l fallback pole commit origin) ∧
  92     Round50.receivedAt v.publicInput v.history v.call.privateRun event l.address fallback = l.label ∧
  93     z.1[readOffset v event]? = some (l.address,l.label)
  94 
  95 /-- A semantic cross-INSTANCE alias, including a cache hit by the later owner.
  96 An ordinary definer or a second read of the same instance does not suffice. -/
  97 def ReuseAt (z : Observation) (id : CommitmentId) (address : Bytes) : Prop :=
  98   ∃ (k : Nat), ∃ v event t l, z.2.2.2[k]? = some v ∧ LeafRead z v event t l ∧
  99     l.instanceId ≠ id ∧ l.address = address ∧
 100     ∀ i, i < readOffset v event → ∀ av, z.1[i]? = some av → av.1 ≠ address
 101 
 102 /-- An actual prior adversarial first definition of a salted leaf address,
 103 strictly before its historical owning read. Cached owner reads remain covered.
 104 Node/ordinary reads are never reclassified as salted leaves by this event. -/
 105 def OutsideAt (z : Observation) (v : Invocation SRun) (id : CommitmentId)
 106     (t : Tree) (address : Bytes) : Prop :=
 107   ∃ event l i answer, LeafRead z v event t l ∧ l.instanceId = id ∧
 108     l.address = address ∧ i < readOffset v event ∧
 109     z.1[i]? = some (address,answer) ∧ z.2.2.1[i]? = some .adversary ∧
 110     ∀ j, j < i → ∀ av, z.1[j]? = some av → av.1 ≠ address
 111 
 112 /-- Recovery means an actual 32-byte label window supplied in the final
 113 stored proof. The window offset is explicit and bounded by the stored bytes.
 114 No private hash read is treated as adversarial label visibility. -/
 115 def SuppliedLabel (stored : Bytes) (label : State) : Prop :=
 116   ∃ offset, offset + 32 ≤ stored.length ∧ (stored.drop offset).take 32 = bytes label
 117 
 118 /-- An actual historical SHA leaf label, supplied in the forgery, absent from
 119 all visible same-instance labels at the terminal pre-verifier history cut.
 120 This event deliberately keeps recovery separate from metadata/alignment gaps.
 121 The statistical recovery law and a tighter inventory are obligations 3/12. -/
 122 def MissingAt (z : Observation) (v : Invocation SRun) (id : CommitmentId)
 123     (t : Tree) (root : State) : Prop :=
 124   ∃ event l, LeafRead z v event t l ∧ l.instanceId = id ∧ l.root = root ∧
 125     SuppliedLabel z.2.1.1.forgery.stored l.label ∧
 126     ¬ ∃ k w m, k < z.2.2.2.length ∧ z.2.2.2[k]? = some w ∧ Visible w m ∧
 127       m.instanceId = id ∧ m.label = l.label
 128 
 129 /-- All semantic arms bind their candidate, parsed proof, decoded randomness,
 130 instance, historical kind and completed call INTERNALLY, on this observation. -/
 131 def Semantic (D : LiteralByteProtocol.Decoder) (z : Observation)
 132     (body : OraclePortCompactDraft.Parsed → (Fin 22 → Fin 262144) → Nat →
 133       Invocation SRun → CommitmentId → Tree → Prop) : Prop :=
 134   ∃ p q kind k v id t, Candidate D z p q kind k v ∧
 135     Instance v id t (committedRoot p kind) ∧ body p q kind v id t
 136 
 137 def Owned (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
 138   Semantic D z (fun p q kind _ id _ => OwnedAt z p q kind id)
 139 def Reuse (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
 140   Semantic D z (fun p _ kind _ id _ =>
 141     ∃ pos, pos < 22 ∧ ReuseAt z id (leaf p kind pos))
 142 def Outside (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
 143   Semantic D z (fun p _ kind v id t =>
 144     ∃ pos, pos < 22 ∧ OutsideAt z v id t (leaf p kind pos))
 145 def MissingLabelSHA (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
 146   Semantic D z (fun p _ kind v id t => MissingAt z v id t (committedRoot p kind))
 147 def Collision (iv : State) (Q : Nat) (z : Observation) : Prop :=
 148   BinCombinedMerkleCollision.Coll iv Q (view z)
 149 
 150 /-- This equality fixes collision to the existing event, with no conjunct,
 151 conditioning, relabelling or replacement collision experiment. -/
 152 theorem collision_actual (iv : State) (Q : Nat)
 153     (T : Trace SRun (Outcome × Bool)) (H : Bytes → State) :
 154     Collision iv Q (VisitTrace.run H T) ↔
 155       BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) := by
 156   have eq := run_projection H T
 157   change (view (VisitTrace.run H T)) = _ at eq
 158   rw [Collision,eq]
 159 
 160 /-- No free parsed proof or challenge witness: the fixed decoders force both.
 161 Multiple legitimate reused candidates/instances remain existential events. -/
 162 theorem candidate_unique (D : LiteralByteProtocol.Decoder) (z : Observation)
 163     (p p' : OraclePortCompactDraft.Parsed) (q q' : Fin 22 → Fin 262144)
 164     (kind k kind' k' : Nat) (v v' : Invocation SRun)
 165     (a : Candidate D z p q kind k v) (b : Candidate D z p' q' kind' k' v') :
 166     p = p' ∧ q = q' :=
 167   ⟨Option.some.inj (a.1.symm.trans b.1),
 168     Option.some.inj (a.2.1.symm.trans b.2.1)⟩
 169 
 170 /-- A semantic arm on an accepting new actual execution uses precisely a
 171 RootSplit reused-root witness. No provider, budget or honest-code premise. -/
 172 theorem semantic_reused (D : LiteralByteProtocol.Decoder)
 173     (T : Trace SRun (Outcome × Bool)) (H : Bytes → State) (coins : HonestIdeal.Coins)
 174     (body : OraclePortCompactDraft.Parsed → (Fin 22 → Fin 262144) → Nat →
 175       Invocation SRun → CommitmentId → Tree → Prop)
 176     (accept : (eval H (VisitTrace.erase T)).2.2 = true)
 177     (new : NewStatement (eval H (VisitTrace.erase T)))
 178     (event : Semantic D (VisitTrace.run H T) body) :
 179     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins := by
 180   obtain ⟨p,q,kind,k,v,id,t,candidate,_,_⟩ := event
 181   have output := congrArg Prod.snd (run_projection H T)
 182   refine ⟨accept,new,p,?_,kind,candidate.2.2.1,?_⟩
 183   · rw [← output]; exact candidate.1
 184   · change committedRoot p kind ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T))
 185     rw [Round37.produced_at]
 186     exact List.mem_flatMap.mpr ⟨v,List.mem_of_getElem? candidate.2.2.2.1,candidate.2.2.2.2⟩
 187 
 188 /-- Well-defined on the same experiment observation, even when private coins,
 189 histories or cache paths differ outside this observation. All five use the
 190 same outcome/log/call data; no event accepts an auxiliary witness argument. -/
 191 theorem events_ext (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
 192     (z z' : Observation) (same : z = z') :
 193     (Owned D z ↔ Owned D z') ∧ (Reuse D z ↔ Reuse D z') ∧
 194     (Outside D z ↔ Outside D z') ∧ (MissingLabelSHA D z ↔ MissingLabelSHA D z') ∧
 195     (Collision iv Q z ↔ Collision iv Q z') := by
 196   subst z'; exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩
 197 
 198 theorem events_replay (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
 199     (T : Trace SRun (Outcome × Bool)) (H : Bytes → State) :
 200     let z := VisitTrace.run H T
 201     (Owned D (VisitTrace.run (oracle z) T) ↔ Owned D z) ∧
 202     (Reuse D (VisitTrace.run (oracle z) T) ↔ Reuse D z) ∧
 203     (Outside D (VisitTrace.run (oracle z) T) ↔ Outside D z) ∧
 204     (MissingLabelSHA D (VisitTrace.run (oracle z) T) ↔ MissingLabelSHA D z) ∧
 205     (Collision iv Q (VisitTrace.run (oracle z) T) ↔ Collision iv Q z) := by
 206   exact events_ext D iv Q _ _ (Round37.replay_run T H)
 207 
 208 #print axioms events_replay
 209 #print axioms collision_actual
 210 #print axioms candidate_unique
 211 #print axioms semantic_reused
 212 #print axioms events_ext
 213 end AspisRR.Round56
 214 end
```
