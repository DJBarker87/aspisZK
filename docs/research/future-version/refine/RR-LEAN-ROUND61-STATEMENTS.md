# Round 61 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR61AcceptedWitness.lean (complete source with line numbers)

```lean
   1 import AspisRR61SemanticComposition
   2
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round61
   6 open FS FS2 AspisV8PairedCommitment
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9 open AspisRR.Repaired AspisRR.Operational
  10 open PVSim.Round23 PVSim.Round23.Provenance
  11 open AspisRR.VisitTrace Round57 Round58 Round59 Round50
  12 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  13 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
  14 attribute [local instance] Classical.propDecidable
  15
  16
  17 /-- The parser, decoded challenge vector, invocation and reused-root candidate
  18 are those of Round56 on the actual accepting experiment. The historical build
  19 is obtained from THAT invocation, not a separately located receipt. Every one
  20 of the 22 proof leaf addresses has an authenticated owner and the classification.
  21 This theorem makes no information-or-label-recovery claim. -/
  22 theorem accepted_witness_composition (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
  23     (sample : Nat → Fin n → Program Bytes State Public)
  24     (runs : Public → History → Law SRun)
  25     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  26     (honest : Round54.HonestCodeWellFormed2 code)
  27     (provider : ChronologicalProviderFixed n c code)
  28     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  29     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  30     (coins : HonestIdeal.Coins) :
  31     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  32     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  33     let z := VisitTrace.run H T
  34     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  35     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  36     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  37       Round56.Candidate D z p q kind k v ∧
  38       (Round56.Collision iv Q z ∨
  39         ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
  40           v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
  41           b.event = rootEvent ∧ b.root = committedRoot p kind ∧
  42           b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
  43           (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
  44             l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
  45             Round56.LeafRead z v j t l ∧
  46             ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos)) ∧
  47           (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
  48           (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z)) := by
  49   intro G T z budget accepted
  50   obtain ⟨p,q,kind,k,v,candidate⟩ := Round56.accepted_candidate D G H coins accepted
  51   refine ⟨p,q,kind,k,v,candidate,?_⟩
  52   by_cases collision : BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))
  53   · exact Or.inl ((Round56.collision_actual iv Q T H).mpr collision)
  54   right
  55   have good : Round51.WellFormedVisits H T := by
  56     apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code honest.1 nc pc adv
  57       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
  58     apply Round51.wellformed_lift; trivial
  59   have roots : Round54.RootVisits H T := by
  60     apply Round54.roots_seq H _ _ (Round54.roots_game H sample code honest.2 nc pc adv
  61       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
  62     apply Round54.roots_lift; trivial
  63   have invoked := List.mem_of_getElem? candidate.2.2.2.1
  64   have built := Round54.roots_member H T roots v invoked (committedRoot p kind) candidate.2.2.2.2
  65   have wf := (Round51.wellformed_member H T good v invoked).2
  66   obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  67   obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  68   have included := Round50.operational_shared_log H n c sample runs code provider law nc pc adv
  69     D AspisR33.dV_aspisR33 v invoked
  70   have consistent : ∀ av ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun,
  71       av.2 = H av.1 := fun av mem => FS.eval_consistent H _ av (included.subset mem)
  72   have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
  73   have accept : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true := by
  74     rw [← projection]; exact accepted.1
  75   obtain ⟨p',pathQueries,parsed,paths⟩ := Round51.accepted_paths D (VisitTrace.erase G) H accept
  76   have out : z.2.1.1 = (eval H (VisitTrace.erase G)).2 := by
  77     have same := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T)
  78     simpa [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval] using same
  79   have actualParse : AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p := by
  80     have cp := candidate.1
  81     change AspisOneTx.parseSummed z.2.1.1.forgery.stored = some p at cp
  82     rw [← out]
  83     exact cp
  84   have parseEq : p' = p := Option.some.inj (parsed.symm.trans actualParse)
  85   subst p'
  86   -- Only authenticated leaf addresses are exported here. pathQueries is the
  87   -- internal accepted-path witness; no equality with decoded q is assumed or
  88   -- needed for the address-only semantic arms.
  89   have align (pos : Nat) (posBound : pos < 22) :
  90       ∃ ap : Path (BinMultiproof.slots 18 (index pathQueries kind pos)),
  91         Round55.BuildRoute b (BinMultiproof.slots 18 (index pathQueries kind pos)) (leaf p kind pos)
  92           (inputTrace H ap (H (leaf p kind pos))) := by
  93     obtain ⟨ap,root,reads⟩ := paths kind candidate.2.2.1 pos posBound
  94     rw [← projection] at reads
  95     have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos candidate.2.2.1 posBound).1
  96     have route := Round55.build_alignment iv Q H (eval H (VisitTrace.erase T)) (FS.eval_consistent H _)
  97       (budget H) v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
  98       b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) ap
  99       (by rw [← leafEq]; exact reads) (by rw [← leafEq]; exact root.trans rootEq.symm)
 100     rw [← leafEq] at route
 101     rcases route with route | bad
 102     · exact ⟨ap,route⟩
 103     · exact False.elim (collision bad)
 104   obtain ⟨ap0,route0⟩ := align 0 (by omega)
 105   have heightEq : height = 18 := by
 106     simpa only [BinMultiproof.slots_length] using
 107       (Round55.route_positions v.publicInput v.history v.call.privateRun k id t _ b 0 route0 valid).1
 108   subst height
 109   refine ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,?_,?_,?_⟩
 110   · intro pos bound
 111     obtain ⟨ap,route⟩ := align pos bound
 112     have aligned := Round55.opening_alignment H v.publicInput v.history v.call.privateRun
 113       consistent k id t _ b valid (index pathQueries kind pos) (by
 114         have bound := (pathQueries ⟨pos%22,Nat.mod_lt _ (by omega)⟩).isLt
 115         change (if kind = 2 then (pathQueries ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val / 4
 116           else (pathQueries ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
 117         split <;> omega) _ _ route
 118     obtain ⟨j,l,fallback,pole,commit,origin,mem,hi,hr,position,addr,label,event,received,owner⟩ := aligned.1
 119     have read := actual_leaf_read H x0 n c sample runs code honest provider law nc pc adv D k v candidate.2.2.2.1 j t l fallback pole commit origin event
 120     refine ⟨j,l,hi,hr,addr,mem,read,?_⟩
 121     simpa only [hi,addr] using leaf_classification H x0 n c sample runs code honest provider law nc pc adv D k v candidate.2.2.2.1 j t l read
 122   · intro pos bound reuse
 123     exact ⟨p,q,kind,k,v,id,t,candidate,⟨done,18,rootEvent,marker⟩,pos,bound,reuse⟩
 124   · intro pos bound outside
 125     exact ⟨p,q,kind,k,v,id,t,candidate,⟨done,18,rootEvent,marker⟩,pos,bound,outside⟩
 126
 127 #print axioms accepted_witness_composition
 128 end AspisRR.Round61
 129 end
```

## AspisRR61SemanticComposition.lean (complete source with line numbers)

```lean
   1 import AspisRR61WitnessCoordinates
   2
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round61
   6 open FS FS2 AspisV8PairedCommitment
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9 open AspisRR.Repaired AspisRR.Operational
  10 open PVSim.Round23 PVSim.Round23.Provenance
  11 open AspisRR.VisitTrace Round57 Round58 Round59 Round50
  12 open AspisR1 OraclePortStoredExperimentC4
  13 attribute [local instance] Classical.propDecidable
  14
  15 /-- This conclusion retains residual cases; it supplies no information or
  16 recovered-label implication. Only cross-instance leaves and adversarial
  17 outside first reads imply the original semantic events. -/
  18 def ClassifiedLeaf (x0 : Public) (es : List Cell) (z : Round56.Observation)
  19     (v : Invocation SRun) (id : CommitmentId) (t : Tree) (address : Bytes) : Prop :=
  20   ∃ r, FirstAt (drive x0 0 Provenance.empty es).ledger address r ∧
  21     (LeafDefinition es r id ∨
  22       (∃ other, other ≠ id ∧ LeafDefinition es r other ∧ Round56.ReuseAt z id address) ∨
  23       OrdinaryDefinition es r ∨
  24       (∃ before after source, es = before ++ .outside source r.address r.answer :: after ∧
  25         r.origin = .outside before.length ∧
  26         (source = .adversary → Round56.OutsideAt z v id t address)))
  27
  28 section Actual
  29 variable (H : Bytes → State) (x0 : Public) (n c : Nat)
  30     (sample : Nat → Fin n → Program Bytes State Public)
  31     (runs : Public → History → Law SRun)
  32     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  33     (honest : Round54.HonestCodeWellFormed2 code)
  34     (provider : ChronologicalProviderFixed n c code)
  35     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  36     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  37 include honest provider law
  38
  39 theorem leaf_classification :
  40     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
  41       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  42     ∀ (k : Nat) (v : Invocation SRun), (VisitTrace.run H T).2.2.2[k]? = some v →
  43     ∀ j t l, Round56.LeafRead (VisitTrace.run H T) v j t l →
  44       ClassifiedLeaf x0 (scan H T) (VisitTrace.run H T) v l.instanceId t l.address := by
  45   intro T k v atCall j t l read
  46   obtain ⟨fallback,pole,commit,origin,event,received,logged⟩ := read
  47   have leafRead : Round56.LeafRead (VisitTrace.run H T) v j t l :=
  48     ⟨fallback,pole,commit,origin,event,received,logged⟩
  49   obtain ⟨m,coord,leaves,nodes⟩ := operational_event_first H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v atCall
  50   obtain ⟨receipt,r,first,firstAt,table,report⟩ := leaves j t l fallback pole commit origin event
  51   have mapped : (drive x0 0 Provenance.empty (scan H T)).ledger.map (Round57.received H) = (VisitTrace.run H T).1 := by
  52     rw [congrArg Prod.fst (run_projection H T)]
  53     exact (operational_replay H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).2.2.1
  54   refine ⟨r,firstAt,?_⟩
  55   rcases leaf_definer_cases x0 (scan H T) l r firstAt with same | cross | ordinary | outside
  56   · exact Or.inl same
  57   · obtain ⟨other,different,defined⟩ := cross
  58     obtain ⟨before,after,x,h,call,pre,post,tree,leaf,value,p,bCommit,o,eq,events,idEq,addr,answer,owner⟩ := defined
  59     obtain ⟨i,hit,log,transport⟩ := Round60.reuse_transport H (VisitTrace.run H T) _ mapped l.address r firstAt
  60     obtain ⟨k',v',t',l',callHit,leafRead',instanceEq,addr',offset⟩ := owned_first_coordinate H x0 n c sample runs code honest provider law nc pc adv D i r before.length pre.length ⟨other,tree,leaf.position⟩ hit (by simpa only [idEq] using owner)
  61     have firstAddr := (Round60.first_index _ l.address r firstAt)
  62     obtain ⟨_,_,rAddr,_,_⟩ := firstAddr
  63     have semantic := transport l.instanceId k' v' pre.length t' l' callHit leafRead' offset
  64       (by simpa only [instanceEq] using different) (addr'.trans rAddr)
  65     exact Or.inr (Or.inl ⟨other,different,⟨before,after,x,h,call,pre,post,tree,leaf,value,p,bCommit,o,eq,events,idEq,addr,answer,owner⟩,semantic⟩)
  66   · exact Or.inr (Or.inr (Or.inl ordinary))
  67   · obtain ⟨before,after,source,split,owner⟩ := outside
  68     obtain ⟨i,hit,log,transport⟩ := Round60.outside_transport H (VisitTrace.run H T) _ mapped l.address r firstAt
  69     rcases indexed_location x0 (scan H T) i r hit with out | inside
  70     · obtain ⟨before',after',source',split',idx,owner'⟩ := out
  71       refine Or.inr (Or.inr (Or.inr ⟨before',after',source',split',owner',?_⟩))
  72       intro adversary
  73       have linear := (operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).1
  74       have consistent : ∀ av ∈ raw (scan H T), av.2 = H av.1 := by
  75         rw [(operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).2,congrArg Prod.fst (run_projection H T)]
  76         exact FS.eval_consistent H _
  77       obtain ⟨width,tags⟩ := prefix_width H x0 (scan H T) before' _ linear consistent split'
  78       have sourceHit : (VisitTrace.run H T).2.2.1[i]? = some .adversary := by
  79         rw [← operational_tags H n c sample code provider nc pc adv D AspisR33.dV_aspisR33,split']
  80         rw [idx,width,← tags]
  81         simp [sourceTags,List.flatMap_append,adversary]
  82       obtain ⟨m',coord',reads⟩ := operational_leaf_coordinate H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v atCall
  83       exact transport v j l.instanceId t l _ leafRead rfl rfl
  84         (reads j t l fallback pole commit origin event).1 rfl
  85         (by rw [owner']; intro impossible; cases impossible) sourceHit
  86     · obtain ⟨b,a,x,h,call,pre,e,post,offset,eq,events,idx,atEvent,originEq⟩ := inside
  87       rw [owner] at originEq
  88       cases e <;> cases originEq
  89 end Actual
  90
  91 #print axioms leaf_classification
  92 end AspisRR.Round61
  93 end
```

## AspisRR61SourceTags.lean (complete source with line numbers)

```lean
   1 import AspisRR60SemanticTransport
   2 import AspisRR59AcceptedDefiners
   3
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Round61
   7 open FS FS2 AspisV8PairedCommitment
   8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10 open AspisRR.Repaired AspisRR.Operational
  11 open PVSim.Round23 PVSim.Round23.Provenance
  12 open AspisRR.VisitTrace Round57 Round58 Round59 Round50
  13 open AspisR1 OraclePortStoredExperimentC4
  14 attribute [local instance] Classical.propDecidable
  15
  16 /-- Tags on the original occurrence stream. Calls retain all read widths. -/
  17 def sourceTags : List Cell → List VisitTrace.Origin := List.flatMap fun e =>
  18   match e with
  19   | .outside source _ _ => [source]
  20   | .call _ _ c => List.replicate c.log.length .simulator
  21
  22 theorem tags_seq {O R : Type} (H : Bytes → State) (P : Trace SRun O)
  23     (k : O → Trace SRun R) :
  24     (VisitTrace.run H (VisitTrace.seq P k)).2.2.1 =
  25       (VisitTrace.run H P).2.2.1 ++ (VisitTrace.run H (k (eval H (VisitTrace.erase P)).2)).2.2.1 := by
  26   induction P with
  27   | done o => rfl
  28   | ask source a next ih => simpa [VisitTrace.seq,VisitTrace.run,VisitTrace.erase,eval] using congrArg (List.cons source) (ih (H a))
  29   | visit x h c next ih => exact ih
  30
  31 theorem tags_lift {O : Type} (H : Bytes → State) (source : VisitTrace.Origin)
  32     (P : Program Bytes State O) :
  33     (VisitTrace.run H (VisitTrace.lift (Tape := SRun) source P)).2.2.1 =
  34       List.replicate (eval H P).1.length source := by
  35   induction P with
  36   | done o => rfl
  37   | ask a next ih => simpa [VisitTrace.lift,VisitTrace.run,eval,List.replicate_succ] using congrArg (List.cons source) (ih (H a))
  38
  39 theorem tags_outside (source : VisitTrace.Origin) (log : List (Bytes × State)) :
  40     sourceTags (log.map (fun av => Cell.outside source av.1 av.2)) =
  41       List.replicate log.length source := by
  42   induction log with
  43   | nil => rfl
  44   | cons av log ih => simpa [sourceTags,List.replicate_succ] using congrArg (List.cons source) ih
  45
  46 theorem tags_invoke {O : Type} (H : Bytes → State) (n c : Nat)
  47     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  48     (provider : ChronologicalProviderFixed n c code) (t : Fin n) (x : Public) (h : History)
  49     (agree : TableAgrees H h.table) (k : Reply → History → Trace SRun O)
  50     (tail : ∀ reply hh, TableAgrees H hh.table → sourceTags (scan H (k reply hh)) = (VisitTrace.run H (k reply hh)).2.2.1) :
  51     sourceTags (scan H (VisitTrace.invoke (code t) x h k)) =
  52       (VisitTrace.run H (VisitTrace.invoke (code t) x h k)).2.2.1 := by
  53   have logged := provider.2 t x h H
  54   rw [complete_agrees H h.table agree] at logged
  55   simp only [VisitTrace.invoke,scan_seq,scan_lift_simulator,List.nil_append,
  56     VisitTrace.erase_lift,track_eval,scan,sourceTags,List.flatMap_cons]
  57   rw [tags_seq,tags_lift,track_eval]
  58   simp only [VisitTrace.run,VisitTrace.erase_lift,track_eval,scan,sourceTags,List.flatMap_cons]
  59   change List.replicate _ _ ++ sourceTags _ = _
  60   have good := track_agrees H (code t x h) h agree
  61   rw [track_eval] at good
  62   rw [tail _ _ good,logged.1]
  63
  64 theorem tags_game (H : Bytes → State) (n c : Nat)
  65     (sample : Nat → Fin n → Program Bytes State Public)
  66     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  67     (provider : ChronologicalProviderFixed n c code)
  68     (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
  69     (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
  70     sourceTags (scan H (VisitTrace.game sample code nc pc adv j xs hs q h)) =
  71       (VisitTrace.run H (VisitTrace.game sample code nc pc adv j xs hs q h)).2.2.1 := by
  72   induction adv generalizing j xs hs q h with
  73   | output f => rfl
  74   | hash a k ih =>
  75     simpa [VisitTrace.game,scan,sourceTags,VisitTrace.run] using congrArg (List.cons VisitTrace.Origin.adversary)
  76       (ih (H a) j xs hs (q+1) ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩ (agrees_put H h.table agree a))
  77   | prove x w k ih =>
  78     by_cases rel : LiteralProtocol.relation x w
  79     · simp only [VisitTrace.game,if_pos rel]
  80       apply tags_invoke H n c code provider (pc j) x h agree
  81       intro reply hh good
  82       exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
  83     · simp only [VisitTrace.game,if_neg rel]
  84       exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
  85   | prove_h i k ih =>
  86     simp only [VisitTrace.game,scan_seq,VisitTrace.erase_lift,track_eval]
  87     rw [scan_lift_outside H .sampler (by decide),sourceTags,List.flatMap_append]
  88     rw [tags_seq,tags_lift,VisitTrace.erase_lift,track_eval]
  89     have good := track_agrees H (sample i (nc j)) h agree
  90     rw [track_eval] at good
  91     rw [← sourceTags,tags_outside]
  92     congr 1
  93     apply tags_invoke H n c code provider (pc j) _ _ good
  94     intro reply hh good
  95     exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
  96
  97 theorem operational_tags (H : Bytes → State) (n c : Nat)
  98     (sample : Nat → Fin n → Program Bytes State Public)
  99     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 100     (provider : ChronologicalProviderFixed n c code)
 101     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
 102     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 103     sourceTags (scan H T) = (VisitTrace.run H T).2.2.1 := by
 104   intro T
 105   have head := tags_game H n c sample code provider nc pc adv 0 [] [] 0
 106     ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv)
 107   simp only [T,VisitTrace.experiment,scan_seq,VisitTrace.erase_lift,scan]
 108   rw [scan_lift_outside H .verifier (by decide)]
 109   simp only [List.append_nil,sourceTags,List.flatMap_append]
 110   rw [tags_seq,tags_seq]
 111   simp only [VisitTrace.run,List.append_nil]
 112   rw [← sourceTags,head,tags_lift,tags_outside]
 113
 114 #print axioms operational_tags
 115 #print axioms tags_seq
 116 #print axioms tags_lift
 117 #print axioms tags_outside
 118 #print axioms tags_invoke
 119 #print axioms tags_game
 120 end AspisRR.Round61
 121 end
```

## AspisRR61WitnessCoordinates.lean (complete source with line numbers)

```lean
   1 import AspisRR61SourceTags
   2
   3 set_option autoImplicit false
   4 noncomputable section
   5 namespace AspisRR.Round61
   6 open FS FS2 AspisV8PairedCommitment
   7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9 open AspisRR.Repaired AspisRR.Operational
  10 open PVSim.Round23 PVSim.Round23.Provenance
  11 open AspisRR.VisitTrace Round57 Round58 Round59 Round50
  12 open AspisR1 OraclePortStoredExperimentC4
  13 attribute [local instance] Classical.propDecidable
  14
  15 /-- Inverse indexed location retains the offset inside the original event. -/
  16 theorem indexed_location (x0 : Public) (es : List Cell) (i : Nat) (r : Read)
  17     (hit : (drive x0 0 Provenance.empty es).ledger[i]? = some r) :
  18     (∃ before after source, es = before ++ .outside source r.address r.answer :: after ∧
  19       i = (drive x0 0 Provenance.empty before).ledger.length ∧ r.origin = .outside before.length) ∨
  20     (∃ before after x h c pre e post offset,
  21       es = before ++ .call x h c :: after ∧ c.privateRun.events = pre ++ e :: post ∧
  22       i = (drive x0 0 Provenance.empty before).ledger.length +
  23         (callLedger x before.length 0 pre).length + offset ∧
  24       (eventLedger x before.length pre.length e)[offset]? = some r ∧
  25       r.origin = eventOrigin before.length pre.length e) := by
  26   rcases Round60.drive_index_location x0 0 Provenance.empty es i r hit with empty | located
  27   · cases empty
  28   obtain ⟨before,e,after,offset,eq,idx,atEvent⟩ := located
  29   cases e with
  30   | outside source a v =>
  31     have narrow : offset = 0 ∧ ⟨a,v,.outside before.length⟩ = r := by
  32       simpa [Cell.publicInput,Cell.occurrence,occurrenceLedger,List.getElem?_cons] using atEvent
  33     obtain ⟨off,same⟩ := narrow
  34     subst r; subst offset
  35     exact Or.inl ⟨before,after,source,eq,by simpa using idx,rfl⟩
  36   | call x h c =>
  37     obtain ⟨pre,e,post,j,events,off,read⟩ := Round60.call_index_location x before.length 0
  38       c.privateRun.events offset r (by simpa [Cell.publicInput,Cell.occurrence,occurrenceLedger] using atEvent)
  39     have origin : r.origin = eventOrigin before.length pre.length e := by
  40       obtain ⟨av,_,same⟩ := List.mem_map.mp (List.mem_of_getElem? read)
  41       simpa using congrArg Read.origin same.symm
  42     exact Or.inr ⟨before,after,x,h,c,pre,e,post,j,eq,events,by omega,by simpa using read,origin⟩
  43
  44 theorem cell_invocation {O : Type} (H : Bytes → State) (T : Trace SRun O)
  45     (before after : List Cell) (x : Public) (h : History) (c : JointCall SRun)
  46     (split : scan H T = before ++ .call x h c :: after) :
  47     ∃ (k : Nat) (v : Invocation SRun), (VisitTrace.run H T).2.2.2[k]? = some v ∧
  48       v.publicInput = x ∧ v.history = h ∧ v.call = c := by
  49   have mem : (x,h,c) ∈ calls (scan H T) := by
  50     rw [split]
  51     simp [Round57.calls,List.filterMap_append]
  52   rw [calls_scan] at mem
  53   obtain ⟨v,mem,eq⟩ := List.mem_map.mp mem
  54   obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
  55   exact ⟨k,v,hit,congrArg Prod.fst eq,congrArg (fun d => d.2.1) eq,congrArg (fun d => d.2.2) eq⟩
  56
  57 /-- Prefix widths and source tags are derived from the actual linear replay. -/
  58 theorem prefix_width (H : Bytes → State) (x0 : Public) (es before after : List Cell)
  59     (linear : Linear H emptyTable [] es) (consistent : ∀ av ∈ raw es, av.2 = H av.1)
  60     (split : es = before ++ after) :
  61     (drive x0 0 Provenance.empty before).ledger.length = (raw before).length ∧
  62       (sourceTags before).length = (raw before).length := by
  63   have head := ((linear_append H emptyTable [] before after).mp (split ▸ linear)).1
  64   have projected := drive_projection H x0 0 Provenance.empty before head
  65     (by intro a v hv; cases hv) (fun av mem => consistent av (by rw [split,raw_append]; exact List.mem_append_left _ mem))
  66   have len := congrArg List.length (drive_addresses x0 0 Provenance.empty before rfl)
  67   have tags : ∀ bs : List Cell, (sourceTags bs).length = (raw bs).length := by
  68     intro bs
  69     induction bs with
  70     | nil => rfl
  71     | cons e bs ih =>
  72       cases e <;> simpa only [sourceTags,raw,List.flatMap_cons,List.length_append,List.length_singleton,List.length_replicate] using congrArg (fun z => _ + z) ih
  73   rw [List.length_map,List.length_map,projected.2] at len
  74   exact ⟨by simpa only [Provenance.empty,List.nil_append] using len,tags before⟩
  75
  76 section Actual
  77 variable (H : Bytes → State) (x0 : Public) (n c : Nat)
  78     (sample : Nat → Fin n → Program Bytes State Public)
  79     (runs : Public → History → Law SRun)
  80     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  81     (honest : Round54.HonestCodeWellFormed2 code)
  82     (provider : ChronologicalProviderFixed n c code)
  83     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  84     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  85 include x0 honest provider law
  86
  87 /-- Every original commit has the unchanged LeafRead predicate, including
  88 cache hits; its label is checked by the existing honest-code row. -/
  89 theorem actual_leaf_read :
  90     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
  91       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  92     ∀ (k : Nat) (v : Invocation SRun), (VisitTrace.run H T).2.2.2[k]? = some v →
  93     ∀ j t l fallback pole commit origin,
  94       v.call.privateRun.eventAt j = some (.commit t l fallback pole commit origin) →
  95       Round56.LeafRead (VisitTrace.run H T) v j t l := by
  96   intro T k v hit j t l fallback pole commit origin event
  97   have good : Round51.WellFormedVisits H T := by
  98     apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code honest.1 nc pc adv
  99       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
 100     apply Round51.wellformed_lift; trivial
 101   have wf := (Round51.wellformed_member H T good v (List.mem_of_getElem? hit)).1
 102   obtain ⟨pre,post,events,len⟩ := eventAt_split v.call.privateRun j _ event
 103   have label : receivedAt v.publicInput v.history v.call.privateRun j l.address fallback = l.label := by
 104     simpa [receivedAt,events,← len] using (wf pre post t l fallback pole commit origin events).symm
 105   obtain ⟨m,coord,reads⟩ := operational_leaf_coordinate H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v hit
 106   have included := Round50.commit_logged v.publicInput v.history v.call.privateRun j t l fallback pole commit origin event
 107   have actual := (Round50.operational_shared_log H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 v (List.mem_of_getElem? hit)).subset included
 108   have value := FS.eval_consistent H (VisitTrace.erase T) _ actual
 109   rw [label] at value
 110   have labelH : l.label = H l.address := value
 111   refine ⟨fallback,pole,commit,origin,event,label,?_⟩
 112   rw [labelH]
 113   exact (reads j t l fallback pole commit origin event).2
 114
 115 /-- Indexed inverse ownership. Neither the invocation nor readOffset equality
 116 is a caller hypothesis. -/
 117 theorem owned_first_coordinate :
 118     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
 119       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 120     let es := scan H T
 121     ∀ (i : Nat) (r : Read) (m j : Nat) (key : Tag), (drive x0 0 Provenance.empty es).ledger[i]? = some r →
 122       r.origin = .owned m j key →
 123       ∃ (k : Nat) (v : Invocation SRun) (t : Tree) (l : Leaf), (VisitTrace.run H T).2.2.2[k]? = some v ∧
 124         Round56.LeafRead (VisitTrace.run H T) v j t l ∧
 125         l.instanceId = key.instanceId ∧ l.address = r.address ∧ Round56.readOffset v j = i := by
 126   intro T es i r m j key hit owner
 127   rcases indexed_location x0 es i r hit with outside | inside
 128   · obtain ⟨before,after,source,eq,idx,origin⟩ := outside
 129     rw [owner] at origin; cases origin
 130   obtain ⟨before,after,x,h,call,pre,e,post,offset,eq,events,idx,read,origin⟩ := inside
 131   rw [owner] at origin
 132   cases e with
 133   | ordinary e => cases origin
 134   | treeBuilt id t height rootEvent root => simp [eventLedger,SEvent.erase] at read
 135   | buildNode id t level index le re left right v pole commit o => cases origin
 136   | commit t l fallback pole commit o =>
 137     have ids : m = before.length ∧ j = pre.length ∧ key = ⟨l.instanceId,t,l.position⟩ := by
 138       simpa [eventOrigin] using origin
 139     obtain ⟨rfl,rfl,rfl⟩ := ids
 140     have narrow : offset = 0 ∧ ⟨l.address,fallback,.owned before.length pre.length ⟨l.instanceId,t,l.position⟩⟩ = r := by
 141       simpa [eventLedger,SEvent.erase,eventReads,eventOrigin,frameAddress,Leaf.address,List.getElem?_cons] using read
 142     obtain ⟨off,rEq⟩ := narrow
 143     subst offset
 144     obtain ⟨k,v,atCall,vx,vh,vc⟩ := cell_invocation H T before after x h call eq
 145     have event : v.call.privateRun.eventAt pre.length = some (.commit t l fallback pole commit o) := by
 146       simp [vc,SRun.eventAt,events]
 147     have linear := (operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).1
 148     have consistent : ∀ av ∈ raw es, av.2 = H av.1 := by
 149       rw [(operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).2,congrArg Prod.fst (run_projection H T)]
 150       exact FS.eval_consistent H _
 151     have prior := (invocation_prefix H x0 es before after x h call linear consistent eq).2.1
 152     have widths := congrArg List.length (call_addresses x before.length 0 pre)
 153     have lengths := congrArg List.length (drive_addresses x0 0 Provenance.empty before rfl)
 154     refine ⟨k,v,t,l,atCall,actual_leaf_read H x0 n c sample runs code honest provider law nc pc adv D k v atCall _ _ _ _ _ _ _ event,rfl,congrArg Read.address rEq,?_⟩
 155     simp only [List.length_map] at widths lengths
 156     have preLen : (drive x0 0 Provenance.empty before).ledger.length = h.log.length := by
 157       simpa only [prior] using lengths
 158     simpa [Round56.readOffset,vh,vc,vx,events,widths,preLen,allReads] using idx.symm
 159 end Actual
 160
 161 #print axioms indexed_location
 162 #print axioms cell_invocation
 163 #print axioms prefix_width
 164 #print axioms actual_leaf_read
 165 #print axioms owned_first_coordinate
 166 end AspisRR.Round61
 167 end
```
