# Round 69 complete statements and hypothesis audit

All statements below are model theorems. No emitted-code refinement, client conformance, conditional Q22 law, probability bound, join or endpoint is established.

The top accepted_positions theorem takes exactly HonestCodeWellFormed3, ChronologicalProviderFixed, ConditionalTableLawFixed, the universal total-first-read budget, RootSplit.ReusedAccept, and exclusion of MissingLabelSHA2, Collision and DuplicateHonestLeaf. These are the named premises/events in the brief and inherited obligation 4. No exclusion of Reuse or Outside is needed, so it also holds off all unchanged charged events. No coverage, sampler, uniqueness, visible-owner equality or opening-consistency premise is added. H, iv, n/c/Q, sample, runs, code, tapes, adversary, decoder and coins are data parameters. Client source attachment of the honest premise/provider/joint law and budget remains pending at aee17fea8c4. The auxiliary StructuredVisits predicate is derived by induction, never assumed by accepted_positions.

Interface theorems: available_exact and kernel_requirement are equivalences with no Prop hypotheses; kernel_covered_iff is the exact existing finite-kernel definition; available_implies takes the original Available proof; satisfier, violator and strictly_weaker have no Prop hypotheses. read_save/reads_save/step_save/events_save prove observer invariants from received trace membership. visible_save takes only syntactic RunSavesStructured and original Visible. structured_lift/seq/invoke/game/member are induction helpers retaining their full statements below; structured_invoke/game use SavesStructured, TableAgrees and induction-tail premises, all discharged in accepted_positions. saved_log uses WellFormedTree and Saved, derived for actual calls. paths_with_query uses actual acceptance only.

Available prime is the projection of the SAME Visible inventory onto (instance, position), across all historical roots of that instance and an explicit completed-call cut. It is strictly weaker than full Available as a predicate on data: available_implies plus strictly_weaker. Neither Round56.Owned nor any charged security event is redefined; no assertion of the old stronger Owned event follows from this theorem. The authorized change is solely the intermediate interface between obligations 5 and 9. Conditional probabilities, distinct choice cardinality, kind-2 pullback, prior candidate cuts and caps are still obligations 6–9.

## AspisRR69AcceptedPositions.lean

```lean
   1 import AspisRR69DecodedPaths
   2 
   3 /-! Accepted decoded path witness, retaining the deterministic decoder link.
   4 This proves no distinct-choice law, folded pullback or counting transport. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round69
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  12 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  13 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  14 open OraclePortAllSelectedRecoveryC6
  15 open AspisRR.Operational VisitTrace Round50 Round51 AspisOneTx
  16 attribute [local instance] Classical.propDecidable
  17 
  18 /-- Every genuine saving leaf's received label is in its replay log. -/
  19 theorem saved_log (x : Public) (h : History) (r : SRun)
  20     (good : WellFormedTree x h r) (t : Tree) (l : Leaf)
  21     (saved : Round49.Saved r t l) :
  22     (l.address,l.label) ∈ Round49.sharedLog x h r := by
  23   obtain ⟨n,b,done,root,valid,prior,marker,j,mem⟩ := saved_build x h r good t l saved
  24   obtain ⟨_,_,v,p,c,o,event,received⟩ :=
  25     covered_leaf_receipt x h r l.instanceId t l.root b 0 j l valid mem
  26   simpa only [received] using commit_logged x h r j t l v p c o event
  27 
  28 /-- Minimal all-opening interface in the complete accepted context. The
  29 selected invocation, build and decoded vector are retained simultaneously.
  30 No new charged event or honest-code clause is introduced. -/
  31 theorem accepted_positions (H : Bytes → State) (iv : State) (n c Q : Nat)
  32     (sample : Nat → Fin n → Program Bytes State Public)
  33     (runs : Public → History → Law SRun)
  34     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  35     (honest : Round68.HonestCodeWellFormed3 code)
  36     (provider : ChronologicalProviderFixed n c code)
  37     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  38     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  39     (coins : HonestIdeal.Coins) :
  40     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  41     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  42     let z := VisitTrace.run H T
  43     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  44     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  45     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  46     ¬ Round67.DuplicateHonestLeaf z →
  47     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  48       Round56.Candidate D z p q kind k v ∧
  49       ∃ (id : CommitmentId) (t : Tree),
  50         Round56.Instance v id t (committedRoot p kind) ∧ Covered' z q kind id := by
  51   intro G T z budget accepted noMissing noCollision noDuplicate
  52   let J := Round56.oracle z
  53   have sameRun : VisitTrace.run J T = z := Round37.replay_run T H
  54   have replay : eval J (VisitTrace.erase T) = eval H (VisitTrace.erase T) := by
  55     rw [← run_projection J T,← run_projection H T,sameRun]
  56   have acceptedJ : RootSplit.ReusedAccept (Round47.own T)
  57       (eval J (VisitTrace.erase T)) coins := by rw [replay]; exact accepted
  58   have noCollJ : ¬ BinCombinedMerkleCollision.Coll iv Q (eval J (VisitTrace.erase T)) := by
  59     rw [replay]
  60     exact fun h => noCollision ((Round56.collision_actual iv Q T H).mpr h)
  61   obtain ⟨p,q,kind,k,v,candidate⟩ := Round56.accepted_candidate D G H coins accepted
  62   have candidateJ : Round56.Candidate D (VisitTrace.run J T) p q kind k v := by
  63     rw [sameRun]; exact candidate
  64   have good : WellFormedVisits J T := by
  65     apply wellformed_seq J _ _ (wellformed_game J sample code honest.1.1 nc pc adv
  66       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
  67     apply wellformed_lift; trivial
  68   have roots : Round54.RootVisits J T := by
  69     apply Round54.roots_seq J _ _ (Round54.roots_game J sample code honest.1.2 nc pc adv
  70       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
  71     apply Round54.roots_lift; trivial
  72   have structured : StructuredVisits J T := by
  73     apply structured_seq J _ _ (structured_game J sample code honest.2 nc pc adv
  74       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
  75     apply structured_lift; trivial
  76   have invoked := List.mem_of_getElem? candidateJ.2.2.2.1
  77   have built := Round54.roots_member J T roots v invoked (committedRoot p kind) candidateJ.2.2.2.2
  78   have wf := (wellformed_member J T good v invoked).2
  79   obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  80   obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  81   have included := operational_shared_log J n c sample runs code provider law nc pc adv
  82     D AspisR33.dV_aspisR33 v invoked
  83   have consistent : ∀ av ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun,
  84       av.2 = J av.1 := fun av mem => FS.eval_consistent J _ av (included.subset mem)
  85   have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
  86   have accept : (eval J (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true := by
  87     rw [← projection]; exact acceptedJ.1
  88   obtain ⟨p',pathQueries,parsed,query,paths⟩ := paths_with_query D (VisitTrace.erase G) J accept
  89   have out : (eval J (VisitTrace.erase G)).2 = z.2.1.1 := by
  90     have projected := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection J T).symm
  91     simpa only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval,sameRun] using projected
  92   have parseEq : p' = p := by
  93     apply Option.some.inj
  94     rw [← parsed,out]
  95     exact candidate.1
  96   subst p'
  97   have decoded : Round56.queries D z = some pathQueries := by
  98     simpa only [Round56.queries,out,J] using query
  99   have queryEq : pathQueries = q := Option.some.inj (decoded.symm.trans candidate.2.1)
 100   subst pathQueries
 101   have align (pos : Nat) (posBound : pos < 22) :
 102       ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
 103         Round55.BuildRoute b (BinMultiproof.slots 18 (index q kind pos)) (leaf p kind pos)
 104           (inputTrace J ap (J (leaf p kind pos))) := by
 105     obtain ⟨ap,root,reads⟩ := paths kind candidate.2.2.1 pos posBound
 106     rw [← projection] at reads
 107     have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos candidate.2.2.1 posBound).1
 108     have route := Round55.build_alignment iv Q J (eval J (VisitTrace.erase T)) (FS.eval_consistent J _)
 109       (budget J) v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
 110       b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) ap
 111       (by rw [← leafEq]; exact reads) (by rw [← leafEq]; exact root.trans rootEq.symm)
 112     rw [← leafEq] at route
 113     rcases route with route | bad
 114     · exact ⟨ap,route⟩
 115     · exact False.elim (noCollJ bad)
 116   obtain ⟨ap0,route0⟩ := align 0 (by omega)
 117   have heightEq : height = 18 := by
 118     simpa only [BinMultiproof.slots_length] using
 119       (Round55.route_positions v.publicInput v.history v.call.privateRun k id t _ b 0 route0 valid).1
 120   subst height
 121   refine ⟨p,q,kind,k,v,candidate,id,t,⟨done,18,rootEvent,marker⟩,?_⟩
 122   intro pos
 123   obtain ⟨ap,route⟩ := align pos.val pos.isLt
 124   have aligned := Round55.opening_alignment J v.publicInput v.history v.call.privateRun
 125     consistent k id t _ b valid (index q kind pos.val) (by
 126       have bound := (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).isLt
 127       change (if kind = 2 then (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val / 4
 128         else (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
 129       split <;> omega) _ _ route
 130   obtain ⟨j,l,fallback,pole,commit,origin,mem,hi,hr,position,addr,label,event,received,owner⟩ := aligned.1
 131   have readJ := Round61.actual_leaf_read J v.publicInput n c sample runs code honest.1 provider law
 132     nc pc adv D k v candidateJ.2.2.2.1 j t l fallback pole commit origin event
 133   have known : Round59.KnownLabel z.2.2.2 id l.label := by
 134     rcases Round64.information_or_missing2 J G D p q kind k v id t j pos.val l
 135       candidateJ ⟨done,18,rootEvent,marker⟩ acceptedJ.1 pos.isLt readJ hi hr addr with known | missing
 136     · have result := (Round59.known_label_exact J T id l.label).mpr known
 137       rw [sameRun] at result
 138       exact result
 139     · rw [sameRun] at missing
 140       exact False.elim (noMissing missing)
 141   obtain ⟨a,w,m,bound,hit,visible,mi,ml⟩ := known
 142   have wmem : w ∈ (VisitTrace.run J T).2.2.2 := by
 143     rw [sameRun]; exact List.mem_of_getElem? hit
 144   obtain ⟨u,s,saved,si,sp,sl⟩ := visible_save w m
 145     (structured_member J T structured w wmem) visible
 146   have sLogged := (operational_shared_log J n c sample runs code provider law nc pc adv
 147     D AspisR33.dV_aspisR33 w wmem).subset
 148     (saved_log _ _ _ (wellformed_member J T good w wmem).2 u s saved)
 149   have localRead := commit_logged v.publicInput v.history v.call.privateRun j t l
 150     fallback pole commit origin event
 151   rw [addr,received,← label] at localRead
 152   have lLogged : (l.address,l.label) ∈ (eval J (VisitTrace.erase T)).1 :=
 153     included.subset (by simpa only [addr] using localRead)
 154   have sValue : s.label = J s.address := FS.eval_consistent J _ _ sLogged
 155   have lValue : l.label = J l.address := by simpa only [addr] using label
 156   have equalAddress : s.address = l.address := by
 157     rcases recorded_equal_or_collision iv Q J (eval J (VisitTrace.erase T))
 158       (FS.eval_consistent J _) (budget J) s.address l.address
 159       (by simpa only [sValue] using sLogged)
 160       (by simpa only [lValue] using lLogged)
 161       (sValue.symm.trans ((sl.trans ml).trans lValue)) with eq | coll
 162     · exact eq
 163     · exact False.elim (noCollJ coll)
 164   have savedOwner : Round49.Saved v.call.privateRun t l :=
 165     ⟨fallback,pole,commit,origin,List.mem_of_getElem? event⟩
 166   have coordinates := Round67.saved_coordinates z u t s l noDuplicate
 167     ⟨w,List.mem_of_getElem? hit,saved⟩
 168     ⟨v,List.mem_of_getElem? candidate.2.2.2.1,savedOwner⟩ equalAddress
 169   have samePosition : s.position = l.position :=
 170     congrArg (fun c : CommitmentId × Tree × Nat => c.2.2) coordinates
 171   exact ⟨a,w,m,bound,hit,visible,mi,sp.symm.trans (samePosition.trans position)⟩
 172 
 173 #print axioms saved_log
 174 #print axioms accepted_positions
 175 end AspisRR.Round69
 176 end
```

## AspisRR69DecodedPaths.lean

```lean
   1 import AspisRR69VisibleSave
   2 
   3 /-! Accepted decoded path witness, retaining the deterministic decoder link.
   4 This proves no distinct-choice law, folded pullback or counting transport. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round69
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  12 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  13 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  14 open AspisRR.Operational VisitTrace Round50 Round51 AspisOneTx
  15 attribute [local instance] Classical.propDecidable
  16 
  17 theorem paths_with_query (D : LiteralByteProtocol.Decoder)
  18     (P : Program Bytes State Outcome) (H : Bytes → State)
  19     (accepted : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P)).2.2 = true) :
  20     ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
  21       parseSummed (eval H P).2.forgery.stored = some p ∧
  22       OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
  23         (AspisR33.transcriptR33 (AspisR33.pr D) (eval H P).2.forgery.stored H
  24           (eval H P).2.forgery.statement (eval H P).2.forgery.proof 40))) = some q ∧
  25       ∀ kind, kind < 3 → ∀ pos, pos < 22 →
  26         ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
  27           foldPath H path (H (leaf p kind pos)) = committedRoot p kind ∧
  28           RecordedInputs H (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P)).1
  29             (BinMerkle32Leaf.fullTrace H path (leaf p kind pos)) := by
  30   let F := forgeryProgram P
  31   have accept40 : (AspisR33.Run.run40 D F H).2.2 = true := by
  32     rw [accepted_projection]
  33     exact accepted
  34   obtain ⟨_,_,p,q,_,parsed,query,merkle,_,_⟩ :=
  35     AspisR33.accepted_detailsSR33 _ _ _ H (AspisR33.Run.accepted40 D F H accept40)
  36   have stored : (AspisR33.Run.input F H).stored = (eval H P).2.forgery.stored := by
  37     simp only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval]
  38   refine ⟨p,q,?_,?_,?_⟩
  39   · rw [← stored]
  40     exact (parsedS _ _ p parsed).1
  41   · simpa only [AspisR33.Run.reached40,AspisR33.Run.input,F,forgeryProgram,eval_bind,eval]
  42       using query
  43   · intro kind kindBound pos posBound
  44     have member := merged_member p q kind kindBound
  45     have slotOK := short_accepted H _ merkle _ member
  46     obtain ⟨path,root,reads⟩ := slotB_path 22 (mergedCapacity kind) (mergedStart kind)
  47       (sortedAll q kind) H p q kind pos (sortedAll_mem q kind pos posBound) slotOK
  48     refine ⟨path,root,?_⟩
  49     intro a ha
  50     have inMerged := short_read H _ merkle _ member a (reads a ha)
  51     have inRun := AspisR33.Run.slots_read40 D F H accept40 p q parsed query a inMerged
  52     rw [accepted_projection] at inRun
  53     obtain ⟨av,mem,eq⟩ := List.mem_map.mp inRun
  54     have consistent : av.2 = H av.1 := FS.eval_consistent H _ av mem
  55     have pair : av = (a,H a) := Prod.ext eq (consistent.trans (congrArg H eq))
  56     rw [← pair]
  57     exact mem
  58 
  59 #print axioms paths_with_query
  60 end AspisRR.Round69
  61 end
```

## AspisRR69PositionInterface.lean

```lean
   1 import AspisRR68SavesStructured
   2 import AspisRR44CoverageKernel
   3 
   4 /-! Design interface only. Security events and observers are unchanged.
   5 Carrier transport, caps, conditional laws and probability attachment are not
   6 asserted by the position projection below. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Round69
  10 open FS FS2 AspisV8PairedCommitment
  11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13 open AspisRR.Repaired AspisRR.Operational
  14 open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- Exactly instance/position membership in the existing visible inventory.
  18 Root, address and answer are not coordinates of this projection. -/
  19 def Available' (calls : List (Invocation SRun)) (cut : Nat)
  20     (id : CommitmentId) (position : Nat) : Prop :=
  21   ∃ k v l, k < cut ∧ calls[k]? = some v ∧ Round56.Visible v l ∧
  22     l.instanceId = id ∧ l.position = position
  23 
  24 def openedPositions (calls : List (Invocation SRun)) (cut : Nat)
  25     (id : CommitmentId) : Finset Nat :=
  26   (((calls.take cut).flatMap fun v =>
  27     Round58.visibleLeaves v.publicInput v.history v.call).filter
  28       (fun l => l.instanceId = id)).toFinset.image Leaf.position
  29 
  30 theorem available_exact (calls : List (Invocation SRun)) (cut : Nat)
  31     (id : CommitmentId) (position : Nat) :
  32     Available' calls cut id position ↔ position ∈ openedPositions calls cut id := by
  33   simp only [openedPositions,Finset.mem_image,List.mem_toFinset,List.mem_filter,
  34     decide_eq_true_eq,List.mem_flatMap]
  35   constructor
  36   · rintro ⟨k,v,l,bound,hit,vis,hi,hp⟩
  37     refine ⟨l,⟨⟨v,?_,?_⟩,hi⟩,hp⟩
  38     · exact List.mem_iff_getElem?.mpr ⟨k,by simp [List.getElem?_take,bound,hit]⟩
  39     · exact (Round58.visible_exact _ _ _ l).mpr vis
  40   · rintro ⟨l,⟨⟨v,mem,vis⟩,hi⟩,hp⟩
  41     obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
  42     have bound : k < cut := by
  43       by_contra bad
  44       simp [List.getElem?_take,show ¬ k < cut by omega] at hit
  45     refine ⟨k,v,l,bound,?_,(Round58.visible_exact _ _ _ l).mp vis,hi,hp⟩
  46     simpa [List.getElem?_take,bound] using hit
  47 
  48 /-- This is the obligation-5 output over ONE accepted witness; all 22 slots
  49 are retained. index is the verifier's actual index, including kind 2's map. -/
  50 def Covered' (z : Round56.Observation) (q : Fin 22 → Fin 262144)
  51     (kind : Nat) (id : CommitmentId) : Prop :=
  52   ∀ pos : Fin 22, Available' z.2.2.2 z.2.2.2.length id
  53     (AspisR1.OraclePortSelectedDraft.index q kind pos.val)
  54 
  55 /-- Exact deterministic consumption before obligation 6 transports carriers.
  56 No distinctness, Fin coercion, or Q22 distribution is inferred here. -/
  57 theorem kernel_requirement (z : Round56.Observation) (q : Fin 22 → Fin 262144)
  58     (kind : Nat) (id : CommitmentId) :
  59     Covered' z q kind id ↔
  60       (Finset.univ.image fun pos : Fin 22 =>
  61         AspisR1.OraclePortSelectedDraft.index q kind pos.val) ⊆
  62       openedPositions z.2.2.2 z.2.2.2.length id := by
  63   simp only [Covered',available_exact,Finset.image_subset_iff,Finset.mem_univ,true_implies]
  64 
  65 /-- On the kernel's OWN carrier, the consumed Prop is precisely subset.
  66 The 22-cardinality and actual-execution transport are separate obligations. -/
  67 theorem kernel_covered_iff (opened choice : Finset (Fin 262144)) :
  68     choice ∈ AspisRR.RootCoverage.covered 22 opened ↔
  69       choice ∈ AspisRR.RootCoverage.choices 22 ∧ choice ⊆ opened := by
  70   simp [AspisRR.RootCoverage.covered]
  71 
  72 theorem available_implies (calls : List (Invocation SRun)) (cut : Nat)
  73     (id : CommitmentId) (root : State) (position : Nat) (address : Bytes) (label : State)
  74     (h : Round56.Available calls cut id root position address label) :
  75     Available' calls cut id position := by
  76   obtain ⟨k,v,l,hk,hv,vis,hi,_,hp,_,_⟩ := h
  77   exact ⟨k,v,l,hk,hv,vis,hi,hp⟩
  78 
  79 theorem satisfier (x : Public) (l : Leaf) :
  80     Available' [Round56.shown x l] 1 l.instanceId l.position :=
  81   ⟨0,Round56.shown x l,l,by omega,by simp,Round56.visible_satisfier x l,rfl,rfl⟩
  82 
  83 theorem violator (id : CommitmentId) (position : Nat) :
  84     ¬ Available' [] 0 id position := by
  85   rintro ⟨k,v,l,hk,_⟩
  86   omega
  87 
  88 /-- Strictness as a predicate on data: changing the requested answer leaves
  89 position availability true, while full Available is false. -/
  90 theorem strictly_weaker (x : Public) (l : Leaf) :
  91     ∃ label, Available' [Round56.shown x l] 1 l.instanceId l.position ∧
  92       ¬ Round56.Available [Round56.shown x l] 1 l.instanceId l.root
  93         l.position l.address label := by
  94   obtain ⟨label,different⟩ := exists_ne l.label
  95   refine ⟨label,satisfier x l,?_⟩
  96   rintro ⟨k,v,m,bound,hit,vis,_,_,_,_,lab⟩
  97   have zero : k = 0 := by omega
  98   subst k
  99   simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
 100   subst v
 101   have eq : m = l := by
 102     simpa [Round56.shown,Round47.replay,SRun.erase,SEvent.erase] using vis.1
 103   subst m
 104   exact different lab.symm
 105 
 106 #print axioms available_exact
 107 #print axioms kernel_requirement
 108 #print axioms kernel_covered_iff
 109 #print axioms available_implies
 110 #print axioms satisfier
 111 #print axioms violator
 112 #print axioms strictly_weaker
 113 end AspisRR.Round69
 114 end
```

## AspisRR69VisibleSave.lean

```lean
   1 import AspisRR69PositionInterface
   2 
   3 /-! Derived observer/save association. None of the proof-local predicates is
   4 an added honest-code hypothesis. All are derived from the named premise. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round69
   8 open FS FS2 AspisV8PairedCommitment AspisR1
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
  13 attribute [local instance] Classical.propDecidable
  14 variable {Seed O R : Type}
  15 
  16 /-- readOne never manufactures a save. -/
  17 theorem read_save (s : Acc) (av : Bytes × State) (l : Leaf) :
  18     l.saved ∈ (readOne s av).tr ↔ l.saved ∈ s.tr := by
  19   simp [readOne,Leaf.saved]
  20 
  21 theorem reads_save (s : Acc) (rs : List (Bytes × State)) (l : Leaf) :
  22     l.saved ∈ (rs.foldl readOne s).tr ↔ l.saved ∈ s.tr := by
  23   induction rs generalizing s with
  24   | nil => rfl
  25   | cons av rs ih => simpa only [List.foldl_cons,ih,read_save]
  26 
  27 theorem step_save (x : Public) (s : Acc) (e : Event) (l : Leaf) :
  28     l.saved ∈ (PVSim.Round23.step x s e).tr →
  29       l.saved ∈ s.tr ∨ ∃ m, e = .save m ∧ m.saved = l.saved := by
  30   cases e with
  31   | save m =>
  32     simp only [PVSim.Round23.step,List.mem_append,List.mem_singleton]
  33     intro h
  34     rcases h with h | h
  35     · exact Or.inl h
  36     · exact Or.inr ⟨m,rfl,h.symm⟩
  37   | opening m =>
  38     cases hit : s.table m.address with
  39     | none => simp [PVSim.Round23.step,hit,readOne,Leaf.saved,Leaf.install]
  40     | some v => simp [PVSim.Round23.step,hit,read_save]
  41   | «prefix» a d b =>
  42     intro h
  43     exact Or.inl ((reads_save _ _ l).mp h)
  44   | query f v p c o =>
  45     intro h
  46     exact Or.inl ((reads_save _ _ l).mp h)
  47 
  48 theorem events_save (x : Public) (s : Acc) (es : List Event) (l : Leaf)
  49     (hit : l.saved ∈ (es.foldl (PVSim.Round23.step x) s).tr) :
  50     l.saved ∈ s.tr ∨ ∃ m, .save m ∈ es ∧ m.saved = l.saved := by
  51   induction es generalizing s with
  52   | nil => exact Or.inl hit
  53   | cons e es ih =>
  54     rcases ih _ hit with prior | ⟨m,mem,eq⟩
  55     · rcases step_save x s e l prior with prior | ⟨m,eq,hm⟩
  56       · exact Or.inl prior
  57       · exact Or.inr ⟨m,by simp [eq],hm⟩
  58     · exact Or.inr ⟨m,List.mem_cons_of_mem _ mem,eq⟩
  59 
  60 /-- Visible metadata has a genuine structured saving leaf, but its address
  61 need not equal the opening annotation. Only saved metadata is transported. -/
  62 theorem visible_save (v : Invocation SRun) (l : Leaf)
  63     (structured : Round68.RunSavesStructured v.call.privateRun)
  64     (visible : Round56.Visible v l) :
  65     ∃ t m, Round49.Saved v.call.privateRun t m ∧
  66       m.instanceId = l.instanceId ∧ m.position = l.position ∧ m.label = l.label := by
  67   have hit := visible.2.2
  68   change l.saved ∈ (execute v.publicInput v.history v.call.privateRun.erase).tr at hit
  69   rcases events_save v.publicInput ⟨v.history.table,[],[],[],false⟩ _ l hit with h | ⟨m,mem,eq⟩
  70   · cases h
  71   obtain ⟨t,saved⟩ := Round68.erased_save _ structured m mem
  72   have metadata : m.instanceId = l.instanceId ∧ m.root = l.root ∧
  73       m.position = l.position ∧ m.label = l.label := by
  74     simpa [Leaf.saved] using eq
  75   exact ⟨t,m,saved,metadata.1,metadata.2.2.1,metadata.2.2.2⟩
  76 
  77 def StructuredVisits (H : Bytes → State) {O : Type} : VisitTrace.Trace SRun O → Prop
  78   | .done _ => True
  79   | .ask _ a next => StructuredVisits H (next (H a))
  80   | .visit _ _ call next =>
  81       Round68.RunSavesStructured call.privateRun ∧ StructuredVisits H next
  82 
  83 theorem structured_lift (H : Bytes → State) (origin : VisitTrace.Origin)
  84     (P : Program Bytes State O) (k : O → VisitTrace.Trace SRun R)
  85     (tail : StructuredVisits H (k (eval H P).2)) :
  86     StructuredVisits H (seq (lift origin P) k) := by
  87   induction P with
  88   | done o => exact tail
  89   | ask a next ih => exact ih (H a) tail
  90 
  91 theorem structured_seq (H : Bytes → State) (P : VisitTrace.Trace SRun O)
  92     (k : O → VisitTrace.Trace SRun R) (head : StructuredVisits H P)
  93     (tail : StructuredVisits H (k (eval H (VisitTrace.erase P)).2)) :
  94     StructuredVisits H (seq P k) := by
  95   induction P with
  96   | done o => exact tail
  97   | ask origin a next ih => exact ih (H a) head tail
  98   | visit x h call next ih => exact ⟨head.1,ih head.2 tail⟩
  99 
 100 theorem structured_invoke (H : Bytes → State)
 101     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 102     (honest : Round68.SavesStructured code) (seed : Seed) (x : Public) (h : History)
 103     (agree : TableAgrees H h.table) (k : Reply → History → VisitTrace.Trace SRun O)
 104     (tail : ∀ reply hh, TableAgrees H hh.table → StructuredVisits H (k reply hh)) :
 105     StructuredVisits H (invoke (code seed) x h k) := by
 106   unfold invoke
 107   apply structured_lift
 108   have good := track_agrees H (code seed x h) h agree
 109   have roots := honest seed x h H
 110   rw [complete_agrees H h.table agree] at roots
 111   rw [track_eval] at good ⊢
 112   exact ⟨roots,tail _ _ good⟩
 113 
 114 theorem structured_game (H : Bytes → State)
 115     (sample : Nat → Seed → Program Bytes State Public)
 116     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 117     (honest : Round68.SavesStructured code) (nc pc : Nat → Seed) (adv : Adversary)
 118     (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
 119     (agree : TableAgrees H h.table) :
 120     StructuredVisits H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
 121   induction adv generalizing j xs hs q h with
 122   | output f => trivial
 123   | hash a k ih =>
 124     exact ih (H a) j xs hs (q+1)
 125       ⟨put h.table a (H a),h.log++[(a,H a)],h.replies⟩ (agrees_put H h.table agree a)
 126   | prove x w k ih =>
 127     by_cases rel : LiteralProtocol.relation x w
 128     · rw [VisitTrace.game,if_pos rel]
 129       apply structured_invoke H code honest (pc j) x h agree
 130       intro reply hh good
 131       exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good
 132     · rw [VisitTrace.game,if_neg rel]
 133       exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies++[none]⟩ agree
 134   | prove_h i k ih =>
 135     unfold VisitTrace.game
 136     apply structured_lift
 137     have good := track_agrees H (sample i (nc j)) h agree
 138     rw [track_eval] at good ⊢
 139     apply structured_invoke H code honest (pc j) _ _ good
 140     intro reply hh good'
 141     exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good'
 142 
 143 theorem structured_member (H : Bytes → State) (T : VisitTrace.Trace SRun O)
 144     (good : StructuredVisits H T) (v : Invocation SRun)
 145     (member : v ∈ (VisitTrace.run H T).2.2.2) :
 146     Round68.RunSavesStructured v.call.privateRun := by
 147   induction T with
 148   | done o => cases member
 149   | ask origin a next ih => exact ih (H a) good member
 150   | visit x h call next ih =>
 151     rcases List.mem_cons.mp member with eq | mem
 152     · subst v; exact good.1
 153     · exact ih good.2 mem
 154 
 155 #print axioms read_save
 156 #print axioms reads_save
 157 #print axioms step_save
 158 #print axioms events_save
 159 #print axioms visible_save
 160 #print axioms structured_lift
 161 #print axioms structured_seq
 162 #print axioms structured_invoke
 163 #print axioms structured_game
 164 #print axioms structured_member
 165 end AspisRR.Round69
 166 end
```

