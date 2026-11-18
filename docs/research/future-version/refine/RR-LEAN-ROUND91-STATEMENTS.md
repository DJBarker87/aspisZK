# Round 91 — complete theorem statements and numbered proof sources

## AspisRR91AllOpeningCoverage.lean

```lean
   1: import AspisRR90FirstDefinerCases
   2: 
   3: /-! Obligation 5 audit. Same-instance label knowledge is not position coverage.
   4: No event, source predicate, or existing theorem is changed. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round91
   8: open FS FS2 AspisV8PairedCommitment
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisRR.Repaired AspisRR.Operational
  12: open PVSim.Round23 PVSim.Round23.Provenance
  13: open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
  14: open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  15: open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
  16: attribute [local instance] Classical.propDecidable
  17: 
  18: /-- Exact all-opening information consequence available from Round64. This
  19: keeps ONE candidate/instance/build/cut for every position, but does NOT claim
  20: Owned: the visible label's position/root/address have not been identified. -/
  21: theorem accepted_all_labels (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
  22:     (sample : Nat → Fin n → Program Bytes State Public)
  23:     (runs : Public → History → Law SRun)
  24:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  25:     (honest : Round89.HonestRunsClassified code)
  26:     (provider : ChronologicalProviderFixed n c code)
  27:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  28:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  29:     (coins : HonestIdeal.Coins) :
  30:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  31:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  32:     let z := VisitTrace.run H T
  33:     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  34:     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  35:     ¬ Round56.Reuse D z → ¬ Round56.Outside D z →
  36:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  37:     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun)
  38:       (id : CommitmentId) (t : Tree),
  39:       Round56.Candidate D z p q kind k v ∧
  40:       Round56.Instance v id t (committedRoot p kind) ∧
  41:       ∀ pos : Fin 22, ∃ j l, Round56.LeafRead z v j t l ∧
  42:         l.instanceId = id ∧ l.root = committedRoot p kind ∧
  43:         l.address = leaf p kind pos.val ∧
  44:         ∃ root, l.label ∈ labels (scan H T) (scan H T).length id root := by
  45:   intro G T z budget accepted noReuse noOutside noMissing noCollision
  46:   obtain ⟨p,q,kind,k,v,candidate,result⟩ :=
  47:     Round90.accepted_first_definer_cases H x0 iv n c Q sample runs code honest
  48:       provider law nc pc adv D coins budget accepted
  49:   rcases result with collision | ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,reuse,outside⟩
  50:   · exact False.elim (noCollision collision)
  51:   refine ⟨p,q,kind,k,v,id,t,candidate,⟨done,18,rootEvent,marker⟩,?_⟩
  52:   intro pos
  53:   obtain ⟨j,l,hi,hr,addr,mem,read,classified,cases⟩ := leaves pos.val pos.isLt
  54:   refine ⟨j,l,read,hi,hr,addr,?_⟩
  55:   rcases cases with reused | planted | known | missing
  56:   · exact False.elim (noReuse (reuse pos.val pos.isLt reused))
  57:   · exact False.elim (noOutside (outside pos.val pos.isLt planted))
  58:   · exact known
  59:   · exact False.elim (noMissing missing)
  60: 
  61: #print axioms accepted_all_labels
  62: end AspisRR.Round91
  63: end
```

## AspisRR91AcceptedPositions.lean

```lean
   1: import AspisRR69AcceptedPositions
   2: import AspisRR90FirstDefinerCases
   3: 
   4: /-! Accepted decoded path witness, retaining the deterministic decoder link.
   5: This proves no distinct-choice law, folded pullback or counting transport. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisRR.Round91
   9: open FS FS2 AspisV8PairedCommitment
  10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12: open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  13: open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  14: open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  15: open OraclePortAllSelectedRecoveryC6
  16: open AspisRR.Operational VisitTrace Round50 Round51 AspisOneTx Round69
  17: attribute [local instance] Classical.propDecidable
  18: 
  19: /-- Minimal all-opening interface in the complete accepted context. The
  20: selected invocation, build and decoded vector are retained simultaneously.
  21: No new charged event or honest-code clause is introduced. -/
  22: theorem accepted_positions (H : Bytes → State) (iv : State) (n c Q : Nat)
  23:     (sample : Nat → Fin n → Program Bytes State Public)
  24:     (runs : Public → History → Law SRun)
  25:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  26:     (honest : Round89.HonestRunsClassified code)
  27:     (provider : ChronologicalProviderFixed n c code)
  28:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  29:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  30:     (coins : HonestIdeal.Coins) :
  31:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  32:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  33:     let z := VisitTrace.run H T
  34:     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  35:     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  36:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  37:     ¬ Round67.DuplicateHonestLeaf z →
  38:     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  39:       Round56.Candidate D z p q kind k v ∧
  40:       ∃ (id : CommitmentId) (t : Tree),
  41:         Round56.Instance v id t (committedRoot p kind) ∧ Covered' z q kind id := by
  42:   intro G T z budget accepted noMissing noCollision noDuplicate
  43:   let J := Round56.oracle z
  44:   have sameRun : VisitTrace.run J T = z := Round37.replay_run T H
  45:   have replay : eval J (VisitTrace.erase T) = eval H (VisitTrace.erase T) := by
  46:     rw [← run_projection J T,← run_projection H T,sameRun]
  47:   have acceptedJ : RootSplit.ReusedAccept (Round47.own T)
  48:       (eval J (VisitTrace.erase T)) coins := by rw [replay]; exact accepted
  49:   have noCollJ : ¬ BinCombinedMerkleCollision.Coll iv Q (eval J (VisitTrace.erase T)) := by
  50:     rw [replay]
  51:     exact fun h => noCollision ((Round56.collision_actual iv Q T H).mpr h)
  52:   obtain ⟨p,q,kind,k,v,candidate⟩ := Round56.accepted_candidate D G H coins accepted
  53:   have candidateJ : Round56.Candidate D (VisitTrace.run J T) p q kind k v := by
  54:     rw [sameRun]; exact candidate
  55:   have good : WellFormedVisits J T := by
  56:     apply wellformed_seq J _ _ (wellformed_game J sample code honest.1.1.1.1 nc pc adv
  57:       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
  58:     apply wellformed_lift; trivial
  59:   have structured : StructuredVisits J T := by
  60:     apply structured_seq J _ _ (structured_game J sample code honest.1.1.2 nc pc adv
  61:       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
  62:     apply structured_lift; trivial
  63:   have invoked := List.mem_of_getElem? candidateJ.2.2.2.1
  64:   obtain ⟨coreP,coreParse,coreResult⟩ := Round90.accepted_drawn_invocation J iv n c Q
  65:     sample runs code honest provider law nc pc adv D coins budget acceptedJ
  66:   have sameParse : coreP = p := by
  67:     have out : (VisitTrace.run J T).2.1.1 = (eval J (VisitTrace.erase G)).2 := by
  68:       have same := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection J T)
  69:       simpa [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval] using same
  70:     have parsed := candidateJ.1
  71:     change AspisOneTx.parseSummed (VisitTrace.run J T).2.1.1.forgery.stored = some p at parsed
  72:     rw [out] at parsed
  73:     exact Option.some.inj (coreParse.symm.trans parsed)
  74:   subst coreP
  75:   have reused : committedRoot p kind ∈ Round47.own T (eval J (VisitTrace.erase T)) := by
  76:     change _ ∈ Round37.produced T Round47.drawn (eval J (VisitTrace.erase T))
  77:     rw [Round37.produced_at]
  78:     exact List.mem_flatMap.mpr ⟨v,invoked,candidateJ.2.2.2.2⟩
  79:   have built := (coreResult.resolve_left noCollJ) kind candidateJ.2.2.1 reused
  80:     v invoked candidateJ.2.2.2.2
  81:   have wf := (wellformed_member J T good v invoked).2
  82:   obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  83:   obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  84:   have included := operational_shared_log J n c sample runs code provider law nc pc adv
  85:     D AspisR33.dV_aspisR33 v invoked
  86:   have consistent : ∀ av ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun,
  87:       av.2 = J av.1 := fun av mem => FS.eval_consistent J _ av (included.subset mem)
  88:   have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
  89:   have accept : (eval J (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true := by
  90:     rw [← projection]; exact acceptedJ.1
  91:   obtain ⟨p',pathQueries,parsed,query,paths⟩ := paths_with_query D (VisitTrace.erase G) J accept
  92:   have out : (eval J (VisitTrace.erase G)).2 = z.2.1.1 := by
  93:     have projected := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection J T).symm
  94:     simpa only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval,sameRun] using projected
  95:   have parseEq : p' = p := by
  96:     apply Option.some.inj
  97:     rw [← parsed,out]
  98:     exact candidate.1
  99:   subst p'
 100:   have decoded : Round56.queries D z = some pathQueries := by
 101:     simpa only [Round56.queries,out,J] using query
 102:   have queryEq : pathQueries = q := Option.some.inj (decoded.symm.trans candidate.2.1)
 103:   subst pathQueries
 104:   have align (pos : Nat) (posBound : pos < 22) :
 105:       ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
 106:         Round55.BuildRoute b (BinMultiproof.slots 18 (index q kind pos)) (leaf p kind pos)
 107:           (inputTrace J ap (J (leaf p kind pos))) := by
 108:     obtain ⟨ap,root,reads⟩ := paths kind candidate.2.2.1 pos posBound
 109:     rw [← projection] at reads
 110:     have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos candidate.2.2.1 posBound).1
 111:     have route := Round55.build_alignment iv Q J (eval J (VisitTrace.erase T)) (FS.eval_consistent J _)
 112:       (budget J) v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
 113:       b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) ap
 114:       (by rw [← leafEq]; exact reads) (by rw [← leafEq]; exact root.trans rootEq.symm)
 115:     rw [← leafEq] at route
 116:     rcases route with route | bad
 117:     · exact ⟨ap,route⟩
 118:     · exact False.elim (noCollJ bad)
 119:   obtain ⟨ap0,route0⟩ := align 0 (by omega)
 120:   have heightEq : height = 18 := by
 121:     simpa only [BinMultiproof.slots_length] using
 122:       (Round55.route_positions v.publicInput v.history v.call.privateRun k id t _ b 0 route0 valid).1
 123:   subst height
 124:   refine ⟨p,q,kind,k,v,candidate,id,t,⟨done,18,rootEvent,marker⟩,?_⟩
 125:   intro pos
 126:   obtain ⟨ap,route⟩ := align pos.val pos.isLt
 127:   have aligned := Round55.opening_alignment J v.publicInput v.history v.call.privateRun
 128:     consistent k id t _ b valid (index q kind pos.val) (by
 129:       have bound := (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).isLt
 130:       change (if kind = 2 then (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val / 4
 131:         else (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
 132:       split <;> omega) _ _ route
 133:   obtain ⟨j,l,fallback,pole,commit,origin,mem,hi,hr,position,addr,label,event,received,owner⟩ := aligned.1
 134:   have readJ := Round90.actual_leaf_read J v.publicInput n c sample runs code honest.1.1.1.1 provider law
 135:     nc pc adv D k v candidateJ.2.2.2.1 j t l fallback pole commit origin event
 136:   have known : Round59.KnownLabel z.2.2.2 id l.label := by
 137:     rcases Round64.information_or_missing2 J G D p q kind k v id t j pos.val l
 138:       candidateJ ⟨done,18,rootEvent,marker⟩ acceptedJ.1 pos.isLt readJ hi hr addr with known | missing
 139:     · have result := (Round59.known_label_exact J T id l.label).mpr known
 140:       rw [sameRun] at result
 141:       exact result
 142:     · rw [sameRun] at missing
 143:       exact False.elim (noMissing missing)
 144:   obtain ⟨a,w,m,bound,hit,visible,mi,ml⟩ := known
 145:   have wmem : w ∈ (VisitTrace.run J T).2.2.2 := by
 146:     rw [sameRun]; exact List.mem_of_getElem? hit
 147:   obtain ⟨u,s,saved,si,sp,sl⟩ := visible_save w m
 148:     (structured_member J T structured w wmem) visible
 149:   have sLogged := (operational_shared_log J n c sample runs code provider law nc pc adv
 150:     D AspisR33.dV_aspisR33 w wmem).subset
 151:     (saved_log _ _ _ (wellformed_member J T good w wmem).2 u s saved)
 152:   have localRead := commit_logged v.publicInput v.history v.call.privateRun j t l
 153:     fallback pole commit origin event
 154:   rw [addr,received,← label] at localRead
 155:   have lLogged : (l.address,l.label) ∈ (eval J (VisitTrace.erase T)).1 :=
 156:     included.subset (by simpa only [addr] using localRead)
 157:   have sValue : s.label = J s.address := FS.eval_consistent J _ _ sLogged
 158:   have lValue : l.label = J l.address := by simpa only [addr] using label
 159:   have equalAddress : s.address = l.address := by
 160:     rcases recorded_equal_or_collision iv Q J (eval J (VisitTrace.erase T))
 161:       (FS.eval_consistent J _) (budget J) s.address l.address
 162:       (by simpa only [sValue] using sLogged)
 163:       (by simpa only [lValue] using lLogged)
 164:       (sValue.symm.trans ((sl.trans ml).trans lValue)) with eq | coll
 165:     · exact eq
 166:     · exact False.elim (noCollJ coll)
 167:   have savedOwner : Round49.Saved v.call.privateRun t l :=
 168:     ⟨fallback,pole,commit,origin,List.mem_of_getElem? event⟩
 169:   have coordinates := Round67.saved_coordinates z u t s l noDuplicate
 170:     ⟨w,List.mem_of_getElem? hit,saved⟩
 171:     ⟨v,List.mem_of_getElem? candidate.2.2.2.1,savedOwner⟩ equalAddress
 172:   have samePosition : s.position = l.position :=
 173:     congrArg (fun c : CommitmentId × Tree × Nat => c.2.2) coordinates
 174:   exact ⟨a,w,m,bound,hit,visible,mi,sp.symm.trans (samePosition.trans position)⟩
 175: 
 176: #print axioms accepted_positions
 177: end AspisRR.Round91
 178: end
```

## AspisRR91AcceptedCarrier.lean

```lean
   1: import AspisRR70CarrierTransport
   2: import AspisRR91AcceptedPositions
   3: 
   4: /-! The obligation-5 accepted witness on the raw coverage carrier. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round91
   8: open FS FS2 AspisV8PairedCommitment
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  12: open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  13: open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  14: open OraclePortAllSelectedRecoveryC6
  15: open AspisRR.Operational VisitTrace Round50 Round51 AspisOneTx
  16: attribute [local instance] Classical.propDecidable
  17: 
  18: open AspisRR.RootCoverage Round70
  19: attribute [local irreducible] Nat.choose
  20: 
  21: theorem accepted_carrier (H : Bytes → State) (iv : State) (n c Q : Nat)
  22:     (sample : Nat → Fin n → Program Bytes State Public)
  23:     (runs : Public → History → Law SRun)
  24:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  25:     (honest : Round89.HonestRunsClassified code)
  26:     (provider : ChronologicalProviderFixed n c code)
  27:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  28:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  29:     (coins : HonestIdeal.Coins) :
  30:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  31:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  32:     let z := VisitTrace.run H T
  33:     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  34:     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  35:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  36:     ¬ Round67.DuplicateHonestLeaf z →
  37:     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  38:       Round56.Candidate D z p q kind k v ∧
  39:       ∃ (id : CommitmentId) (t : Tree),
  40:         Round56.Instance v id t (committedRoot p kind) ∧
  41:           choice q ∈ covered 22 (pullback kind
  42:             (Round69.openedPositions z.2.2.2 z.2.2.2.length id)) := by
  43:   intro G T z budget accepted noMissing noCollision noDuplicate
  44:   obtain ⟨p,q,kind,k,v,candidate,id,t,inst,positions⟩ :=
  45:     Round91.accepted_positions H iv n c Q sample runs code honest provider law
  46:       nc pc adv D coins budget accepted noMissing noCollision noDuplicate
  47:   exact ⟨p,q,kind,k,v,candidate,id,t,inst,
  48:     (candidate_transport D z p q kind k v id candidate).2.mp positions⟩
  49: 
  50: #print axioms accepted_carrier
  51: end AspisRR.Round91
  52: end
```
