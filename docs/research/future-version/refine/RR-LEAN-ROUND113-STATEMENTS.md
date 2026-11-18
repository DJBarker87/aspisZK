# Round 113 complete line-numbered sources

All results are conditional authored operational-model mathematics.

## AspisRR113ChainReceipt.lean

```lean
   1: import AspisRR111Inclusion
   2:
   3: /-! Full actual Q22 receipts and symbolic scanner transport. -/
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round113
   7: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10: open AspisRR.Repaired Round77 Round98 Round102 Round110 Round111
  11: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  12: attribute [local irreducible] buildState
  13:
  14: /-- Only the eight symbolic blocks are transported; no concrete scanner is reduced. -/
  15: theorem scanner_raw (H : Bytes → State) (a : Bytes) (S : Finset (Fin 262144))
  16:     (inside : ScannerInside H (H a) S) :
  17:     RawScannerInside S (fun i => H (Fixed.challengeInput (chainState H a i.val))) := by
  18:   have states : ∀ n, QuerySampler.state SelectedTranscriptParams.params
  19:       (fun b => H b.toBytes) (H a) n = chainState H a n := by
  20:     intro n
  21:     induction n with
  22:     | zero => rfl
  23:     | succ n ih =>
  24:       simp only [QuerySampler.state,chainState,ih,advanceA,Addr.toBytes_ofBytes]
  25:       rfl
  26:   obtain ⟨xs,scan,covered⟩ := inside
  27:   refine ⟨xs,?_,covered⟩
  28:   unfold scanner QueryFirstRead.result at scan
  29:   rw [scanOut_first] at scan
  30:   · have blocks : QueryStateList.blocks SelectedTranscriptParams.params (fun b => H b.toBytes)
  31:         (QuerySampler.state SelectedTranscriptParams.params (fun b => H b.toBytes) (H a)) 8 =
  32:         List.ofFn (fun i : Fin 8 => H (Fixed.challengeInput (chainState H a i.val))) := by
  33:       simp only [QueryStateList.blocks,List.ofFn_eq_map,states,squeezeA,Addr.toBytes_ofBytes]
  34:       rfl
  35:     rwa [blocks] at scan
  36:   · simp only [QueryStateList.advances,List.length_map,List.length_range,le_refl]
  37:
  38: /-- Acceptance logs all eight squeezes and all seven inter-block advances,
  39: including those after the bounded scanner has already succeeded. -/
  40: theorem accepted_logged_chain (D : LiteralByteProtocol.Decoder) (P : Prover)
  41:     (H : Bytes → State) (accepted : (AspisR33.Run.run40 D P H).2.2 = true) :
  42:     ∃ (x : Public) (a : Bytes), Round84.Frame x .opening a ∧
  43:       ChainReceipt a (fun i => chainState H a i.val)
  44:         (fun i => H (Fixed.challengeInput (chainState H a i.val)))
  45:         ((AspisR33.Run.run40 D P H).1,()) ∧
  46:       ∀ i : Fin 8, actualQueryInput D H (AspisR33.Run.input P H) i.val =
  47:         Fixed.challengeInput (chainState H a i.val) := by
  48:   obtain ⟨c,word,b,initial,payload,recorded⟩ := accepted_prefix D P H accepted
  49:   let x := (AspisR33.Run.input P H).statement
  50:   let pay := fun r => (b r).val
  51:   let a := buildAddress H x c pay 64
  52:   have start : H a = buildState H x c pay 64 := buildAddress_state H x c pay 64
  53:   have states : ∀ n, n ≤ 7 → queryState D H x (AspisR33.Run.input P H).proof (b 31) n =
  54:       chainState H a n := by
  55:     intro n
  56:     induction n with
  57:     | zero => intro _; rw [query_state_build D H _ _ c word b initial payload 0 (by omega)]; exact start.symm
  58:     | succ n ih =>
  59:       intro hn
  60:       change H ((advanceA _ (queryState D H x (AspisR33.Run.input P H).proof (b 31) n)).toBytes) = _
  61:       rw [advanceA,Addr.toBytes_ofBytes,ih (by omega)]
  62:       rfl
  63:   obtain ⟨_,_,p,q,ii,hp,hq,_,_,_⟩ := AspisR33.accepted_detailsSR33 _ _ _ H
  64:     (AspisR33.Run.accepted40 D P H accepted)
  65:   have aligned := (AspisOneTx.parsedS _ _ p hp).2.2.1
  66:   rw [AspisR33.Run.reached_take33] at aligned
  67:   obtain ⟨_,_,_,_,rows⟩ := aligned
  68:   obtain ⟨msg,challenge,row,wire⟩ := rows 31 (by omega) (by omega)
  69:   obtain ⟨c',atRow⟩ := OraclePortReachedRootsC6.erased_index D P H 31 (by omega)
  70:   have eqMsg := congrArg Prod.fst (Option.some.inj (atRow.symm.trans row))
  71:   rw [payload 31 (by omega) (by omega)] at eqMsg
  72:   have payEq : (b 31).val = framed (slice p.wire 8007 2048) := by
  73:     rw [TranscriptView.Message.payload.inj eqMsg,wire]
  74:     rfl
  75:   have wireLen := AspisOneTx.parsedSummed_length _ _ (AspisOneTx.parsedS _ _ p hp).1
  76:   have rawLen : (slice p.wire 8007 2048).length = 2048 := by
  77:     simp only [slice,List.length_take,List.length_drop]
  78:     omega
  79:   have absorb : a = RawTranscriptFrameBytes.absorb (buildState H x c pay 63) 31 (b 31).val := by
  80:     rw [show a = buildAddress H x c pay 64 from rfl,buildAddress]
  81:     rfl
  82:   have frame : Round84.Frame x .opening a := by
  83:     rw [absorb,payEq]
  84:     simpa only [framed,rawLen,show le32 2048 = RawTranscriptFrameBytes.lengthBytes 2048 from rfl] using
  85:       Round87.opening_framed x (buildState H x c pay 63) 31 2048 _ rfl rawLen
  86:   refine ⟨x,a,frame,⟨?_,?_,?_⟩,?_⟩
  87:   · simpa only [chainState,start] using recorded _ (buildAddress_mem H x c pay 64)
  88:   · intro i
  89:     have read := actual_row_inclusion D P H 31 (by omega) _
  90:       (query_advance_read D H x (AspisR33.Run.input P H).proof (b 31)
  91:         (payload 31 (by omega) (by omega)) i.val (by omega))
  92:     rw [states _ (by omega)] at read
  93:     exact read
  94:   · intro i
  95:     have read := actual_row_inclusion D P H 31 (by omega) _
  96:       (query_squeeze_read D H x (AspisR33.Run.input P H).proof (b 31)
  97:         (payload 31 (by omega) (by omega)) i.val i.isLt)
  98:     rwa [states _ (by omega)] at read
  99:   · intro i
 100:     have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
 101:       simp only [queryPayload,payload 31 (by omega) (by omega)]
 102:     unfold actualQueryInput
 103:     rw [same,states _ (by omega)]
 104:
 105: #print axioms scanner_raw
 106: #print axioms accepted_logged_chain
 107: end AspisRR.Round113
 108: end
```

## AspisRR113ChronologicalEvent.lean

```lean
   1: import AspisRR113ChainReceipt
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round113
   6: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9: open AspisV8R19.OracleResampling
  10: open AspisRR.Repaired AspisRR.VisitTrace Round102 Round110 Round111
  11: open PVSim.Round23 PVSim.Round23.Provenance
  12: attribute [local instance] Classical.propDecidable
  13:
  14: /-- Prefix-only absorb selection. The witness contains only logged producers,
  15: frames and the current address; no current answer or scanner result. -/
  16: def AbsorbAt (f : Round105.Prefix) (s : Round105.Selection) (a : Bytes) : Prop :=
  17:   ∃ (x : Public) (k : Round84.Kind) (states : Nat → State),
  18:     Round84.Frame x k a ∧ k ≠ .advance ∧ (a,states 0) ∈ f.log ∧
  19:     (∀ n, n < s.block.val → (Fixed.advanceInput (states n),states (n+1)) ∈ f.log) ∧
  20:     f.address = Fixed.challengeInput (states s.block.val)
  21:
  22: def selectedAbsorb (f : Round105.Prefix) (s : Round105.Selection) : Bytes :=
  23:   if h : ∃ a, AbsorbAt f s a then Classical.choose h else []
  24:
  25: theorem selectedAbsorb_spec (f : Round105.Prefix) (s : Round105.Selection)
  26:     (eligible : Eligible' f s) : AbsorbAt f s (selectedAbsorb f s) := by
  27:   obtain ⟨x,a,k,states,frame,na,start,steps,address⟩ := eligible.2
  28:   have existsA : ∃ a, AbsorbAt f s a := ⟨a,x,k,states,frame,na,start,steps,address⟩
  29:   simp only [selectedAbsorb,dif_pos existsA]
  30:   exact Classical.choose_spec existsA
  31:
  32: /-- Cache obtained by the actual chronological prefix, including repeated reads. -/
  33: def prefixTable (log : List (Bytes × State)) : Table Bytes State :=
  34:   log.foldl (fun t av => put t av.1 av.2) emptyTable
  35:
  36: theorem prefixTable_absent (log : List (Bytes × State)) (a : Bytes)
  37:     (absent : ∀ value, (a,value) ∉ log) : prefixTable log a = none := by
  38:   have fold : ∀ (xs : List (Bytes × State)) (t : Table Bytes State),
  39:       (∀ value, (a,value) ∉ xs) → t a = none →
  40:       xs.foldl (fun t av => put t av.1 av.2) t a = none := by
  41:     intro xs
  42:     induction xs with
  43:     | nil => intro t _ ht; exact ht
  44:     | cons av xs ih =>
  45:       intro t no ht
  46:       apply ih (put t av.1 av.2) (fun v h => no v (List.mem_cons_of_mem _ h))
  47:       have ne : a ≠ av.1 := by
  48:         intro eq
  49:         exact no av.2 (by rw [eq]; exact List.mem_cons_self)
  50:       simp only [put,if_neg ne,ht]
  51:   exact fold log emptyTable absent rfl
  52:
  53: /-- Paid origins, or the ONE existing final slot at its exact chronological
  54: index. This definition does not assert a stopping-time or probability law. -/
  55: def PaidOrFinal (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  56:     (T : Trace SRun (Outcome × Bool)) (j : Nat) (f : Round72.QueryCut) : Prop :=
  57:   (f.origin = .adversary ∨ f.origin = .sampler) ∨
  58:     (j = finalIndex D (run H T) ∧ f.origin = .verifier ∧ f.beforeCalls = (run H T).2.2.2)
  59:
  60: /-- E'_j at the chronological query j. The full logged-chain, all-eight
  61: initial absence, read budget and no-Collision conditions remain INSIDE the
  62: Round102 event, together with the selected owner's raw scanner containment. -/
  63: def E'_j (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
  64:     (H : Bytes → State) (T : Trace SRun (Outcome × Bool)) (j : Nat) : Prop :=
  65:   ∃ (f : Round72.QueryCut) (s : Round105.Selection),
  66:     (Round72.cuts H T [] [])[j]? = some f ∧ f.beforeLog.length = j ∧
  67:     selector (Round105.prefixOfCut f) = some s ∧
  68:     Eligible' (Round105.prefixOfCut f) s ∧ PaidOrFinal D H T j f ∧
  69:     ChainScannerEvent iv Q f.beforeLog (prefixTable f.beforeLog)
  70:       (selectedAbsorb (Round105.prefixOfCut f) s)
  71:       (RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val)))
  72:       ((run H T).1.drop j,())
  73:
  74: /-- The prefix-selected absorb equals any clean logged chain at its selected
  75: coordinate. All parameters here are deterministic receipts, not new game premises. -/
  76: theorem selectedAbsorb_eq (H : Bytes → State) (iv : State) (Q : Nat)
  77:     (log : List (Bytes × State)) (f : Round72.QueryCut) (s : Round105.Selection)
  78:     (sub : ∀ av ∈ f.beforeLog, av ∈ log)
  79:     (consistent : ∀ av ∈ log, av.2 = H av.1)
  80:     (budget : firstReads emptyTable log ≤ Q)
  81:     (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
  82:     (eligible : Eligible' (Round105.prefixOfCut f) s)
  83:     (x : Public) (a : Bytes) (frame : Round84.Frame x .opening a)
  84:     (receipt : ChainReceipt a (fun i => chainState H a i.val)
  85:       (fun i => H (Fixed.challengeInput (chainState H a i.val))) (log,()))
  86:     (address : f.address = Fixed.challengeInput (chainState H a s.block.val)) :
  87:     selectedAbsorb (Round105.prefixOfCut f) s = a ∧
  88:       selectedStart (Round105.prefixOfCut f) s = H a := by
  89:   obtain ⟨y,k,states,fr,na,start,steps,addr⟩ :=
  90:     selectedAbsorb_spec (Round105.prefixOfCut f) s eligible
  91:   have cp : ∀ av ∈ f.beforeLog, av.2 = H av.1 := fun av mem => consistent av (sub av mem)
  92:   have eq := prefixChain_states H f.beforeLog cp _ states s.block.val start steps
  93:   have read (b : Bytes) (v : State) (mem : (b,v) ∈ log) : Read log b :=
  94:     List.mem_map.mpr ⟨_,mem,rfl⟩
  95:   have ab := (chain_overlap_prefix H iv Q (log,()) consistent budget noColl y x _ a k .opening
  96:     fr frame na (by intro h; cases h) (read _ _ (sub _ start)) (read _ _ receipt.1)
  97:     s.block.val s.block.val s.block.isLt s.block.isLt
  98:     (fun n hn => by rw [← eq n (by omega)]; exact read _ _ (sub _ (steps n hn)))
  99:     (fun n hn => read _ _ (receipt.2.1 ⟨n,by omega⟩))
 100:     (by rw [← eq _ (le_refl _),← addr]; exact address)).1
 101:   have canonical : ChainStart log f.address s.block.val (H a) :=
 102:     ⟨x,a,.opening,chainState H a,frame,(by intro h; cases h),receipt.1,
 103:       (fun n hn => receipt.2.1 ⟨n,by omega⟩),address,rfl⟩
 104:   obtain ⟨xx,aa,kk,ss,ff,nn,rr,st,ad,se⟩ := selectedStart_spec (Round105.prefixOfCut f) s eligible
 105:   have picked : ChainStart log f.address s.block.val (selectedStart (Round105.prefixOfCut f) s) :=
 106:     ⟨xx,aa,kk,ss,ff,nn,sub _ rr,(fun n hn => sub _ (st n hn)),ad,se⟩
 107:   exact ⟨ab,chainStart_unique H iv Q (log,()) log (fun _ h => h) consistent budget noColl
 108:     f.address s.block _ _ picked canonical⟩
 109:
 110: #print axioms selectedAbsorb_spec
 111: #print axioms prefixTable_absent
 112: #print axioms selectedAbsorb_eq
 113: end AspisRR.Round113
 114: end
```

## AspisRR113Inclusion.lean

```lean
   1: import AspisRR113ChronologicalEvent
   2:
   3: /-! Prefix-only selection with unconditional chosen-chain coverage under the
   4: existing accepted operational-model premises. No probability bound is claimed. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round113
   8: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  12: open PVSim.Round23 PVSim.Round23.Provenance
  13: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  14: open Round77 Round51 Round102 Round110 Round111
  15: attribute [local instance] Classical.propDecidable
  16:
  17: /-- Canonical full chain in the replay oracle of the same observation. -/
  18: theorem observed_logged_chain (H : Bytes → State) (G : Trace SRun Outcome)
  19:     (D : LiteralByteProtocol.Decoder) :
  20:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  21:     let z := run H T
  22:     (eval H (erase T)).2.2 = true →
  23:     ∃ (x : Public) (a : Bytes), Round84.Frame x .opening a ∧
  24:       ChainReceipt a (fun i => chainState (Round56.oracle z) a i.val)
  25:         (fun i => Round56.oracle z (Fixed.challengeInput (chainState (Round56.oracle z) a i.val)))
  26:         (z.1,()) ∧
  27:       ∀ i : Fin 8, actualQueryInput D (Round56.oracle z) z.2.1.1.forgery i.val =
  28:         Fixed.challengeInput (chainState (Round56.oracle z) a i.val) := by
  29:   intro T z accepted
  30:   let J := Round56.oracle z
  31:   have sameRun : run J T = z := Round37.replay_run T H
  32:   have proj := run_projection J T
  33:   rw [sameRun] at proj
  34:   let P := erase G
  35:   let F := forgeryProgram P
  36:   have full : AspisR33.Run.run40 D F J = (z.1,(z.2.1.1.forgery,z.2.1.2)) := by
  37:     rw [AspisRR.Round51.accepted_projection]
  38:     rw [← erase_experiment]
  39:     exact congrArg (fun r => (r.1,(r.2.1.forgery,r.2.2))) proj.symm
  40:   have inputEq : AspisR33.Run.input F J = z.2.1.1.forgery := by
  41:     have out : (eval J P).2 = z.2.1.1 := by
  42:       have h := congrArg (fun r => r.2.1) proj.symm
  43:       simpa only [T,erase_experiment,AspisRR.experiment,eval_bind,eval,P] using h
  44:     simpa only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval,out]
  45:   have acceptJ : (AspisR33.Run.run40 D F J).2.2 = true := by
  46:     rw [full]
  47:     exact (congrArg (fun r => r.2.2) (run_projection H T)).trans accepted
  48:   obtain ⟨x,a,frame,receipt,addresses⟩ := accepted_logged_chain D F J acceptJ
  49:   exact ⟨x,a,frame,by simpa only [full] using receipt,by simpa only [inputEq] using addresses⟩
  50:
  51: /-- Recover the existing ONE final slot's chronological index from the
  52: all-eight earliest witness; this asserts no probability law. -/
  53: theorem earliest_finalIndex (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  54:     (T : Trace SRun (Outcome × Bool)) (j : Nat) (f : Round72.QueryCut)
  55:     (atCut : (Round72.cuts H T [] [])[j]? = some f) (d : Fin 8)
  56:     (address : f.address = actualQueryInput D (Round56.oracle (run H T)) (run H T).2.1.1.forgery d.val)
  57:     (earliest : ∀ block : Fin 8, ∀ b, b < j → ∀ value,
  58:       (run H T).1[b]? ≠ some (actualQueryInput D (Round56.oracle (run H T))
  59:         (run H T).2.1.1.forgery block.val,value)) : finalIndex D (run H T) = j := by
  60:   have logAt : (run H T).1[j]? = some (f.address,f.answer) := by
  61:     rw [← Round72.cuts_log H T [] [],List.getElem?_map,atCut]
  62:     rfl
  63:   obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp logAt
  64:   unfold finalIndex
  65:   apply (List.findIdx_eq bound).mpr
  66:   constructor
  67:   · simp only [hit,decide_eq_true_eq]
  68:     exact ⟨d,address⟩
  69:   · intro b before
  70:     simp only [decide_eq_false_iff_not]
  71:     rintro ⟨block,eq⟩
  72:     have atB := List.getElem?_eq_getElem (Nat.lt_trans before bound)
  73:     exact earliest block b before ((run H T).1[b]).2 (by
  74:       rw [atB]
  75:       congr 1
  76:       exact Prod.ext eq rfl)
  77:
  78: /-- The accepted reused event off the same five charged events is contained
  79: in the chronological union of E'_j. No candidate or new law is a premise. -/
  80: theorem accepted_E_prime_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
  81:     (n c Q Q_H Q_S : Nat)
  82:     (sample : Nat → Fin n → Program Bytes State Public)
  83:     (runs : Public → History → Law SRun)
  84:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  85:     (provider : ChronologicalProviderFixed n c code)
  86:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  87:     (sourceBudget : Round71.SourceOpeningBudget code)
  88:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  89:     (coins : HonestIdeal.Coins) :
  90:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  91:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  92:     let z := run H T
  93:     Round95.HonestRunsClassified code z.2.2.2 →
  94:     (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
  95:     RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
  96:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  97:     ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
  98:     (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
  99:     ∃ j, E'_j D iv Q H T j := by
 100:   intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
 101:     hashBudget samplerTotal
 102:   obtain ⟨p,q,kind,k,v,candidate⟩ := Round56.accepted_candidate D G H coins accepted
 103:   obtain ⟨d,i,j,f,s,atCut,address,len,allFresh,family,count,slot,slotEq,selected,sameBlock,event,cap⟩ :=
 104:     Round111.earliest_E_i_inclusion H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
 105:       nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
 106:       hashBudget samplerTotal p q kind k v candidate
 107:   obtain ⟨ff,ss,slotEq',choice,eligible,inside⟩ := event
 108:   have feq : ff = f := Option.some.inj (slotEq'.symm.trans slotEq)
 109:   subst ff
 110:   have seq : ss = s := Option.some.inj (choice.symm.trans selected)
 111:   subst ss
 112:   let J := Round56.oracle z
 113:   have sameRun : run J T = z := Round37.replay_run T H
 114:   have proj := run_projection J T
 115:   rw [sameRun] at proj
 116:   have consistent : ∀ av ∈ z.1, av.2 = J av.1 := by
 117:     intro av mem
 118:     apply FS.eval_consistent J (erase T) av
 119:     rw [← congrArg Prod.fst proj]
 120:     exact mem
 121:   have total : firstReads emptyTable z.1 ≤ Q := by
 122:     rw [congrArg Prod.fst (run_projection H T)]
 123:     exact budget H
 124:   obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
 125:   have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
 126:   have sub : ∀ av ∈ f.beforeLog, av ∈ z.1 := by
 127:     intro av mem
 128:     rw [whole]
 129:     exact List.mem_append_left _ mem
 130:   obtain ⟨x,a,frame,receipt,addresses⟩ := observed_logged_chain H G D accepted.1
 131:   have eqs := selectedAbsorb_eq J iv Q z.1 f s sub consistent total noCollision eligible x a frame receipt
 132:     (by rw [sameBlock]; exact address.trans (addresses d))
 133:   have paidFinal : PaidOrFinal D H T j f := by
 134:     rcases slot with paid | ⟨last,origin,inventory⟩
 135:     · left
 136:       have mem := (List.mem_filter.mp (List.mem_of_getElem? paid)).2
 137:       simpa only [Round75.paid,decide_eq_true_eq] using mem
 138:     · exact Or.inr ⟨(earliest_finalIndex D H T j f atCut d address allFresh).symm,origin,inventory⟩
 139:   have fresh : ∀ block : Fin 8, prefixTable f.beforeLog
 140:       (Fixed.challengeInput (chainState J a block.val)) = none := by
 141:     intro block
 142:     apply prefixTable_absent
 143:     intro value mem
 144:     obtain ⟨b,hb,hit⟩ := List.mem_iff_getElem.mp mem
 145:     apply allFresh block b (by omega) value
 146:     rw [addresses block]
 147:     rw [whole,List.getElem?_append_left hb]
 148:     exact List.getElem?_eq_some_iff.mpr ⟨hb,hit⟩
 149:   have raw : RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val))
 150:       (fun block => J (Fixed.challengeInput (chainState J a block.val))) := by
 151:     apply scanner_raw
 152:     rwa [← eqs.2]
 153:   have recombine : f.beforeLog ++ z.1.drop j = z.1 := by
 154:     rw [whole,← len,List.drop_left]
 155:   refine ⟨j,f,s,atCut,len,selected,eligible,paidFinal,?_⟩
 156:   rw [eqs.1]
 157:   refine ⟨(fun block => chainState J a block.val),
 158:     (fun block => J (Fixed.challengeInput (chainState J a block.val))),?_,fresh,?_,?_,raw⟩
 159:   · change ChainReceipt a (fun block => chainState J a block.val)
 160:       (fun block => J (Fixed.challengeInput (chainState J a block.val)))
 161:       (f.beforeLog ++ z.1.drop j,())
 162:     rw [recombine]
 163:     exact receipt
 164:   · change firstReads emptyTable (f.beforeLog ++ z.1.drop j) ≤ Q
 165:     rw [recombine]
 166:     exact total
 167:   · change ¬ BinCombinedMerkleCollision.Coll iv Q (f.beforeLog ++ z.1.drop j,())
 168:     rw [recombine]
 169:     exact noCollision
 170:
 171: #print axioms observed_logged_chain
 172: #print axioms earliest_finalIndex
 173: #print axioms accepted_E_prime_inclusion
 174: end AspisRR.Round113
 175: end
```
