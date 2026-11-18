# Round 111 complete line-numbered sources

All results are conditional authored operational-model mathematics.

## AspisRR111CandidateScanner.lean

```lean
   1: import AspisRR111PrefixScanner
   2: 
   3: /-! All root kinds at the same actual query cut. This reuses the accepted
   4: Round103 decoder; it does not identify the selector's guessed block. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round111
   8: open FS FS2 FS2.Duplex AspisR1
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisRR.Repaired AspisRR.VisitTrace Round77 Round51
  12: open PVSim.Round23 PVSim.Round23.Provenance
  13: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  14: attribute [local instance] Classical.propDecidable
  15: 
  16: /-- At an actual candidate coordinate, decode ALL root kinds in that cut's
  17: strict prefix. The address and cut are local deterministic interfaces, not
  18: assumptions exported by the earliest-cut residual theorem. -/
  19: theorem candidate_cut_scanner (H : Bytes → State) (G : Trace SRun Outcome)
  20:     (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
  21:     (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun) :
  22:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  23:     let z := run H T
  24:     (eval H (erase T)).2.2 = true →
  25:     Round56.Candidate D z p q kind k v →
  26:     firstReads emptyTable z.1 ≤ Q → ¬ Round56.Collision iv Q z →
  27:     ∀ (j : Nat) (f : Round72.QueryCut), (Round72.cuts H T [] [])[j]? = some f →
  28:     ∀ d : Fin 8,
  29:       f.address = actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val →
  30:     ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
  31:     ChainInside (Round56.oracle z) f.beforeLog f.address d.val S := by
  32:   intro T z accepted candidate budget noCollision j f atCut d address S covered
  33:   let J := Round56.oracle z
  34:   have sameRun : run J T = z := Round37.replay_run T H
  35:   have proj := run_projection J T
  36:   rw [sameRun] at proj
  37:   let P := erase G
  38:   let F := forgeryProgram P
  39:   have full : AspisR33.Run.run40 D F J = (z.1,(z.2.1.1.forgery,z.2.1.2)) := by
  40:     rw [AspisRR.Round51.accepted_projection]
  41:     rw [← erase_experiment]
  42:     exact congrArg (fun r => (r.1,(r.2.1.forgery,r.2.2))) proj.symm
  43:   have inputEq : AspisR33.Run.input F J = z.2.1.1.forgery := by
  44:     have out : (eval J P).2 = z.2.1.1 := by
  45:       have h := congrArg (fun r => r.2.1) proj.symm
  46:       simpa only [T,erase_experiment,AspisRR.experiment,eval_bind,eval,P] using h
  47:     simpa only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval,out]
  48:   have acceptJ : (AspisR33.Run.run40 D F J).2.2 = true := by
  49:     rw [full]
  50:     have ph := run_projection H T
  51:     exact (congrArg (fun r => r.2.2) ph).trans accepted
  52:   obtain ⟨_,_,p',q',ii,hp,hq,_,_,_⟩ := AspisR33.accepted_detailsSR33 _ _ _ J
  53:     (AspisR33.Run.accepted40 D F J acceptJ)
  54:   have psame : p' = p := by
  55:     apply Option.some.inj
  56:     have parse := (AspisOneTx.parsedS _ _ p' hp).1
  57:     rw [inputEq] at parse
  58:     exact parse.symm.trans candidate.1
  59:   subst p'
  60:   have qsame : q' = q := by
  61:     apply Option.some.inj
  62:     have decoded : Round56.queries D z = some q' := by
  63:       simpa only [Round56.queries,J,← inputEq] using hq
  64:     exact decoded.symm.trans candidate.2.1
  65:   subst q'
  66:   obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  67:   have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
  68:   have decoded := accepted_prefix_scanner D F J iv Q acceptJ p q hp hq
  69:     (by rw [full]; exact budget) (by rw [full]; exact noCollision)
  70:     d.val d.isLt f.beforeLog tail f.answer
  71:     (by rw [full,inputEq]; simpa only [address] using whole) S covered
  72:   simpa only [inputEq,address] using decoded
  73: 
  74: #print axioms candidate_cut_scanner
  75: end AspisRR.Round111
  76: end
```

## AspisRR111Inclusion.lean

```lean
   1: import AspisRR111CandidateScanner
   2: import AspisRR111SelectedScanner
   3: 
   4: /-! Prefix-only selection with unconditional chosen-chain coverage under the
   5: existing accepted operational-model premises. No probability bound is claimed. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisRR.Round111
   9: open FS FS2 AspisV8PairedCommitment AspisR1
  10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12: open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  13: open PVSim.Round23 PVSim.Round23.Provenance
  14: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  15: attribute [local instance] Classical.propDecidable
  16: 
  17: /-- Every accepted reused candidate off the five charged events belongs
  18: to E_i at its earliest cut, in the paid family or the ONE final slot.
  19: All operational-model premises are unchanged from round 110. -/
  20: theorem earliest_E_i_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
  21:     (n c Q Q_H Q_S : Nat)
  22:     (sample : Nat → Fin n → Program Bytes State Public)
  23:     (runs : Public → History → Law SRun)
  24:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  25:     (provider : ChronologicalProviderFixed n c code)
  26:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  27:     (sourceBudget : Round71.SourceOpeningBudget code)
  28:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  29:     (coins : HonestIdeal.Coins) :
  30:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  31:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  32:     let z := run H T
  33:     Round95.HonestRunsClassified code z.2.2.2 →
  34:     (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
  35:     RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
  36:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  37:     ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
  38:     (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
  39:     ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  40:       Round56.Candidate D z p q kind k v →
  41:       ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (chosen : Round105.Selection),
  42:         (Round72.cuts H T [] [])[j]? = some f ∧
  43:         f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
  44:         f.beforeLog.length = j ∧
  45:         (∀ block : Fin 8, ∀ b, b < j → ∀ value,
  46:           z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
  47:         i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
  48:         ((Round75.paid H T)[i]? = some f ∨
  49:           (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
  50:         slotCut D H T i = some f ∧
  51:         Round110.selector (Round105.prefixOfCut f) = some chosen ∧ chosen.block = d ∧
  52:         E_i D H T i ∧
  53:         (Round73.opened f (chosen.owner.2.1,chosen.kind.val)).card ≤
  54:           264 * Round71.k f.beforeCalls f.beforeCalls.length chosen.owner.2.1 := by
  55:   intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
  56:     hashBudget samplerTotal p q kind k v candidate
  57:   obtain ⟨d,i,j,f,chosen,atCut,address,len,allFresh,selected,program,family,count,slot,
  58:     sameBlock,eligible,rootEq,inventory,available,choice,covered,rawS,cap⟩ :=
  59:     Round110.earliest_chosen_coverage H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
  60:       nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
  61:       hashBudget samplerTotal p q kind k v candidate
  62:   have slotEq := slotCut_eq D H T i j f atCut d address allFresh slot
  63:   let J := Round56.oracle z
  64:   have inside : ChainInside J f.beforeLog f.address chosen.block.val
  65:       (Round73.opened f (chosen.owner.2.1,chosen.kind.val)) := by
  66:     rw [sameBlock]
  67:     exact candidate_cut_scanner H G D iv Q p q kind k v accepted.1 candidate
  68:       (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
  69:       noCollision j f atCut d address _ covered
  70:   have sameRun : run J T = z := Round37.replay_run T H
  71:   have proj := run_projection J T
  72:   rw [sameRun] at proj
  73:   have consistent : ∀ av ∈ z.1, av.2 = J av.1 := by
  74:     intro av mem
  75:     apply FS.eval_consistent J (erase T) av
  76:     rw [← congrArg Prod.fst proj]
  77:     exact mem
  78:   obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  79:   have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
  80:   have scanned := selected_scanner_inside J iv Q (z.1,()) f chosen
  81:     (fun av mem => by rw [whole]; exact List.mem_append_left _ mem)
  82:     consistent (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
  83:     noCollision eligible inside
  84:   exact ⟨d,i,j,f,chosen,atCut,address,len,allFresh,family,count,slot,slotEq,selected,sameBlock,
  85:     ⟨f,chosen,slotEq,selected,eligible,scanned⟩,cap⟩
  86: 
  87: #print axioms earliest_E_i_inclusion
  88: end AspisRR.Round111
  89: end
```

## AspisRR111IndexedEvent.lean

```lean
   1: import AspisRR111Scanner
   2: 
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round111
   6: open FS FS2 AspisV8PairedCommitment AspisR1
   7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9: open AspisRR.Repaired AspisRR.VisitTrace
  10: open PVSim.Round23 PVSim.Round23.Provenance
  11: attribute [local instance] Classical.propDecidable
  12: 
  13: /-- Earliest occurrence among the final proof's eight actual Q22 addresses.
  14: This is deterministic data selection; it asserts no stopping-time law. -/
  15: def finalIndex (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Nat :=
  16:   z.1.findIdx (fun av => decide (∃ d : Fin 8,
  17:     av.1 = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val))
  18: 
  19: /-- One cut per paid index, and ONE final slot. Out-of-family indices fail.
  20: The final slot uses the same earliest Q22 index, never a union over cuts. -/
  21: def slotCut (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  22:     (T : Trace SRun (Outcome × Bool)) (i : Nat) : Option Round72.QueryCut :=
  23:   match (Round75.paid H T)[i]? with
  24:   | some f => some f
  25:   | none => if i = (Round75.paid H T).length then
  26:       ((Round72.cuts H T [] [])[finalIndex D (run H T)]?).filter
  27:         (fun f => decide (f.origin = .verifier ∧ f.beforeCalls = (run H T).2.2.2)) else none
  28: 
  29: /-- The final selector recovers the already-proved earliest cut. -/
  30: theorem slotCut_eq (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  31:     (T : Trace SRun (Outcome × Bool)) (i j : Nat) (f : Round72.QueryCut)
  32:     (atCut : (Round72.cuts H T [] [])[j]? = some f)
  33:     (d : Fin 8)
  34:     (address : f.address = Round77.actualQueryInput D (Round56.oracle (run H T))
  35:       (run H T).2.1.1.forgery d.val)
  36:     (earliest : ∀ block : Fin 8, ∀ b, b < j → ∀ value,
  37:       (run H T).1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle (run H T))
  38:         (run H T).2.1.1.forgery block.val,value))
  39:     (slot : (Round75.paid H T)[i]? = some f ∨
  40:       (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧
  41:         f.beforeCalls = (run H T).2.2.2)) : slotCut D H T i = some f := by
  42:   rcases slot with paid | ⟨last,origin,inventory⟩
  43:   · simp only [slotCut,paid]
  44:   · subst i
  45:     have logAt : (run H T).1[j]? = some (f.address,f.answer) := by
  46:       rw [← Round72.cuts_log H T [] [],List.getElem?_map,atCut]
  47:       rfl
  48:     obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp logAt
  49:     have indexEq : finalIndex D (run H T) = j := by
  50:       unfold finalIndex
  51:       apply (List.findIdx_eq bound).mpr
  52:       constructor
  53:       · simp only [hit,decide_eq_true_eq]
  54:         exact ⟨d,address⟩
  55:       · intro b before
  56:         simp only [decide_eq_false_iff_not]
  57:         rintro ⟨block,eq⟩
  58:         have atB := List.getElem?_eq_getElem (Nat.lt_trans before bound)
  59:         exact earliest block b before ((run H T).1[b]).2 (by
  60:           rw [atB]
  61:           congr 1
  62:           exact Prod.ext eq rfl)
  63:     simp [slotCut,List.getElem?_eq_none (le_refl _),indexEq,atCut,origin,inventory]
  64: 
  65: #print axioms slotCut_eq
  66: end AspisRR.Round111
  67: end
```

## AspisRR111PrefixScanner.lean

```lean
   1: import AspisRR111Scanner
   2: import AspisRR87SourceChain
   3: 
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round111
   7: open FS FS2 FS2.Duplex AspisR1
   8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10: open AspisRR.Repaired Round77 Round98
  11: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  12: attribute [local irreducible] buildState
  13: open Round110 (recorded_le)
  14: 
  15: /-- A selected chain is certified entirely by strict-prefix producers;
  16: only its scanner output depends on the continuation oracle. -/
  17: def ChainInside (H : Bytes → State) (log : List (Bytes × State))
  18:     (address : Bytes) (d : Nat) (S : Finset (Fin 262144)) : Prop :=
  19:   ∃ (x : Public) (a : Bytes) (k : Round84.Kind) (s : Nat → State),
  20:     Round84.Frame x k a ∧ k ≠ .advance ∧ (a,s 0) ∈ log ∧
  21:     (∀ n, n < d → (Fixed.advanceInput (s n),s (n+1)) ∈ log) ∧
  22:     address = Fixed.challengeInput (s d) ∧ ScannerInside H (s 0) S
  23: 
  24: theorem accepted_prefix_scanner (D : LiteralByteProtocol.Decoder) (P : Prover)
  25:     (H : Bytes → State) (iv : State) (Q : Nat)
  26:     (accepted : (AspisR33.Run.run40 D P H).2.2 = true)
  27:     (p : Parsed) (q : Fin 22 → Fin 262144)
  28:     (parsed : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
  29:       (AspisR33.Run.reached40 D P H) = some p)
  30:     (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
  31:     (budget : firstReads emptyTable (AspisR33.Run.run40 D P H).1 ≤ Q)
  32:     (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q ((AspisR33.Run.run40 D P H).1,()))
  33:     (d : Nat) (hd : d < 8)
  34:     (pre tail : List (Bytes × State)) (value : State)
  35:     (cut : (AspisR33.Run.run40 D P H).1 = pre ++
  36:       (actualQueryInput D H (AspisR33.Run.input P H) d,value)::tail) :
  37:     ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
  38:     ChainInside H pre (actualQueryInput D H (AspisR33.Run.input P H) d) d S := by
  39:   intro S covered
  40:   obtain ⟨c,word,b,initial,payload,recorded⟩ := accepted_prefix D P H accepted
  41:   have operand : actualQueryInput D H (AspisR33.Run.input P H) d =
  42:       Fixed.challengeInput (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d)) := by
  43:     have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
  44:       simp only [queryPayload,payload 31 (by omega) (by omega)]
  45:     unfold actualQueryInput
  46:     rw [same,query_state_build D H _ _ c word b initial payload d (by omega)]
  47:   have consistent : ∀ av ∈ (AspisR33.Run.run40 D P H).1, av.2 = H av.1 :=
  48:     AspisR33.Run.consistent40 D P H
  49:   have prefixRecorded : BuildRecorded H pre (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) := by
  50:     apply recorded_prefix H iv Q _ pre tail _ value cut consistent budget noCollision
  51:       (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) (by
  52:         apply canonical_recorded_queries D H _ _ c word b _ initial payload _ d (by omega)
  53:         exact fun r hr av mem => actual_row_inclusion D P H r (by omega) av mem)
  54:     refine ⟨4,?_⟩
  55:     rw [operand,BinRawByteCollisionTargets.pred_prefix]
  56:     apply BinRawByteCollisionTargets.prefix_of_take
  57:     simp [Fixed.challengeInput,List.take_append,bytes_length]
  58:   let x := (AspisR33.Run.input P H).statement
  59:   let pay := fun r => (b r).val
  60:   have phase (n : Nat) (bound : n ≤ d) :
  61:       (buildAddress H x c pay (64+n),buildState H x c pay (64+n)) ∈ pre :=
  62:     recorded_le H pre x c pay (64+n) (64+d) (by omega) prefixRecorded _
  63:       (buildAddress_mem H x c pay (64+n))
  64:   have aligned := (AspisOneTx.parsedS _ _ p parsed).2.2.1
  65:   rw [AspisR33.Run.reached_take33] at aligned
  66:   obtain ⟨_,_,_,_,rows⟩ := aligned
  67:   obtain ⟨msg,challenge,row,wire⟩ := rows 31 (by omega) (by omega)
  68:   obtain ⟨c',atRow⟩ := OraclePortReachedRootsC6.erased_index D P H 31 (by omega)
  69:   have eqMsg := congrArg Prod.fst (Option.some.inj (atRow.symm.trans row))
  70:   rw [payload 31 (by omega) (by omega)] at eqMsg
  71:   have msgEq := TranscriptView.Message.payload.inj eqMsg
  72:   have payEq : (b 31).val = framed (slice p.wire 8007 2048) := by
  73:     rw [msgEq,wire]
  74:     rfl
  75:   have wireLen := AspisOneTx.parsedSummed_length _ _ (AspisOneTx.parsedS _ _ p parsed).1
  76:   have rawLen : (slice p.wire 8007 2048).length = 2048 := by
  77:     simp only [slice,List.length_take,List.length_drop]
  78:     omega
  79:   have absorb : buildAddress H x c pay 64 =
  80:       RawTranscriptFrameBytes.absorb (buildState H x c pay 63) 31 (b 31).val := by
  81:     rw [buildAddress]
  82:     rfl
  83:   have encoding : le32 2048 = RawTranscriptFrameBytes.lengthBytes 2048 := by rfl
  84:   have frame : Round84.Frame x .opening (buildAddress H x c pay 64) := by
  85:     rw [absorb,payEq]
  86:     simpa only [framed,rawLen,encoding] using
  87:       Round87.opening_framed x (buildState H x c pay 63) 31 2048 _ rfl rawLen
  88:   refine ⟨x,buildAddress H x c pay 64,.opening,
  89:     (fun n => buildState H x c pay (64+n)),frame,(by intro h; cases h),phase 0 (by omega),?_,operand,?_⟩
  90:   · intro n hn
  91:     have edge := phase (n+1) (by omega)
  92:     have addr : buildAddress H x c pay (64+(n+1)) =
  93:         Fixed.advanceInput (buildState H x c pay (64+n)) := by
  94:       rw [show 64+(n+1) = (64+n)+1 by omega,buildAddress]
  95:       exact query_advance x c _ pay _ (by omega) (by omega)
  96:     rw [addr] at edge
  97:     exact edge
  98: 
  99:   · have scanned := accepted_scanner D P H q query (b 31) (payload 31 (by omega) (by omega))
 100:     have start := query_state_build D H (AspisR33.Run.input P H).statement
 101:       (AspisR33.Run.input P H).proof c word b initial payload 0 (by omega)
 102:     rw [start] at scanned
 103:     exact scanner_inside H _ q S scanned covered
 104: 
 105: #print axioms accepted_prefix_scanner
 106: end AspisRR.Round111
 107: end
```

## AspisRR111Scanner.lean

```lean
   1: import AspisRR110ChosenCoverage
   2: import AspisRR103PriorKernel
   3: 
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round111
   7: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10: open AspisRR.Repaired Round77
  11: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  12: attribute [local instance] Classical.propDecidable
  13: 
  14: /-- The actual bounded eight-block scanner, starting from the selected
  15: chain's absorb answer. No accepted proof or candidate is an input. -/
  16: def scanner (H : Bytes → State) (start : State) : Except Nat (List Nat) :=
  17:   (QueryFirstRead.result SelectedTranscriptParams.params (fun a => H a.toBytes)
  18:     (QuerySampler.state SelectedTranscriptParams.params (fun a => H a.toBytes) start)).1
  19: 
  20: def ScannerInside (H : Bytes → State) (start : State)
  21:     (S : Finset (Fin 262144)) : Prop :=
  22:   ∃ xs, scanner H start = .ok xs ∧
  23:     ∀ x ∈ xs, (⟨x % 262144,Nat.mod_lt _ (by omega)⟩ : Fin 262144) ∈ S
  24: 
  25: /-- Exact row-31 output, retaining failure and success of the bounded scanner. -/
  26: theorem row31_output (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  27:     (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message)
  28:     (shape : LiteralTranscript.erase (pf 31) = .payload b) :
  29:     (eval H (LiteralByteSampler.samp 31
  30:       ((LiteralByteProtocol.protocol D).transcript H x pf 31) (pf 31)).toProgram).2.1 =
  31:       .queries (scanner H (queryState D H x pf b 0)) := by
  32:   rw [sampler_erased 31 _ _ b shape,LiteralByteSampler.eval_eq]
  33:   simp only [LiteralTranscript.samp,LiteralTranscript.erase,UnifiedSampler.row_query,
  34:     QuerySamplerBridge.output,mapView]
  35:   rw [OraclePortFrameShapesC6.absorb_bytes]
  36:   rfl
  37: 
  38: /-- The accepted transcript decoder reads precisely this scanner's output. -/
  39: theorem accepted_scanner (D : LiteralByteProtocol.Decoder) (P : Prover)
  40:     (H : Bytes → State) (q : Fin 22 → Fin 262144)
  41:     (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
  42:     (b : SelectedTranscriptParams.Message)
  43:     (shape : LiteralTranscript.erase ((AspisR33.Run.input P H).proof 31) = .payload b) :
  44:     scanner H (queryState D H (AspisR33.Run.input P H).statement
  45:       (AspisR33.Run.input P H).proof b 0) =
  46:         .ok (List.ofFn (fun pos : Fin 22 => (q pos).val)) := by
  47:   have atRow := LiteralByteRunFacts.transcript_index D H (AspisR33.Run.input P H).statement
  48:     (AspisR33.Run.input P H).proof 33 31 (by omega)
  49:   rw [AspisR33.Run.reached_take33] at query
  50:   unfold queries at query
  51:   simp only [OraclePortReachedRunC6.reached,LiteralTranscript.erasePrefix,
  52:     List.getElem?_map,atRow,Option.map_some,Option.bind_some] at query
  53:   have output := row31_output D H (AspisR33.Run.input P H).statement
  54:     (AspisR33.Run.input P H).proof b shape
  55:   change (match (eval H (LiteralByteSampler.samp 31
  56:     ((LiteralByteProtocol.protocol D).transcript H (AspisR33.Run.input P H).statement
  57:       (AspisR33.Run.input P H).proof 31) ((AspisR33.Run.input P H).proof 31)).toProgram).2.1 with
  58:     | .queries (.ok bs) => LiteralQueryRead.decode bs
  59:     | _ => none) = some q at query
  60:   rw [output] at query
  61:   cases scan : scanner H (queryState D H (AspisR33.Run.input P H).statement
  62:       (AspisR33.Run.input P H).proof b 0) with
  63:   | error e => simp [scan] at query
  64:   | ok xs =>
  65:       rw [scan] at query
  66:       have decoded : LiteralQueryRead.decode xs = some q := query
  67:       rw [← (LiteralQueryRead.decode_success xs q decoded).1]
  68: 
  69: /-- Carrier transport retains the scanner's list and all its coordinates. -/
  70: theorem scanner_inside (H : Bytes → State) (start : State)
  71:     (q : Fin 22 → Fin 262144) (S : Finset (Fin 262144))
  72:     (scanned : scanner H start = .ok (List.ofFn (fun pos : Fin 22 => (q pos).val)))
  73:     (covered : Round96.rawChoice q ⊆ S) : ScannerInside H start S := by
  74:   refine ⟨_,scanned,?_⟩
  75:   intro x mem
  76:   obtain ⟨pos,eq⟩ := List.mem_ofFn.mp mem
  77:   subst x
  78:   have bounded := (q pos).isLt
  79:   have same : (⟨(q pos).val % 262144,Nat.mod_lt _ (by omega)⟩ : Fin 262144) = q pos :=
  80:     Fin.ext (Nat.mod_eq_of_lt bounded)
  81:   rw [same]
  82:   exact covered (Finset.mem_image.mpr ⟨pos,Finset.mem_univ _,rfl⟩)
  83: 
  84: #print axioms row31_output
  85: #print axioms accepted_scanner
  86: #print axioms scanner_inside
  87: end AspisRR.Round111
  88: end
```

## AspisRR111SelectedScanner.lean

```lean
   1: import AspisRR111PrefixScanner
   2: import AspisRR111IndexedEvent
   3: 
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round111
   7: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10: open AspisRR.Repaired AspisRR.VisitTrace Round102 Round110
  11: open PVSim.Round23 PVSim.Round23.Provenance
  12: attribute [local instance] Classical.propDecidable
  13: 
  14: /-- A start is certified solely by the chain producers in the strict prefix. -/
  15: def ChainStart (log : List (Bytes × State)) (address : Bytes) (d : Nat)
  16:     (start : State) : Prop :=
  17:   ∃ (x : Public) (a : Bytes) (k : Round84.Kind) (s : Nat → State),
  18:     Round84.Frame x k a ∧ k ≠ .advance ∧ (a,s 0) ∈ log ∧
  19:     (∀ n, n < d → (Fixed.advanceInput (s n),s (n+1)) ∈ log) ∧
  20:     address = Fixed.challengeInput (s d) ∧ s 0 = start
  21: 
  22: /-- Prefix-only choice, with no scanner result, oracle, or coverage input. -/
  23: def selectedStart (f : Round105.Prefix) (s : Round105.Selection) : State :=
  24:   if h : ∃ start, ChainStart f.log f.address s.block.val start then Classical.choose h
  25:   else default
  26: 
  27: theorem selectedStart_spec (f : Round105.Prefix) (s : Round105.Selection)
  28:     (eligible : Eligible' f s) : ChainStart f.log f.address s.block.val (selectedStart f s) := by
  29:   obtain ⟨x,a,k,states,frame,nonAdvance,start,steps,address⟩ := eligible.2
  30:   have existsStart : ∃ start, ChainStart f.log f.address s.block.val start :=
  31:     ⟨states 0,x,a,k,states,frame,nonAdvance,start,steps,address,rfl⟩
  32:   simp only [selectedStart,dif_pos existsStart]
  33:   exact Classical.choose_spec existsStart
  34: 
  35: /-- Off the existing collision event, prefix certificates at the selected
  36: address and block have the same absorb and hence the same starting answer. -/
  37: theorem chainStart_unique {O : Type} (H : Bytes → State) (iv : State) (Q : Nat)
  38:     (v : View Bytes State O) (log : List (Bytes × State))
  39:     (sub : ∀ av ∈ log, av ∈ v.1) (consistent : ∀ av ∈ v.1, av.2 = H av.1)
  40:     (budget : firstReads emptyTable v.1 ≤ Q)
  41:     (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
  42:     (address : Bytes) (d : Fin 8) (leftStart rightStart : State)
  43:     (left : ChainStart log address d.val leftStart)
  44:     (right : ChainStart log address d.val rightStart) : leftStart = rightStart := by
  45:   obtain ⟨x,a,ka,s,fa,na,ra,sa,aa,leftEq⟩ := left
  46:   obtain ⟨y,b,kb,t,fb,nb,rb,sb,ab,rightEq⟩ := right
  47:   have cp : ∀ av ∈ log, av.2 = H av.1 := fun av mem => consistent av (sub av mem)
  48:   have es := prefixChain_states H log cp a s d.val ra sa
  49:   have et := prefixChain_states H log cp b t d.val rb sb
  50:   have read (a : Bytes) (s : State) (h : (a,s) ∈ log) : Read v.1 a :=
  51:     List.mem_map.mpr ⟨_,sub _ h,rfl⟩
  52:   have eq := chain_overlap_prefix H iv Q v consistent budget noColl x y a b ka kb fa fb na nb
  53:     (read _ _ ra) (read _ _ rb) d.val d.val d.isLt d.isLt
  54:     (fun n hn => by rw [← es n (by omega)]; exact read _ _ (sa n hn))
  55:     (fun n hn => by rw [← et n (by omega)]; exact read _ _ (sb n hn))
  56:     (by rw [← es _ (le_refl _),← et _ (le_refl _),← aa,← ab])
  57:   exact leftEq.symm.trans ((cp _ ra).trans ((congrArg H eq.1).trans ((cp _ rb).symm.trans rightEq)))
  58: 
  59: theorem selected_scanner_inside {O : Type} (H : Bytes → State) (iv : State) (Q : Nat)
  60:     (v : View Bytes State O) (f : Round72.QueryCut) (s : Round105.Selection)
  61:     (sub : ∀ av ∈ f.beforeLog, av ∈ v.1) (consistent : ∀ av ∈ v.1, av.2 = H av.1)
  62:     (budget : firstReads emptyTable v.1 ≤ Q)
  63:     (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
  64:     (eligible : Eligible' (Round105.prefixOfCut f) s)
  65:     (inside : ChainInside H f.beforeLog f.address s.block.val
  66:       (Round73.opened f (s.owner.2.1,s.kind.val))) :
  67:     ScannerInside H (selectedStart (Round105.prefixOfCut f) s)
  68:       (Round73.opened f (s.owner.2.1,s.kind.val)) := by
  69:   obtain ⟨x,a,k,states,frame,nonAdvance,start,steps,address,scanned⟩ := inside
  70:   have eq := chainStart_unique H iv Q v f.beforeLog sub consistent budget noColl f.address
  71:     s.block (states 0) (selectedStart (Round105.prefixOfCut f) s)
  72:     ⟨x,a,k,states,frame,nonAdvance,start,steps,address,rfl⟩
  73:     (selectedStart_spec (Round105.prefixOfCut f) s eligible)
  74:   rwa [← eq]
  75: 
  76: /-- E_i on the same execution: deterministic slot and prefix selector, its
  77: Eligible', and its selected chain's actual bounded scanner output inside S.
  78: No candidate proof, accepted vector, or post-selected branch is an input. -/
  79: def E_i (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  80:     (T : Trace SRun (Outcome × Bool)) (i : Nat) : Prop :=
  81:   ∃ f s, slotCut D H T i = some f ∧
  82:     Round110.selector (Round105.prefixOfCut f) = some s ∧
  83:     Eligible' (Round105.prefixOfCut f) s ∧
  84:     ScannerInside (Round56.oracle (run H T)) (selectedStart (Round105.prefixOfCut f) s)
  85:       (Round73.opened f (s.owner.2.1,s.kind.val))
  86: 
  87: #print axioms selectedStart_spec
  88: #print axioms chainStart_unique
  89: #print axioms selected_scanner_inside
  90: end AspisRR.Round111
  91: end
```
