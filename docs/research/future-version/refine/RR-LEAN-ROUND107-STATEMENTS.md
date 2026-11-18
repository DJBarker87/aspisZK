# Round107 full source statements and proofs

These are conditional authored operational-model results. The requested chosen-chain agreement remains unproved.

## AspisRR107CutRoots.lean

SHA256 15cbc28dfc106fe4686b0547fa3bb43252816a59fa3ee5166c5fc5360a6e5edc

```lean
   1  import AspisRR106ChosenInventory
   2  
   3  /-! All root kinds at the same actual query cut. This reuses the accepted
   4  Round103 decoder; it does not identify the selector's guessed block. -/
   5  set_option autoImplicit false
   6  noncomputable section
   7  namespace AspisRR.Round107
   8  open FS FS2 FS2.Duplex AspisR1
   9  open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10  open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11  open AspisRR.Repaired AspisRR.VisitTrace Round77 Round51
  12  open PVSim.Round23 PVSim.Round23.Provenance
  13  open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  14  attribute [local instance] Classical.propDecidable
  15  
  16  /-- At an actual candidate coordinate, decode ALL root kinds in that cut's
  17  strict prefix. The address and cut are local deterministic interfaces, not
  18  assumptions exported by the earliest-cut residual theorem. -/
  19  theorem candidate_cut_all_roots (H : Bytes → State) (G : Trace SRun Outcome)
  20      (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
  21      (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun) :
  22      let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  23      let z := run H T
  24      (eval H (erase T)).2.2 = true →
  25      Round56.Candidate D z p q kind k v →
  26      firstReads emptyTable z.1 ≤ Q → ¬ Round56.Collision iv Q z →
  27      ∀ (j : Nat) (f : Round72.QueryCut), (Round72.cuts H T [] [])[j]? = some f →
  28      ∀ d : Fin 8,
  29        f.address = actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val →
  30      ∀ t : Fin 3,
  31        Round103.decodeRootAt f.beforeLog f.address d.val t.val =
  32          some (committedRoot p t.val) := by
  33    intro T z accepted candidate budget noCollision j f atCut d address t
  34    let J := Round56.oracle z
  35    have sameRun : run J T = z := Round37.replay_run T H
  36    have proj := run_projection J T
  37    rw [sameRun] at proj
  38    let P := erase G
  39    let F := forgeryProgram P
  40    have full : AspisR33.Run.run40 D F J = (z.1,(z.2.1.1.forgery,z.2.1.2)) := by
  41      rw [AspisRR.Round51.accepted_projection]
  42      rw [← erase_experiment]
  43      exact congrArg (fun r => (r.1,(r.2.1.forgery,r.2.2))) proj.symm
  44    have inputEq : AspisR33.Run.input F J = z.2.1.1.forgery := by
  45      have out : (eval J P).2 = z.2.1.1 := by
  46        have h := congrArg (fun r => r.2.1) proj.symm
  47        simpa only [T,erase_experiment,AspisRR.experiment,eval_bind,eval,P] using h
  48      simpa only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval,out]
  49    have acceptJ : (AspisR33.Run.run40 D F J).2.2 = true := by
  50      rw [full]
  51      have ph := run_projection H T
  52      exact (congrArg (fun r => r.2.2) ph).trans accepted
  53    obtain ⟨_,_,p',q',ii,hp,hq,_,_,_⟩ := AspisR33.accepted_detailsSR33 _ _ _ J
  54      (AspisR33.Run.accepted40 D F J acceptJ)
  55    have psame : p' = p := by
  56      apply Option.some.inj
  57      have parse := (AspisOneTx.parsedS _ _ p' hp).1
  58      rw [inputEq] at parse
  59      exact parse.symm.trans candidate.1
  60    subst p'
  61    have qsame : q' = q := by
  62      apply Option.some.inj
  63      have decoded : Round56.queries D z = some q' := by
  64        simpa only [Round56.queries,J,← inputEq] using hq
  65      exact decoded.symm.trans candidate.2.1
  66    subst q'
  67    obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  68    have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
  69    have decoded := Round103.accepted_decoder_at D F J iv Q acceptJ p q hp hq
  70      (by rw [full]; exact budget) (by rw [full]; exact noCollision)
  71      d.val d.isLt f.beforeLog tail f.answer
  72      (by rw [full,inputEq]; simpa only [address] using whole) t
  73    simpa only [inputEq,address] using decoded.1
  74  
  75  #print axioms candidate_cut_all_roots
  76  end AspisRR.Round107
  77  end
```

## AspisRR107ChosenResidual.lean

SHA256 836b7ea7b784595d8da374aeba90e0e95548d77750c44f288e6799e681fc5b9a

```lean
   1  import AspisRR107CutRoots
   2  
   3  /-! Explicit residual for the requested chosen-chain coverage.
   4  This is NOT a proof that the selector guesses the actual block, nor a chain
   5  agreement theorem. No agreement hypothesis is exported. -/
   6  set_option autoImplicit false
   7  noncomputable section
   8  namespace AspisRR.Round107
   9  open FS FS2 AspisV8PairedCommitment AspisR1
  10  open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11  open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12  open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  13  open PVSim.Round23 PVSim.Round23.Provenance
  14  open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  15  attribute [local instance] Classical.propDecidable
  16  
  17  /-- Same premises as Round105. The wrong-block alternative remains explicit;
  18  only its complement yields coverage for the ACTUAL selected owner and kind.
  19  The tree kind need not equal the originally quantified reused-root kind. -/
  20  theorem earliest_chosen_coverage_residual (H : Bytes → State) (x0 : Public) (iv : State)
  21      (n c Q Q_H Q_S : Nat)
  22      (sample : Nat → Fin n → Program Bytes State Public)
  23      (runs : Public → History → Law SRun)
  24      (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  25      (provider : ChronologicalProviderFixed n c code)
  26      (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  27      (sourceBudget : Round71.SourceOpeningBudget code)
  28      (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  29      (coins : HonestIdeal.Coins) :
  30      let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  31      let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  32      let z := run H T
  33      Round95.HonestRunsClassified code z.2.2.2 →
  34      (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
  35      RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
  36      ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  37      ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
  38      (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
  39      ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  40        Round56.Candidate D z p q kind k v →
  41        ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (chosen : Round105.Selection),
  42          (Round72.cuts H T [] [])[j]? = some f ∧
  43          f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
  44          f.beforeLog.length = j ∧
  45          (∀ block : Fin 8, ∀ b, b < j → ∀ value,
  46            z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
  47          Round105.selector (Round105.prefixOfCut f) = some chosen ∧
  48          (eval H (Round105.selectProgram j T)).2 = some chosen ∧
  49          i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
  50          ((Round75.paid H T)[i]? = some f ∨
  51            (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
  52          (chosen.block ≠ d ∨
  53            (chosen.root = committedRoot p chosen.kind.val ∧
  54             Round69.openedPositions f.beforeCalls f.beforeCalls.length chosen.owner.2.1 =
  55               Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1 ∧
  56             (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length chosen.owner.2.1
  57               (index q chosen.kind.val pos.val)) ∧
  58             Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
  59             Round96.rawChoice q ⊆ Round73.opened f (chosen.owner.2.1,chosen.kind.val) ∧
  60             Round73.opened f (chosen.owner.2.1,chosen.kind.val) =
  61               Round70.pullback chosen.kind.val
  62                 (Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1) ∧
  63             (Round73.opened f (chosen.owner.2.1,chosen.kind.val)).card ≤
  64               264 * Round71.k f.beforeCalls f.beforeCalls.length chosen.owner.2.1)) := by
  65    intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
  66      hashBudget samplerTotal p q kind k v candidate
  67    obtain ⟨d,i,j,f,s,chosen,atCut,address,len,allFresh,prefixEq,branch,
  68      selected,eligible,program,family,count,slot,owner,inventory,available,choice,covered,cap⟩ :=
  69      Round105.earliest_prefix_attachment H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
  70        nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
  71        hashBudget samplerTotal p q kind k v candidate
  72    refine ⟨d,i,j,f,chosen,atCut,address,len,allFresh,selected,program,family,count,slot,?_⟩
  73    by_cases sameBlock : chosen.block = d
  74    · right
  75      have decoded := candidate_cut_all_roots H G D iv Q p q kind k v accepted.1 candidate
  76        (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
  77        noCollision j f atCut d address chosen.kind
  78      have chosenDecode : Round103.decodeRootAt f.beforeLog f.address
  79          chosen.block.val chosen.kind.val = some chosen.root := eligible.2.1
  80      rw [sameBlock,decoded] at chosenDecode
  81      have rootEq : chosen.root = committedRoot p chosen.kind.val :=
  82        (Option.some.inj chosenDecode).symm
  83      have chosenOwner : Round96.selectOwner (f.beforeCalls.map Round57.invocationData)
  84          (committedRoot p chosen.kind.val) = some chosen.owner := by
  85        rw [← rootEq]
  86        exact eligible.2.2
  87      obtain ⟨w,hit,drawn,inst⟩ := Round96.ownerAt_calls _ _ _
  88        (Round96.selectOwner_spec _ _ _ chosenOwner)
  89      obtain ⟨after,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).2
  90      have whole : z.2.2.2 = f.beforeCalls ++ after := by simpa using split
  91      have bound := (List.getElem?_eq_some_iff.mp hit).1
  92      have atWhole : z.2.2.2[chosen.owner.1]? = some w := by
  93        rw [whole,List.getElem?_append_left bound]
  94        exact hit
  95      have chosenCandidate : Round56.Candidate D z p q chosen.kind.val chosen.owner.1 w :=
  96        ⟨candidate.1,candidate.2.1,chosen.kind.isLt,atWhole,drawn⟩
  97      have prior := Round96.selected_prior H iv n c Q sample runs code provider law nc pc adv D coins
  98        honest budget accepted noMissing noCollision noDuplicate p q chosen.kind.val chosen.owner.1 w
  99        chosenCandidate f (List.mem_of_getElem? atCut) chosen.owner chosenOwner
 100      refine ⟨rootEq,prior.1,prior.2.1,prior.2.2.1,prior.2.2.2,?_,?_⟩
 101      · unfold Round73.opened
 102        rw [prior.1]
 103      · exact Round73.opened_cap H T j f atCut
 104          (Round71.operational_budgets H sample code sourceBudget nc pc adv D)
 105          (chosen.owner.2.1,chosen.kind.val)
 106    · exact Or.inl sameBlock
 107  
 108  #print axioms earliest_chosen_coverage_residual
 109  end AspisRR.Round107
 110  end
```
