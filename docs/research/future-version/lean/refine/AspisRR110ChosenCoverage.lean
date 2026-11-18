import AspisRR110EarliestPrefix

/-! Prefix-only selection with unconditional chosen-chain coverage under the
existing accepted operational-model premises. No probability bound is claimed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round110
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- The selected block equals the accepted coordinate. The actual selected
owner and selected kind cover every challenge position. No chain receipt,
selection, block agreement, or coverage premise is added. -/
theorem earliest_chosen_coverage (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (chosen : Round105.Selection),
        (Round72.cuts H T [] [])[j]? = some f ∧
        f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
        f.beforeLog.length = j ∧
        (∀ block : Fin 8, ∀ b, b < j → ∀ value,
          z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
        selector (Round105.prefixOfCut f) = some chosen ∧
        (eval H (selectProgram j T)).2 = some chosen ∧
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        chosen.block = d ∧
        Eligible' (Round105.prefixOfCut f) chosen ∧
          (chosen.root = committedRoot p chosen.kind.val ∧
           Round69.openedPositions f.beforeCalls f.beforeCalls.length chosen.owner.2.1 =
             Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1 ∧
           (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length chosen.owner.2.1
             (index q chosen.kind.val pos.val)) ∧
           Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
           Round96.rawChoice q ⊆ Round73.opened f (chosen.owner.2.1,chosen.kind.val) ∧
           Round73.opened f (chosen.owner.2.1,chosen.kind.val) =
             Round70.pullback chosen.kind.val
               (Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1) ∧
           (Round73.opened f (chosen.owner.2.1,chosen.kind.val)).card ≤
             264 * Round71.k f.beforeCalls f.beforeCalls.length chosen.owner.2.1) := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal p q kind k v candidate
  obtain ⟨d,i,j,f,s,chosen,atCut,address,len,allFresh,prefixEq,branch,
    selected,eligible,program,family,count,slot,owner,inventory,available,choice,covered,cap⟩ :=
    earliest_prefix_attachment H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
      nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
      hashBudget samplerTotal p q kind k v candidate
  refine ⟨d,i,j,f,chosen,atCut,address,len,allFresh,selected,program,family,count,slot,?_⟩
  have chain := candidate_cut_chain H G D iv Q p q kind k v accepted.1 candidate
    (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
    noCollision j f atCut d address
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
  have consistent : ∀ av ∈ z.1, av.2 = H av.1 := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact FS.eval_consistent H _
  have sameBlock : chosen.block = d := prefixChain_unique H iv Q (z.1,()) f.beforeLog
    (fun av mem => by rw [whole]; exact List.mem_append_left _ mem)
    consistent (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
    noCollision f.address chosen.block d eligible.2 chain
  refine ⟨sameBlock,eligible,?_⟩
  have decoded := Round107.candidate_cut_all_roots H G D iv Q p q kind k v accepted.1 candidate
    (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
    noCollision j f atCut d address chosen.kind
  have chosenDecode : Round103.decodeRootAt f.beforeLog f.address
      chosen.block.val chosen.kind.val = some chosen.root := eligible.1.2.1
  rw [sameBlock,decoded] at chosenDecode
  have rootEq : chosen.root = committedRoot p chosen.kind.val :=
    (Option.some.inj chosenDecode).symm
  have chosenOwner : Round96.selectOwner (f.beforeCalls.map Round57.invocationData)
      (committedRoot p chosen.kind.val) = some chosen.owner := by
    rw [← rootEq]
    exact eligible.1.2.2
  obtain ⟨w,hit,drawn,inst⟩ := Round96.ownerAt_calls _ _ _
    (Round96.selectOwner_spec _ _ _ chosenOwner)
  obtain ⟨after,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).2
  have whole : z.2.2.2 = f.beforeCalls ++ after := by simpa using split
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have atWhole : z.2.2.2[chosen.owner.1]? = some w := by
    rw [whole,List.getElem?_append_left bound]
    exact hit
  have chosenCandidate : Round56.Candidate D z p q chosen.kind.val chosen.owner.1 w :=
    ⟨candidate.1,candidate.2.1,chosen.kind.isLt,atWhole,drawn⟩
  have prior := Round96.selected_prior H iv n c Q sample runs code provider law nc pc adv D coins
    honest budget accepted noMissing noCollision noDuplicate p q chosen.kind.val chosen.owner.1 w
    chosenCandidate f (List.mem_of_getElem? atCut) chosen.owner chosenOwner
  refine ⟨rootEq,prior.1,prior.2.1,prior.2.2.1,prior.2.2.2,?_,?_⟩
  · unfold Round73.opened
    rw [prior.1]
  · exact Round73.opened_cap H T j f atCut
      (Round71.operational_budgets H sample code sourceBudget nc pc adv D)
      (chosen.owner.2.1,chosen.kind.val)

#print axioms earliest_chosen_coverage
end AspisRR.Round110
end
