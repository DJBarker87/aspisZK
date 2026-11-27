import AspisRR111CandidateScanner
import AspisRR111SelectedScanner

/-! Prefix-only selection with unconditional chosen-chain coverage under the
existing accepted operational-model premises. No probability bound is claimed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round111
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- Every accepted reused candidate off the five charged events belongs
to E_i at its earliest cut, in the paid family or the ONE final slot.
All operational-model premises are unchanged from round 110. -/
theorem earliest_E_i_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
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
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        slotCut D H T i = some f ∧
        Round110.selector (Round105.prefixOfCut f) = some chosen ∧ chosen.block = d ∧
        E_i D H T i ∧
        (Round73.opened f (chosen.owner.2.1,chosen.kind.val)).card ≤
          264 * Round71.k f.beforeCalls f.beforeCalls.length chosen.owner.2.1 := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal p q kind k v candidate
  obtain ⟨d,i,j,f,chosen,atCut,address,len,allFresh,selected,program,family,count,slot,
    sameBlock,eligible,rootEq,inventory,available,choice,covered,rawS,cap⟩ :=
    Round110.earliest_chosen_coverage H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
      nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
      hashBudget samplerTotal p q kind k v candidate
  have slotEq := slotCut_eq D H T i j f atCut d address allFresh slot
  let J := Round56.oracle z
  have inside : ChainInside J f.beforeLog f.address chosen.block.val
      (Round73.opened f (chosen.owner.2.1,chosen.kind.val)) := by
    rw [sameBlock]
    exact candidate_cut_scanner H G D iv Q p q kind k v accepted.1 candidate
      (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
      noCollision j f atCut d address _ covered
  have sameRun : run J T = z := Round37.replay_run T H
  have proj := run_projection J T
  rw [sameRun] at proj
  have consistent : ∀ av ∈ z.1, av.2 = J av.1 := by
    intro av mem
    apply FS.eval_consistent J (erase T) av
    rw [← congrArg Prod.fst proj]
    exact mem
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
  have scanned := selected_scanner_inside J iv Q (z.1,()) f chosen
    (fun av mem => by rw [whole]; exact List.mem_append_left _ mem)
    consistent (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
    noCollision eligible inside
  exact ⟨d,i,j,f,chosen,atCut,address,len,allFresh,family,count,slot,slotEq,selected,sameBlock,
    ⟨f,chosen,slotEq,selected,eligible,scanned⟩,cap⟩

#print axioms earliest_E_i_inclusion
end AspisRR.Round111
end
