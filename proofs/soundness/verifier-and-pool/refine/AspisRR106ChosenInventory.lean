import AspisRR105EarliestPrefix

/-! Exact inventory transport for the unparameterized selector's chosen owner.
This does not identify its decoded root or chain with the accepted candidate,
and does not assert coverage, event inclusion, or a probability bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round106
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- The actual chosen owner's instance has exactly its terminal inventory.
No chosen-owner, selection, root-agreement, or inventory premise is added.
The accepted candidate is used to obtain the earliest stopped prefix through
Round105; Round96's inventory theorem is reused for the chosen owner itself. -/
theorem earliest_chosen_inventory (H : Bytes → State) (x0 : Public) (iv : State)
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
      ∃ (i j : Nat) (f : Round72.QueryCut) (chosen : Round105.Selection),
        (Round72.cuts H T [] [])[j]? = some f ∧
        Round105.selector (Round105.prefixOfCut f) = some chosen ∧
        (eval H (Round105.selectProgram j T)).2 = some chosen ∧
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        Round96.selectOwner (f.beforeCalls.map Round57.invocationData) chosen.root = some chosen.owner ∧
        (∃ w, f.beforeCalls[chosen.owner.1]? = some w ∧
          Round56.Instance w chosen.owner.2.1 chosen.owner.2.2 chosen.root) ∧
        Round69.openedPositions f.beforeCalls f.beforeCalls.length chosen.owner.2.1 =
          Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1 ∧
        Round73.opened f (chosen.owner.2.1,chosen.kind.val) =
          Round70.pullback chosen.kind.val
            (Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1) ∧
        (Round73.opened f (chosen.owner.2.1,chosen.kind.val)).card ≤
          264 * Round71.k f.beforeCalls f.beforeCalls.length chosen.owner.2.1 := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal p q kind k v candidate
  obtain ⟨d,i,j,f,s,chosen,atCut,address,len,allFresh,prefixEq,branch,
    selected,eligible,program,family,count,slot,owner,inventory,available,choice,covered,cap⟩ :=
    Round105.earliest_prefix_attachment H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
      nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
      hashBudget samplerTotal p q kind k v candidate
  have chosenOwner : Round96.selectOwner (f.beforeCalls.map Round57.invocationData)
      chosen.root = some chosen.owner := eligible.2.2
  obtain ⟨w,hit,drawn,inst⟩ := Round96.ownerAt_calls _ _ _
    (Round96.selectOwner_spec _ _ _ chosenOwner)
  obtain ⟨after,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).2
  have whole : z.2.2.2 = f.beforeCalls ++ after := by simpa using split
  have structuredVisits : Round69.StructuredVisits H T := by
    apply Round69.structured_seq H _ _ (Round69.structured_game H sample code honest.1.1.1.2
      nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a w h; cases h))
    apply Round69.structured_lift; trivial
  have structured : ∀ a ∈ z.2.2.2, Round68.RunSavesStructured a.call.privateRun :=
    fun a mem => Round69.structured_member H T structuredVisits a mem
  have equal := Round96.inventory_eq f.beforeCalls after
    (by rw [← whole]; exact honest.2) (by rw [← whole]; exact structured)
    chosen.owner.1 w chosen.owner.2.1 hit (Round96.instance_carries w _ _ _ inst)
  rw [← whole] at equal
  exact ⟨i,j,f,chosen,atCut,selected,program,family,count,slot,chosenOwner,
    ⟨w,hit,inst⟩,equal,by unfold Round73.opened; rw [equal],Round73.opened_cap H T j f atCut
      (Round71.operational_budgets H sample code sourceBudget nc pc adv D)
      (chosen.owner.2.1,chosen.kind.val)⟩

#print axioms earliest_chosen_inventory
end AspisRR.Round106
end
