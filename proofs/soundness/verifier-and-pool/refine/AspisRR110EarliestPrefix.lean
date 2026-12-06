import AspisRR110CandidateChain

/-! Connect the existing earliest cut to an actual stopped prefix program.
The same-candidate branch is exact. A nonempty branch search is proved;
coverage for its unparameterized chosen branch is not asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round110
open FS FS2 AspisV8PairedCommitment AspisR1
open Round105 (Prefix Selection prefixOfCut prefixProgram prefixProgram_eval selectorFor selectorFor_of_eligible)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- No selection antecedent is added: the existing accepted-run premises
produce an actual stopped-prefix selection at the earliest query index.
The exact block/kind branch retains the candidate's root and owner. -/
theorem earliest_prefix_attachment (H : Bytes → State) (x0 : Public) (iv : State)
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
      ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (s : Round96.Selection)
        (chosen : Selection),
        (Round72.cuts H T [] [])[j]? = some f ∧
        f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
        f.beforeLog.length = j ∧
        (∀ block : Fin 8, ∀ b, b < j → ∀ value,
          z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
        (eval H (prefixProgram j T [] [])).2 = some (prefixOfCut f) ∧
        selectorFor (prefixOfCut f) d kind = some (committedRoot p kind,s) ∧
        selector (prefixOfCut f) = some chosen ∧ Eligible' (prefixOfCut f) chosen ∧
        (eval H (selectProgram j T)).2 = some chosen ∧
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        Round96.selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
        Round69.openedPositions f.beforeCalls f.beforeCalls.length s.2.1 =
          Round69.openedPositions z.2.2.2 z.2.2.2.length s.2.1 ∧
        (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
          (index q kind pos.val)) ∧
        Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind) ∧
        (Round73.opened f (s.2.1,kind)).card ≤
          264 * Round71.k f.beforeCalls f.beforeCalls.length s.2.1 := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal p q kind k v candidate
  obtain ⟨d,i,j,f,s,atCut,address,len,allFresh,decoded,family,count,slot,
    selected,owner,inventory,available,choice,covered,cap⟩ :=
    Round103.earliest_attachment H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
      nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
      hashBudget samplerTotal p q kind k v candidate
  have fresh : ∀ value, (f.address,value) ∉ f.beforeLog := by
    intro value mem
    obtain ⟨b,hit⟩ := List.mem_iff_getElem?.mp mem
    have bound := (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
    have whole : z.1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
    have atWhole : z.1[b]? = some (f.address,value) := by
      rw [whole,List.getElem?_append_left bound]
      exact hit
    exact allFresh d b (by omega) value (by simpa only [address] using atWhole)
  let branch : Selection := ⟨d,⟨kind,candidate.2.2.1⟩,committedRoot p kind,s⟩
  have eligible : Round105.Eligible (prefixOfCut f) branch := ⟨fresh,decoded,selected⟩
  have chain := candidate_cut_chain H G D iv Q p q kind k v accepted.1 candidate
    (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
    noCollision j f atCut d address
  obtain ⟨chosen,choiceSelected,choiceEligible⟩ :=
    selector_exists (prefixOfCut f) ⟨branch,eligible,chain⟩
  have prefixEq : (eval H (prefixProgram j T [] [])).2 = some (prefixOfCut f) := by
    rw [show (eval H (prefixProgram j T [] [])).2 =
      ((Round72.cuts H T [] [])[j]?).map prefixOfCut from prefixProgram_eval H T j [] [],atCut]
    rfl
  refine ⟨d,i,j,f,s,chosen,atCut,address,len,allFresh,prefixEq,
    selectorFor_of_eligible _ branch eligible,choiceSelected,choiceEligible,?_,
    family,count,slot,selected,inventory,available,choice,covered,cap⟩
  rw [selectProgram_eval,atCut]
  exact choiceSelected

#print axioms earliest_prefix_attachment
end AspisRR.Round110
end
