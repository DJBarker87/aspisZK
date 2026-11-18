# Round 106 exact statement and symbolic source

This is an authored conditional operational-model theorem. The actual chosen owner has exact prior/terminal inventory and raw pullback equality. Chosen-chain/root agreement, coverage, E_i inclusion and the campaign sum remain unproved. No obligation9 closure, source refinement or endpoint is claimed.

## AspisRR106ChosenInventory.lean

SHA256 `1d393640c145c25debdc4d65f1ca651b06beccb185693a4d92094f6cc4442b21`. Every binder and hypothesis is below.

```text
1: import AspisRR105EarliestPrefix
2: 
3: /-! Exact inventory transport for the unparameterized selector's chosen owner.
4: This does not identify its decoded root or chain with the accepted candidate,
5: and does not assert coverage, event inclusion, or a probability bound. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round106
9: open FS FS2 AspisV8PairedCommitment AspisR1
10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
12: open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
13: open PVSim.Round23 PVSim.Round23.Provenance
14: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
15: attribute [local instance] Classical.propDecidable
16: 
17: /-- The actual chosen owner's instance has exactly its terminal inventory.
18: No chosen-owner, selection, root-agreement, or inventory premise is added.
19: The accepted candidate is used to obtain the earliest stopped prefix through
20: Round105; Round96's inventory theorem is reused for the chosen owner itself. -/
21: theorem earliest_chosen_inventory (H : Bytes → State) (x0 : Public) (iv : State)
22:     (n c Q Q_H Q_S : Nat)
23:     (sample : Nat → Fin n → Program Bytes State Public)
24:     (runs : Public → History → Law SRun)
25:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
26:     (provider : ChronologicalProviderFixed n c code)
27:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
28:     (sourceBudget : Round71.SourceOpeningBudget code)
29:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
30:     (coins : HonestIdeal.Coins) :
31:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
32:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
33:     let z := run H T
34:     Round95.HonestRunsClassified code z.2.2.2 →
35:     (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
36:     RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
37:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
38:     ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
39:     (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
40:     ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
41:       Round56.Candidate D z p q kind k v →
42:       ∃ (i j : Nat) (f : Round72.QueryCut) (chosen : Round105.Selection),
43:         (Round72.cuts H T [] [])[j]? = some f ∧
44:         Round105.selector (Round105.prefixOfCut f) = some chosen ∧
45:         (eval H (Round105.selectProgram j T)).2 = some chosen ∧
46:         i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
47:         ((Round75.paid H T)[i]? = some f ∨
48:           (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
49:         Round96.selectOwner (f.beforeCalls.map Round57.invocationData) chosen.root = some chosen.owner ∧
50:         (∃ w, f.beforeCalls[chosen.owner.1]? = some w ∧
51:           Round56.Instance w chosen.owner.2.1 chosen.owner.2.2 chosen.root) ∧
52:         Round69.openedPositions f.beforeCalls f.beforeCalls.length chosen.owner.2.1 =
53:           Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1 ∧
54:         Round73.opened f (chosen.owner.2.1,chosen.kind.val) =
55:           Round70.pullback chosen.kind.val
56:             (Round69.openedPositions z.2.2.2 z.2.2.2.length chosen.owner.2.1) ∧
57:         (Round73.opened f (chosen.owner.2.1,chosen.kind.val)).card ≤
58:           264 * Round71.k f.beforeCalls f.beforeCalls.length chosen.owner.2.1 := by
59:   intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
60:     hashBudget samplerTotal p q kind k v candidate
61:   obtain ⟨d,i,j,f,s,chosen,atCut,address,len,allFresh,prefixEq,branch,
62:     selected,eligible,program,family,count,slot,owner,inventory,available,choice,covered,cap⟩ :=
63:     Round105.earliest_prefix_attachment H x0 iv n c Q Q_H Q_S sample runs code provider law sourceBudget
64:       nc pc adv D coins honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
65:       hashBudget samplerTotal p q kind k v candidate
66:   have chosenOwner : Round96.selectOwner (f.beforeCalls.map Round57.invocationData)
67:       chosen.root = some chosen.owner := eligible.2.2
68:   obtain ⟨w,hit,drawn,inst⟩ := Round96.ownerAt_calls _ _ _
69:     (Round96.selectOwner_spec _ _ _ chosenOwner)
70:   obtain ⟨after,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).2
71:   have whole : z.2.2.2 = f.beforeCalls ++ after := by simpa using split
72:   have structuredVisits : Round69.StructuredVisits H T := by
73:     apply Round69.structured_seq H _ _ (Round69.structured_game H sample code honest.1.1.1.2
74:       nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a w h; cases h))
75:     apply Round69.structured_lift; trivial
76:   have structured : ∀ a ∈ z.2.2.2, Round68.RunSavesStructured a.call.privateRun :=
77:     fun a mem => Round69.structured_member H T structuredVisits a mem
78:   have equal := Round96.inventory_eq f.beforeCalls after
79:     (by rw [← whole]; exact honest.2) (by rw [← whole]; exact structured)
80:     chosen.owner.1 w chosen.owner.2.1 hit (Round96.instance_carries w _ _ _ inst)
81:   rw [← whole] at equal
82:   exact ⟨i,j,f,chosen,atCut,selected,program,family,count,slot,chosenOwner,
83:     ⟨w,hit,inst⟩,equal,by unfold Round73.opened; rw [equal],Round73.opened_cap H T j f atCut
84:       (Round71.operational_budgets H sample code sourceBudget nc pc adv D)
85:       (chosen.owner.2.1,chosen.kind.val)⟩
86: 
87: #print axioms earliest_chosen_inventory
88: end AspisRR.Round106
89: end
```
