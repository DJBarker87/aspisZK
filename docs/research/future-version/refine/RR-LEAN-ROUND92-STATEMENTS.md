# Round 92 complete statement and numbered proof source

docs/research/future-version/lean/refine/AspisRR92AcceptedCap.lean:22

```lean
   1: import AspisRR71SourceEnvelope
   2: import AspisRR91AcceptedCarrier
   3: 
   4: /-! Obligation 7 restored under corrected fixed-height honest premises.
   5: The source opening envelope and symbolic saving-call count remain explicit. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisRR.Round92
   9: open FS FS2 AspisV8PairedCommitment AspisRR.RootCoverage
  10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12: open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  13: open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  14: open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  15: open OraclePortAllSelectedRecoveryC6
  16: open AspisRR.Operational VisitTrace Round50 Round51 AspisOneTx
  17: attribute [local instance] Classical.propDecidable
  18: 
  19: open AspisRR.RootCoverage
  20: attribute [local irreducible] Nat.choose
  21: 
  22: theorem accepted_cap (H : Bytes → State) (iv : State) (n c Q : Nat)
  23:     (sample : Nat → Fin n → Program Bytes State Public)
  24:     (runs : Public → History → Law SRun)
  25:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  26:     (honest : Round89.HonestRunsClassified code)
  27:     (sourceBudget : Round71.SourceOpeningBudget code)
  28:     (provider : ChronologicalProviderFixed n c code)
  29:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  30:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  31:     (coins : HonestIdeal.Coins) :
  32:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  33:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  34:     let z := VisitTrace.run H T
  35:     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  36:     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  37:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  38:     ¬ Round67.DuplicateHonestLeaf z →
  39:     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  40:       Round56.Candidate D z p q kind k v ∧
  41:       ∃ (id : CommitmentId) (t : Tree),
  42:         Round56.Instance v id t (committedRoot p kind) ∧
  43:           Round70.choice q ∈ covered 22 (Round70.pullback kind
  44:             (Round69.openedPositions z.2.2.2 z.2.2.2.length id)) ∧
  45:       (Round70.pullback kind (Round69.openedPositions z.2.2.2 z.2.2.2.length id)).card ≤
  46:         264 * Round71.k z.2.2.2 z.2.2.2.length id ∧
  47:       ((covered 22 (Round70.pullback kind
  48:         (Round69.openedPositions z.2.2.2 z.2.2.2.length id))).card : ℚ) /
  49:         (choices (Pos := Round70.Raw) 22).card ≤
  50:           Round44.coverage (Round71.k z.2.2.2 z.2.2.2.length id) := by
  51:   intro G T z budget accepted noMissing noCollision noDuplicate
  52:   obtain ⟨p,q,kind,k,v,candidate,id,t,inst,carrier⟩ :=
  53:     Round91.accepted_carrier H iv n c Q sample runs code honest provider law
  54:       nc pc adv D coins budget accepted noMissing noCollision noDuplicate
  55:   have budgets := Round71.operational_budgets H sample code sourceBudget nc pc adv D
  56:   exact ⟨p,q,kind,k,v,candidate,id,t,inst,
  57:     carrier,
  58:     Round71.historical_cap z.2.2.2 z.2.2.2.length id kind budgets,
  59:     Round71.historical_counting z.2.2.2 z.2.2.2.length id kind budgets⟩
  60: 
  61: 
  62: #print axioms accepted_cap
  63: end AspisRR.Round92
  64: end
```
