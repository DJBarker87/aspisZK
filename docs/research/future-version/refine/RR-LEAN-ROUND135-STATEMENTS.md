# Round 135 — complete source statements and definitions

All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR135StoppedCoverageAudit.lean

SHA256: 4d69a98e0cf50ddc69dd7ae28c9793ec0a44502e35c77d260c7ee83bb138c659

```lean
   1: import AspisRR134StoppedExecution
   2: import AspisRR129CoverageObstruction
   3:
   4: /-! Audit of the literal Round128 coverage requirement for Round134's online
   5: stopper. The triggering read is retained. A cached changed trigger therefore
   6: still violates FreshCoverage, independently of the stopping inventories.
   7: This is a local model obstruction, not a complete-game counterexample. -/
   8: set_option autoImplicit false
   9: noncomputable section
  10: namespace AspisRR.Round135
  11: open FS FS2 AspisV8PairedCommitment AspisR1
  12: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13: open AspisV8R19.OracleResampling AspisV8R19.DuplexFrames
  14: open AspisV8R19.SourceDuplexStep
  15: open AspisRR.Repaired AspisRR.Operational
  16: open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
  17: attribute [local instance] Classical.propDecidable
  18:
  19: /-- Round134 stops after asking. No inventory or exit-priority choice changes
  20: this first constructor. This is why stopping alone cannot fix Round129. -/
  21: theorem retained_trigger_obstruction {Tape O : Type}
  22:     (D : Bytes → Bytes → (State ≃ State) → Prop)
  23:     (honest shown honest' shown' : Nat → List State) (n m : Nat)
  24:     (i j : Bytes) (p q : State → Trace Tape O)
  25:     (t u : Table Bytes State) (a : State)
  26:     (different : i ≠ j) (cached : t i = some a) :
  27:     ¬ FreshCoverage D
  28:       (Round134.stopped honest shown t n (.ask .simulator i p))
  29:       (Round134.stopped honest' shown' u m (.ask .simulator j q)) t u := by
  30:   exact Round129.cached_changed_read D i j _ _ t u a different cached
  31:
  32: /-- The same issue persists after the ordinary Option projection required by
  33: Round132. The discard constructor requires done none BEFORE the read; it
  34: cannot discard an ask whose continuation later returns none. -/
  35: theorem option_trigger_obstruction {Tape O X : Type}
  36:     (D : Bytes → Bytes → (State ≃ State) → Prop)
  37:     (honest shown honest' shown' : Nat → List State) (n m : Nat)
  38:     (i j : Bytes) (p q : State → Trace Tape O)
  39:     (t u : Table Bytes State) (a : State)
  40:     (f g : List Round134.Read × Round134.Exit O → Option X)
  41:     (different : i ≠ j) (cached : t i = some a) :
  42:     ¬ Round132.StoppedCoverage D
  43:       (Round134.mapOutput f (Round134.stopped honest shown t n (.ask .simulator i p)))
  44:       (Round134.mapOutput g (Round134.stopped honest' shown' u m (.ask .simulator j q))) t u := by
  45:   intro h
  46:   cases h with
  47:   | covered _ _ _ _ coverage =>
  48:       exact Round129.cached_changed_read D i j _ _ t u a different cached coverage
  49:   | retained => exact different rfl
  50:   | fresh _ _ _ _ _ _ _ _ left => rw [cached] at left; contradiction
  51:
  52: /-- The exact source-height Round128 family, lifted with simulator origin.
  53: The whole builder remains in the trace, rather than a fabricated one-read
  54: replacement. Inventories may be arbitrary and different in the two runs. -/
  55: theorem height18_stopped_coverage_obstruction
  56:     (kind : Tree) (own : Leaf) (source : Round84.SourceLeaf kind own)
  57:     (position : own.position = 0)
  58:     (honest shown honest' shown' : Nat → List State) :
  59:     Round129.baseline own.address own.address = none ∧
  60:     ¬ FreshCoverage
  61:       (Round128.LeafSubstitution
  62:         (Round128.replaceLeaf (fun _ _ => 0) own.position (fun _ => 0)) (Round128.replaceLeaf (fun _ _ => 0) own.position (fun _ => 1)))
  63:       (Round134.stopped honest shown
  64:         (put (Round129.baseline own.address) own.address (fun _ => 0)) 0
  65:         (VisitTrace.lift (Tape := SRun) .simulator
  66:           (Round128.nodes (Round89.treeHeight kind) (Round128.replaceLeaf (fun _ _ => 0) own.position (fun _ => 0)) 0)))
  67:       (Round134.stopped honest' shown'
  68:         (put (Round129.baseline own.address) own.address (fun _ => 1)) 0
  69:         (VisitTrace.lift (Tape := SRun) .simulator
  70:           (Round128.nodes (Round89.treeHeight kind) (Round128.replaceLeaf (fun _ _ => 0) own.position (fun _ => 1)) 0)))
  71:       (put (Round129.baseline own.address) own.address (fun _ => 0))
  72:       (put (Round129.baseline own.address) own.address (fun _ => 1)) := by
  73:   refine ⟨by simp [Round129.baseline],?_⟩
  74:   rw [Round89.height_eq,position]
  75:   obtain ⟨p,hp⟩ := Round129.first_parent 17 (Round129.labels (fun _ => 0))
  76:   obtain ⟨q,hq⟩ := Round129.first_parent 17 (Round129.labels (fun _ => 1))
  77:   simp only [Round129.labels] at hp hq
  78:   rw [hp,hq]
  79:   apply retained_trigger_obstruction (a := fun _ => 0)
  80:   · exact Round129.changed_parent
  81:   · have sep := (Round129.source_leaf_ne_parent kind own source
  82:         (Round129.labels (fun _ => 0) 0) (Round129.labels (fun _ => 0) 1)).symm
  83:     have sep' : Fixed.nodeAddress (fun _ => 0) (fun _ => 0) ≠ own.address := by
  84:       simpa [Round129.labels,Round128.replaceLeaf] using sep
  85:     simp [put,Round129.baseline,sep',Round129.labels,Round128.replaceLeaf]
  86:
  87: #print axioms retained_trigger_obstruction
  88: #print axioms option_trigger_obstruction
  89: #print axioms height18_stopped_coverage_obstruction
  90: end AspisRR.Round135
```
