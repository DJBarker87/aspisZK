# Round 129 — complete source statements and definitions

All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR129CoverageObstruction.lean

SHA256: f806c2acf9260eac8ccaaace61aa432ee3be7119461d1309d3ab39d037ac76c6

```lean
   1: import AspisRR128ExactLeafSubstitution
   2: 
   3: /-! A cache obstruction to the proposed Round129 premise discharge. Reading
   4: all completed-build addresses is not FreshCoverage. This is a model diagnostic,
   5: not a counterexample to the complete security game or to its probability bound. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisRR.Round129
   9: open FS FS2 AspisV8PairedCommitment AspisR1
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisV8R19.OracleResampling AspisV8R19.DuplexFrames
  12: open AspisV8R19.SourceDuplexStep
  13: open AspisRR.Repaired AspisRR.Operational
  14: open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
  15: open Round128
  16: attribute [local instance] Classical.propDecidable
  17: 
  18: /-- Every positive-height builder first asks its leftmost bottom parent.
  19: The complete continuation remains present; no height18 expansion is used. -/
  20: theorem first_parent (n : Nat) (l : Nat → State) :
  21:     ∃ k : State → Program Bytes State State,
  22:       nodes (n+1) l 0 = .ask (Fixed.nodeAddress (l 0) (l 1)) k := by
  23:   induction n with
  24:   | zero => exact ⟨fun a => .done a,rfl⟩
  25:   | succ n ih =>
  26:       obtain ⟨k,h⟩ := ih
  27:       change ∃ k, AspisV8R19.OracleProgramOps.bind (nodes (n+1) l 0)
  28:         (fun a => AspisV8R19.OracleProgramOps.bind (nodes (n+1) l 1)
  29:           (fun b => .ask (Fixed.nodeAddress a b) (fun root => .done root))) = _
  30:       rw [h]
  31:       exact ⟨_,rfl⟩
  32: 
  33: /-- A moved address cannot use a cached left cell, for ANY substitution D.
  34: This is constructor inversion, independent of control or answer bijections. -/
  35: theorem cached_changed_read {O : Type}
  36:     (D : Bytes → Bytes → (State ≃ State) → Prop)
  37:     (i j : Bytes) (p q : State → Program Bytes State O)
  38:     (t u : Table Bytes State) (a : State)
  39:     (different : i ≠ j) (cached : t i = some a) :
  40:     ¬ FreshCoverage D (.ask i p) (.ask j q) t u := by
  41:   intro h
  42:   cases h with
  43:   | retained => exact different rfl
  44:   | fresh _ _ _ _ _ _ _ _ left => rw [cached] at left; contradiction
  45: 
  46: /-- A concrete common baseline keeps the owning leaf fresh and every other
  47: address absent except one bottom parent. Parent cache hits are legal memoised reads. -/
  48: def baseline (leaf : Bytes) : Table Bytes State :=
  49:   fun i => if i = leaf then none
  50:     else if i = Fixed.nodeAddress (fun _ => 0) (fun _ => 0)
  51:     then some (fun _ => 0) else none
  52: 
  53: def labels (v : State) : Nat → State := replaceLeaf (fun _ _ => 0) 0 v
  54: 
  55: theorem source_leaf_ne_parent (kind : Tree) (own : Leaf)
  56:     (source : Round84.SourceLeaf kind own) (a b : State) :
  57:     own.address ≠ Fixed.nodeAddress a b := by
  58:   intro h
  59:   have byte : (0x10 : Fin 256) = 0x12 := Option.some.inj (congrArg List.head? h)
  60:   exact (by decide : (0x10 : Fin 256) ≠ 0x12) byte
  61: 
  62: theorem changed_parent :
  63:     Fixed.nodeAddress (labels (fun _ => 0) 0) (labels (fun _ => 0) 1) ≠
  64:     Fixed.nodeAddress (labels (fun _ => 1) 0) (labels (fun _ => 1) 1) := by
  65:   intro h
  66:   have byte : (0 : Fin 256) = 1 := Option.some.inj
  67:     (congrArg (fun bs : Bytes => bs[1]?) h)
  68:   exact (by decide : (0 : Fin 256) ≠ 1) byte
  69: 
  70: /-- The exact Round128 height18 coverage premise fails with a fresh source
  71: owning leaf at position0 and a retained parent baseline. All later reads and
  72: the returned root are still executed by nodes; failure is at its first read. -/
  73: theorem height18_coverage_obstruction (kind : Tree) (own : Leaf)
  74:     (source : Round84.SourceLeaf kind own) (position : own.position = 0) :
  75:     baseline own.address own.address = none ∧
  76:     ¬ (∀ v w, FreshCoverage
  77:       (LeafSubstitution (replaceLeaf (fun _ _ => 0) own.position v)
  78:         (replaceLeaf (fun _ _ => 0) own.position w))
  79:       (nodes (Round89.treeHeight kind) (replaceLeaf (fun _ _ => 0) own.position v) 0)
  80:       (nodes (Round89.treeHeight kind) (replaceLeaf (fun _ _ => 0) own.position w) 0)
  81:       (put (baseline own.address) own.address v)
  82:       (put (baseline own.address) own.address w)) := by
  83:   refine ⟨by simp [baseline],?_⟩
  84:   intro all
  85:   have h := all (fun _ => 0) (fun _ => 1)
  86:   rw [Round89.height_eq,position] at h
  87:   change FreshCoverage _ (nodes 18 (labels (fun _ => 0)) 0)
  88:     (nodes 18 (labels (fun _ => 1)) 0) _ _ at h
  89:   obtain ⟨p,hp⟩ := first_parent 17 (labels (fun _ => 0))
  90:   obtain ⟨q,hq⟩ := first_parent 17 (labels (fun _ => 1))
  91:   rw [hp,hq] at h
  92:   apply cached_changed_read _ _ _ p q _ _ (fun _ => 0) changed_parent ?_ h
  93:   have sep := (source_leaf_ne_parent kind own source
  94:     (labels (fun _ => 0) 0) (labels (fun _ => 0) 1)).symm
  95:   simp [put,baseline,sep,labels,replaceLeaf]
  96: 
  97: #print axioms first_parent
  98: #print axioms cached_changed_read
  99: #print axioms source_leaf_ne_parent
 100: #print axioms changed_parent
 101: #print axioms height18_coverage_obstruction
 102: end AspisRR.Round129
```
