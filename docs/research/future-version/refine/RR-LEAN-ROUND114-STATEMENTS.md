# Round 114 complete source

These helpers do not prove the requested E'_j product bound.

```lean
   1: import AspisRR113ChronologicalEvent
   2: import AspisRR103PriorKernel
   3: 
   4: /-! Fixed-prefix coverage and the remaining gate-transport issue.
   5: These results do not establish the chronological E'_j product bound. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisRR.Round114
   9: open FS FS2 AspisV8PairedCommitment
  10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12: open AspisV8R19.OracleResampling
  13: attribute [local instance] Classical.propDecidable
  14: 
  15: /-- The actual scanner kernel at a deterministic prefix, with an explicit
  16: cardinality envelope. No large binomial coefficient is evaluated. -/
  17: theorem capped_prefix_scanner {O : Type}
  18:     (iv : State) (Q k : Nat) (x : AspisRR.Public) (absorb : Bytes)
  19:     (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
  20:     (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
  21:     (before : List (Bytes × State)) (t : Table Bytes State)
  22:     (cached : ∀ av ∈ before, t av.1 = some av.2)
  23:     (p : Program Bytes State O) (M : Finset (Fin (2^18)))
  24:     (cap : M.card ≤ 264*k) :
  25:     lazyMean p t (fun r => if Round102.ChainScannerEvent iv Q before t absorb
  26:       (Round102.RawScannerInside M) r then 1 else 0) ≤ Round44.coverage k := by
  27:   apply le_trans (Round102.earliestQ22_coverage iv Q x absorb kind frame
  28:     notAdvance notSqueeze before t cached p M)
  29:   unfold Round44.coverage
  30:   apply div_le_div_of_nonneg_right _ (by positivity)
  31:   exact_mod_cast Nat.choose_le_choose 22 cap
  32: 
  33: /-- A fixed prefix gate can be factored out. G has no continuation argument.
  34: This is a local deterministic-prefix theorem, not a measurability premise
  35: or a new law for the finalIndex gate. -/
  36: theorem fixed_gate_prefix_scanner {O : Type}
  37:     (iv : State) (Q k : Nat) (x : AspisRR.Public) (absorb : Bytes)
  38:     (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
  39:     (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
  40:     (before : List (Bytes × State)) (t : Table Bytes State)
  41:     (cached : ∀ av ∈ before, t av.1 = some av.2)
  42:     (p : Program Bytes State O) (M : Finset (Fin (2^18)))
  43:     (cap : M.card ≤ 264*k) (G : Prop) :
  44:     lazyMean p t (fun r => if G ∧ Round102.ChainScannerEvent iv Q before t absorb
  45:       (Round102.RawScannerInside M) r then 1 else 0) ≤
  46:       (if G then (1 : ℚ) else 0) * Round44.coverage k := by
  47:   by_cases h : G
  48:   · simp only [h,true_and,ite_true,one_mul]
  49:     exact capped_prefix_scanner iv Q k x absorb kind frame notAdvance notSqueeze
  50:       before t cached p M cap
  51:   · simp only [h,false_and,ite_false,zero_mul]
  52:     exact le_of_eq (FS.lazyMean_const p t 0)
  53: 
  54: /-- What chronological disintegration actually gives for a joint event/gate:
  55: the complete-observation gate remains INSIDE the suffix expectation. -/
  56: theorem joint_trace_disintegration {O : Type} (j : Nat)
  57:     (T : AspisRR.VisitTrace.Trace PVSim.Round23.Provenance.SRun O) (t : Table Bytes State)
  58:     (event gate : Round104.Observation O → Prop) :
  59:     lazyMean (Round104.materialize T) t
  60:       (fun r => if event r.2 ∧ gate r.2 then (1 : ℚ) else 0) =
  61:     lazyMean (Round104.stopAt j (Round104.materialize T) t) t (fun r =>
  62:       match r.2 with
  63:       | .inl o => if event o ∧ gate o then (1 : ℚ) else 0
  64:       | .inr (u,q) => lazyMean q u
  65:           (fun s => if event s.2 ∧ gate s.2 then (1 : ℚ) else 0)) :=
  66:   Round104.trace_indexed_law j T t
  67:     (fun o => if event o ∧ gate o then (1 : ℚ) else 0)
  68: 
  69: /-- A diagnostic for the proposed *generic inference*, on two equiprobable
  70: outcomes. This is not a counterexample to the Aspis experiment or E'_j.
  71: An unweighted event bound cannot be multiplied by an arbitrary suffix gate. -/
  72: theorem arbitrary_gate_product_inference_fails :
  73:     let event : Fin 2 → Prop := fun i => i = 0
  74:     let gate : Fin 2 → Prop := fun i => i = 0
  75:     mean (fun i => if event i then (1 : ℚ) else 0) = (1 : ℚ)/2 ∧
  76:     ¬ (mean (fun i => if event i ∧ gate i then (1 : ℚ) else 0) ≤
  77:       mean (fun i => if gate i then (1 : ℚ) else 0) * ((1 : ℚ)/2)) := by
  78:   norm_num [mean,Fin.sum_univ_two]
  79: 
  80: #print axioms capped_prefix_scanner
  81: #print axioms fixed_gate_prefix_scanner
  82: #print axioms joint_trace_disintegration
  83: #print axioms arbitrary_gate_product_inference_fails
  84: end AspisRR.Round114
  85: end
```
