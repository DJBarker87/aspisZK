import AspisRR113ChronologicalEvent
import AspisRR103PriorKernel

/-! Fixed-prefix coverage and the remaining gate-transport issue.
These results do not establish the chronological E'_j product bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round114
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- The actual scanner kernel at a deterministic prefix, with an explicit
cardinality envelope. No large binomial coefficient is evaluated. -/
theorem capped_prefix_scanner {O : Type}
    (iv : State) (Q k : Nat) (x : AspisRR.Public) (absorb : Bytes)
    (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
    (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
    (before : List (Bytes × State)) (t : Table Bytes State)
    (cached : ∀ av ∈ before, t av.1 = some av.2)
    (p : Program Bytes State O) (M : Finset (Fin (2^18)))
    (cap : M.card ≤ 264*k) :
    lazyMean p t (fun r => if Round102.ChainScannerEvent iv Q before t absorb
      (Round102.RawScannerInside M) r then 1 else 0) ≤ Round44.coverage k := by
  apply le_trans (Round102.earliestQ22_coverage iv Q x absorb kind frame
    notAdvance notSqueeze before t cached p M)
  unfold Round44.coverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose 22 cap

/-- A fixed prefix gate can be factored out. G has no continuation argument.
This is a local deterministic-prefix theorem, not a measurability premise
or a new law for the finalIndex gate. -/
theorem fixed_gate_prefix_scanner {O : Type}
    (iv : State) (Q k : Nat) (x : AspisRR.Public) (absorb : Bytes)
    (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
    (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
    (before : List (Bytes × State)) (t : Table Bytes State)
    (cached : ∀ av ∈ before, t av.1 = some av.2)
    (p : Program Bytes State O) (M : Finset (Fin (2^18)))
    (cap : M.card ≤ 264*k) (G : Prop) :
    lazyMean p t (fun r => if G ∧ Round102.ChainScannerEvent iv Q before t absorb
      (Round102.RawScannerInside M) r then 1 else 0) ≤
      (if G then (1 : ℚ) else 0) * Round44.coverage k := by
  by_cases h : G
  · simp only [h,true_and,ite_true,one_mul]
    exact capped_prefix_scanner iv Q k x absorb kind frame notAdvance notSqueeze
      before t cached p M cap
  · simp only [h,false_and,ite_false,zero_mul]
    exact le_of_eq (FS.lazyMean_const p t 0)

/-- What chronological disintegration actually gives for a joint event/gate:
the complete-observation gate remains INSIDE the suffix expectation. -/
theorem joint_trace_disintegration {O : Type} (j : Nat)
    (T : AspisRR.VisitTrace.Trace PVSim.Round23.Provenance.SRun O) (t : Table Bytes State)
    (event gate : Round104.Observation O → Prop) :
    lazyMean (Round104.materialize T) t
      (fun r => if event r.2 ∧ gate r.2 then (1 : ℚ) else 0) =
    lazyMean (Round104.stopAt j (Round104.materialize T) t) t (fun r =>
      match r.2 with
      | .inl o => if event o ∧ gate o then (1 : ℚ) else 0
      | .inr (u,q) => lazyMean q u
          (fun s => if event s.2 ∧ gate s.2 then (1 : ℚ) else 0)) :=
  Round104.trace_indexed_law j T t
    (fun o => if event o ∧ gate o then (1 : ℚ) else 0)

/-- A diagnostic for the proposed *generic inference*, on two equiprobable
outcomes. This is not a counterexample to the Aspis experiment or E'_j.
An unweighted event bound cannot be multiplied by an arbitrary suffix gate. -/
theorem arbitrary_gate_product_inference_fails :
    let event : Fin 2 → Prop := fun i => i = 0
    let gate : Fin 2 → Prop := fun i => i = 0
    mean (fun i => if event i then (1 : ℚ) else 0) = (1 : ℚ)/2 ∧
    ¬ (mean (fun i => if event i ∧ gate i then (1 : ℚ) else 0) ≤
      mean (fun i => if gate i then (1 : ℚ) else 0) * ((1 : ℚ)/2)) := by
  norm_num [mean,Fin.sum_univ_two]

#print axioms capped_prefix_scanner
#print axioms fixed_gate_prefix_scanner
#print axioms joint_trace_disintegration
#print axioms arbitrary_gate_product_inference_fails
end AspisRR.Round114
end
