import AspisRRAddressLog
import AspisRRHonestIdeal

/-! Ghost-table transport for the existing KS event on the complete combined
log. This is a finite-address model theorem, not a source provider instance or
an application of the Rust KS bound to the full RR ideal family. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSLog
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8PairedCommitment AspisRR.GhostTable AspisRR.LazyContext
open AspisRR.MaterializedLog AspisRR.AddressLog AspisRR.HonestIdeal
variable {I O : Type}

/-- Literal extractor view of the byte-addressed ordinary program. The whole
materialization prefix is passed to the existing cut-based extractor. -/
theorem extractor_view_materialized (address : I → Bytes) (H : Bytes → State)
    (before : List (I × State)) (order : List I)
    (k : List State → Program I State (Outcome × Bool)) :
    extractorView (mapView address
      (before ++ (eval (H ∘ address) (readThen order k)).1,
        (eval (H ∘ address) (readThen order k)).2)) =
      ((before ++ order.map (fun i => (i,H (address i))) ++
          (eval (H ∘ address) (k (order.map (H ∘ address)))).1).map
          (fun p => (address p.1,p.2)),
        (((eval (H ∘ address) (k (order.map (H ∘ address)))).2.1.forgery.statement,
          (eval (H ∘ address) (k (order.map (H ∘ address)))).2.1.forgery.proof),
          (eval (H ∘ address) (k (order.map (H ∘ address)))).2.2)) := by
  rw [eval_readThen]
  simp only [extractorView, mapView, List.append_assoc, Function.comp_def]

/-- Exact equality of the actual KS coin score, including the conflict arm.
Address selection/order are functions of the reached prefix, before labels.
All byte aliases must already be represented by one coordinate; using an
embedding makes that representation requirement explicit. -/
theorem stopped_KS_log [DecidableEq I] [Fintype I] (address : I ↪ Bytes) (pre : Program I State O)
    (t : Table I State) (reserve : View I State O → Finset I)
    (order : (r : View I State O) → List (reserve r))
    (k : View I State O → List State → Program I State (Outcome × Bool))
    (conflict : View I State O → ℚ) :
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, finalTable t r.1 i = none then
        mean (fun H => mean (fun labels : reserve r → State =>
          let v := eval (complete (finalTable t r.1) (splice (reserve r) H labels))
            (k r ((order r).map labels))
          coinScore KSFailure (mapView address
            (r.1 ++ (order r).map (fun i => (i.val,labels i)) ++ v.1,v.2))))
      else conflict r) =
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, finalTable t r.1 i = none then
        lazyMean (readThen ((order r).map Subtype.val) (k r)) (finalTable t r.1)
          (fun v => coinScore KSFailure (mapView address (r.1 ++ v.1,v.2)))
      else conflict r) :=
  stopped_charged_log pre t reserve order k
    (fun _ v => coinScore KSFailure (mapView address v)) conflict

/-- At a fresh fixed-address cut, the ghost KS score is exactly that of an
ordinary BYTE-oracle algorithm at the saved BYTE table. The prefix remains
in the extractor view, and materialization reads remain in the algorithm.
The caller must supply the actual prefix/table and chronological provider. -/
theorem byte_KS_log [DecidableEq I] [Fintype I]
    (address : I ↪ Bytes) (before : List (Bytes × State))
    (t : Table Bytes State) (reserved : Finset I)
    (fresh : ∀ i ∈ reserved, t (address i) = none)
    (order : List reserved) (k : List State → Program I State (Outcome × Bool)) :
    mean (fun H => mean (fun labels : reserved → State =>
      let v := eval (complete (t ∘ address) (splice reserved H labels)) (k (order.map labels))
      let r := mapView address (order.map (fun i => (i.val,labels i)) ++ v.1,v.2)
      coinScore KSFailure (before ++ r.1,r.2))) =
    lazyMean (mapProgram address (readThen (order.map Subtype.val) k)) t
      (fun r => coinScore KSFailure (before ++ r.1,r.2)) := by
  rw [lazyMean_mapProgram]
  exact charged_lazy_completion reserved (t ∘ address) fresh order k
    (fun v => let r := mapView address v
              coinScore KSFailure (before ++ r.1,r.2))

#check @byte_KS_log
#print axioms byte_KS_log
#check @extractor_view_materialized
#print axioms extractor_view_materialized
#check @stopped_KS_log
#print axioms stopped_KS_log
end AspisRR.KSLog
end
