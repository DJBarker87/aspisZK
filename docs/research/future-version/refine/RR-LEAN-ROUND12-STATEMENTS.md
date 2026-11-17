# Round 12 complete new sources and theorem statements

Compiler-expanded `#check` statements and `#print axioms` are in the successful
receipts. These sources include all definitions hidden by those statements.

## AspisRRAddressLog

```lean
import AspisRRStoppedLog

/-! Reindex an ordinary program without dropping, deduplicating or moving reads.
No finite-support or concrete provider conformance is asserted here. -/
set_option autoImplicit false
namespace AspisRR.AddressLog
open AspisV8R19.MemoizedProgramLaw
variable {I J A O : Type}

def mapProgram (address : I → J) : Program I A O → Program J A O
  | .done o => .done o
  | .ask i k => .ask (address i) (fun a => mapProgram address (k a))

def mapView (address : I → J) (r : View I A O) : View J A O :=
  (r.1.map (fun p => (address p.1,p.2)),r.2)

theorem eval_mapProgram (address : I → J) (p : Program I A O) (H : J → A) :
    eval H (mapProgram address p) = mapView address (eval (H ∘ address) p) := by
  induction p with
  | done o => rfl
  | ask i k ih => simp [mapProgram, eval, mapView, ih, Function.comp_def]

theorem mapView_cost (address : I → J) (r : View I A O) :
    (mapView address r).1.length = r.1.length := by
  exact List.length_map _

theorem mapped_materialization_cost (address : I → J) (before : List (I × A))
    (order : List I) (k : List A → Program I A O) (H : J → A) :
    ((mapView address (before,())).1 ++
      (eval H (mapProgram address (MaterializedLog.readThen order k))).1).length =
      before.length + order.length + (eval (H ∘ address) (k (order.map (H ∘ address)))).1.length := by
  rw [eval_mapProgram]
  simp only [mapView, List.length_append, List.length_map, MaterializedLog.readThen_cost,
    Nat.add_assoc]

/-- Injective byte/address encoding preserves the shared lazy-table law, not
just evaluation at a fixed oracle. Cache hits and fresh reads agree exactly. -/
theorem lazyMean_mapProgram [DecidableEq I] [DecidableEq J]
    [Fintype A] [Nonempty A] (address : I ↪ J) (p : Program I A O)
    (t : AspisV8PairedCommitment.Table J A) (score : View J A O → ℚ) :
    lazyMean (mapProgram address p) t score =
      lazyMean p (t ∘ address)
        (fun r => score (mapView address r)) := by
  open AspisV8PairedCommitment AspisV8R19.OracleResampling in
  induction p generalizing t score with
  | done o => rfl
  | ask i k ih =>
    simp only [mapProgram, lazyMean, Function.comp_apply]
    cases ht : t (address i) with
    | some a =>
      simp only [ht]
      simpa only [mapView, List.map_cons] using
        ih a t (fun r => score ((address i,a)::r.1,r.2))
    | none =>
      simp only [ht]
      apply mean_congr
      intro a
      rw [ih]
      have hp : (put t (address i) a) ∘ address = put (t ∘ address) i a := by
        funext j
        simp only [Function.comp_apply, put, address.injective.eq_iff]
      simp only [hp, mapView, List.map_cons]

#check @lazyMean_mapProgram
#print axioms lazyMean_mapProgram
#check @eval_mapProgram
#print axioms eval_mapProgram
#check @mapView_cost
#print axioms mapView_cost
#check @mapped_materialization_cost
#print axioms mapped_materialization_cost
end AspisRR.AddressLog
```

## AspisRRKSLog

```lean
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
```

## AspisRRCallCost

```lean
import AspisRRComposition

/-! Arithmetic projection of the cited digest inventory. These are bounds on
an explicit ledger, not a refinement of the emitted prover or its retry loop.
The source obligations for filling this ledger remain named in the record. -/
set_option autoImplicit false
namespace AspisRR.CallCost

/-- Producer, sampler refills, conservative full publication finish, and
one reservation-hash allowance, charged at EVERY entered attempt. -/
def attemptEnvelope (maskRefills dRefills : Nat) : Nat :=
  12*262144 + 118 + maskRefills + dRefills + 1526 + 1

/-- Source-reading candidate only; not the value of the endpoint's c_P. -/
def proverEnvelope : Nat := 8 * 3225197

theorem refill_projection (maskCells maskRefills dRefills : Nat)
    (cells : maskCells ≤ 16*1024)
    (mask : maskRefills ≤ 2*(maskCells+18432))
    (d : dRefills ≤ 8192) :
    attemptEnvelope maskRefills dRefills ≤ 3225197 := by
  unfold attemptEnvelope
  omega

theorem ledger_sum (costs : List Nat) (cap : Nat)
    (bounded : ∀ c ∈ costs, c ≤ cap) : costs.sum ≤ costs.length*cap := by
  induction costs with
  | nil => simp
  | cons c cs ih =>
    have hc := bounded c (by simp)
    have hs := ih (fun a ha => bounded a (by simp [ha]))
    simp only [List.sum_cons, List.length_cons]
    nlinarith

/-- At most eight ledger entries, each bounded by the per-attempt envelope.
Neither the source eight-attempt cap nor source ledger correspondence is
assumed proved by this generic arithmetic statement. -/
theorem eight_attempt_projection (costs : List Nat)
    (attempts : costs.length ≤ 8)
    (perAttempt : ∀ c ∈ costs, c ≤ 3225197) :
    costs.sum ≤ proverEnvelope := by
  have hs := ledger_sum costs 3225197 perAttempt
  unfold proverEnvelope
  nlinarith

theorem proverEnvelope_value : proverEnvelope = 25801576 := by
  norm_num [proverEnvelope]

#check @refill_projection
#print axioms refill_projection
#check @ledger_sum
#print axioms ledger_sum
#check @eight_attempt_projection
#print axioms eight_attempt_projection
#check @proverEnvelope_value
#print axioms proverEnvelope_value
end AspisRR.CallCost
```
