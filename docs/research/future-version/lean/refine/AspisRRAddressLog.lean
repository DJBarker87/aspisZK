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
