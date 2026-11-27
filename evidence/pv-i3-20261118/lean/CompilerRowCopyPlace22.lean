import CompilerRowCopyPair22
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev CLRow := aspis_statement.logup.CopyLogUpRow

def rowP (chi : QM31Exact) (r : CLRow) : QM31Exact := pairT chi r.producer_values r.producer_weights
def rowC (chi : QM31Exact) (r : CLRow) : QM31Exact := pairT chi r.consumer_values r.consumer_weights

def RowCanon (r : CLRow) : Prop :=
  (∀ y ∈ r.producer_weights.val, CanonM31 y) ∧ (∀ y ∈ r.consumer_weights.val, CanonM31 y)

/-- The compressed tagged tuple an endpoint placement writes (the emitted calls, in order). -/
def linkCompressRes (trace : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestTraceV1)
    (tag : aspis_core.field.M31) (tuple : aspis_statement.pool_v1.pair_trace.PoolV1PairCopyTupleV1)
    (lambda : aspis_core.field.QM31) : Result aspis_core.field.QM31 := do
  let a ← aspis_statement.pool_v1.pair_forest_trace.tuple_value trace tuple
  let s ← lift (Array.to_slice a)
  aspis_statement.logup.compress_tagged_tuple tag s lambda

theorem slice_index_mut_read (rows : Slice CLRow) (i : Usize) (row : CLRow) (back : CLRow → Slice CLRow)
    (h : Slice.index_mut_usize rows i=ok (row,back)) :
    i.val<rows.val.length ∧ row=rows.val[i.val]! ∧ back=Slice.set rows i := by
  unfold Slice.index_mut_usize at h
  obtain ⟨x,hx,h⟩ := I1.bind_returns _ _ _ h
  have hp := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hxr,hbk⟩ := hp
  have hb : i.val<rows.val.length := by
    unfold Slice.index_usize at hx
    split at hx
    · simp at hx
    · rename_i y he
      have : rows.val[i.val]?=some y := by simpa only [Slice.getElem?_Usize_eq] using he
      exact (List.getElem?_eq_some_iff.mp this).1
  exact ⟨hb,hxr ▸ slice_index_read_i3 rows i x hx,hbk.symm⟩

theorem place_endpoint_spec (chi : QM31Exact) (rows rows1 : Slice CLRow)
    (trace : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestTraceV1)
    (tag : aspis_core.field.M31) (tuple : aspis_statement.pool_v1.pair_trace.PoolV1PairCopyTupleV1)
    (producer : Bool) (weight : aspis_core.field.M31) (lambda : aspis_core.field.QM31)
    (hr : ∀ r ∈ rows.val, RowCanon r) (cw : CanonM31 weight)
    (success : aspis_statement.pool_v1.pair_forest_trace.place_copy_endpoint rows trace tag tuple producer weight lambda=
      ok (.Ok (),rows1)) :
    ∃ c, linkCompressRes trace tag tuple lambda=ok c ∧
      rows1.val.length=rows.val.length ∧ tuple.row.val<rows.val.length ∧
      (∀ r ∈ rows1.val, RowCanon r) ∧
      (∀ j, j≠tuple.row.val → rows1.val[j]! = rows.val[j]!) ∧
      (producer=true →
        rowP chi rows1.val[tuple.row.val]! = rowP chi rows.val[tuple.row.val]!+copyHelperTerm chi (absQM31 c) (baseToQ (absM31 weight)) ∧
        rowC chi rows1.val[tuple.row.val]! = rowC chi rows.val[tuple.row.val]!) ∧
      (producer=false →
        rowC chi rows1.val[tuple.row.val]! = rowC chi rows.val[tuple.row.val]!+copyHelperTerm chi (absQM31 c) (baseToQ (absM31 weight)) ∧
        rowP chi rows1.val[tuple.row.val]! = rowP chi rows.val[tuple.row.val]!) := by
  unfold aspis_statement.pool_v1.pair_forest_trace.place_copy_endpoint at success
  simp only [lift,bind_ok] at success
  obtain ⟨⟨row,back⟩,hidx,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨hbd,erow,eback⟩ := slice_index_mut_read rows _ row back hidx
  have hcast : (UScalar.cast .Usize tuple.row).val=tuple.row.val := by simp
  rw [hcast] at hbd erow
  have hrc : RowCanon row := by
    apply hr
    rw [erow]
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hbd,Option.getD_some] using List.getElem_mem hbd
  cases producer
  · simp only [Bool.false_eq_true,↓reduceIte] at success
    obtain ⟨o,ho,success⟩ := I1.bind_returns _ _ _ success
    cases o with
    | none => simp at success
    | some found =>
      obtain ⟨hf,hz⟩ := first_zero_weight_spec row.consumer_weights hrc.2 _ ho found rfl
      obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨a1,ha1,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨a2,ha2,success⟩ := I1.bind_returns _ _ _ success
      have e := Prod.mk.inj (Result.ok_injective success)
      have hrows1 : rows1=Slice.set rows (UScalar.cast .Usize tuple.row) { row with consumer_values:=a1,consumer_weights:=a2 } := by
        rw [← e.2,eback]
      have hq' : linkCompressRes trace tag tuple lambda=ok q := by
        simp [linkCompressRes,ha,hq,lift,bind_ok]
      have hsum := pairT_update chi row.consumer_values a1 row.consumer_weights a2 found q weight hf hz ha1 ha2
      have hwcan : ∀ y ∈ a2.val, CanonM31 y :=
        array_update_predicate CanonM31 row.consumer_weights a2 found weight hrc.2 cw ha2
      have hw : rows1.val[tuple.row.val]! = { row with consumer_values:=a1,consumer_weights:=a2 } := by
        rw [hrows1]
        have := Slice.getElem!_Nat_set_eq rows (UScalar.cast .Usize tuple.row) tuple.row.val { row with consumer_values:=a1,consumer_weights:=a2 } ⟨hcast,hbd⟩
        simpa only [Slice.getElem!_Nat_eq] using this
      refine ⟨q,hq',?_,hbd,?_,?_,?_,?_⟩
      · rw [hrows1]; simp
      · intro r hrm
        rw [hrows1] at hrm
        simp only [Slice.set_val_eq] at hrm
        refine I1.list_set_preserves RowCanon rows.val hr _ _ ?_ r hrm
        simp only [RowCanon]
        exact ⟨hrc.1,hwcan⟩
      · intro j hj
        rw [hrows1]
        have := Slice.getElem!_Nat_set_ne rows (UScalar.cast .Usize tuple.row) j { row with consumer_values:=a1,consumer_weights:=a2 } (by rw [hcast]; exact fun h => hj h.symm)
        simpa only [Slice.getElem!_Nat_eq] using this
      · intro hh
        simp at hh
      · intro _
        rw [hw,← erow]
        exact ⟨hsum,rfl⟩
  · simp only [↓reduceIte] at success
    obtain ⟨o,ho,success⟩ := I1.bind_returns _ _ _ success
    cases o with
    | none => simp at success
    | some found =>
      obtain ⟨hf,hz⟩ := first_zero_weight_spec row.producer_weights hrc.1 _ ho found rfl
      obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨a1,ha1,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨a2,ha2,success⟩ := I1.bind_returns _ _ _ success
      have e := Prod.mk.inj (Result.ok_injective success)
      have hrows1 : rows1=Slice.set rows (UScalar.cast .Usize tuple.row) { row with producer_values:=a1,producer_weights:=a2 } := by
        rw [← e.2,eback]
      have hq' : linkCompressRes trace tag tuple lambda=ok q := by
        simp [linkCompressRes,ha,hq,lift,bind_ok]
      have hsum := pairT_update chi row.producer_values a1 row.producer_weights a2 found q weight hf hz ha1 ha2
      have hwcan : ∀ y ∈ a2.val, CanonM31 y :=
        array_update_predicate CanonM31 row.producer_weights a2 found weight hrc.1 cw ha2
      have hw : rows1.val[tuple.row.val]! = { row with producer_values:=a1,producer_weights:=a2 } := by
        rw [hrows1]
        have := Slice.getElem!_Nat_set_eq rows (UScalar.cast .Usize tuple.row) tuple.row.val { row with producer_values:=a1,producer_weights:=a2 } ⟨hcast,hbd⟩
        simpa only [Slice.getElem!_Nat_eq] using this
      refine ⟨q,hq',?_,hbd,?_,?_,?_,?_⟩
      · rw [hrows1]; simp
      · intro r hrm
        rw [hrows1] at hrm
        simp only [Slice.set_val_eq] at hrm
        refine I1.list_set_preserves RowCanon rows.val hr _ _ ?_ r hrm
        simp only [RowCanon]
        exact ⟨hwcan,hrc.2⟩
      · intro j hj
        rw [hrows1]
        have := Slice.getElem!_Nat_set_ne rows (UScalar.cast .Usize tuple.row) j { row with producer_values:=a1,producer_weights:=a2 } (by rw [hcast]; exact fun h => hj h.symm)
        simpa only [Slice.getElem!_Nat_eq] using this
      · intro _
        rw [hw,← erow]
        exact ⟨hsum,rfl⟩
      · intro hh
        simp at hh

#print axioms slice_index_mut_read
#print axioms place_endpoint_spec
end I3
