import CompilerRowCopyHvals25
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

/-- Row `r` of `rows` holds the pair `(c, w)` in one of its two slots on the given side. -/
def SlotHas25 (rows : Slice CLRow) (r : Nat) (producer : Bool) (c : aspis_core.field.QM31)
    (w : aspis_core.field.M31) : Prop :=
  ∃ s : Nat, s < 2 ∧ (if producer = true then
    (rows.val[r]!.producer_values[s]! = c ∧ rows.val[r]!.producer_weights[s]! = w) else
    (rows.val[r]!.consumer_values[s]! = c ∧ rows.val[r]!.consumer_weights[s]! = w))

theorem place_endpoint_mem25 (rows rows1 : Slice CLRow) (trace : PoolV1PairForestTraceV1)
    (tag : aspis_core.field.M31) (tuple : PoolV1PairCopyTupleV1) (producer : Bool)
    (weight : aspis_core.field.M31) (lambda : aspis_core.field.QM31)
    (hr : ∀ r ∈ rows.val, RowCanon r)
    (success : place_copy_endpoint rows trace tag tuple producer weight lambda = ok (.Ok (),rows1)) :
    ∃ c, linkCompressRes trace tag tuple lambda = ok c ∧ tuple.row.val < rows.val.length ∧
      SlotHas25 rows1 tuple.row.val producer c weight ∧
      ∀ r p c' w', SlotHas25 rows r p c' w' → ¬ absM31 w' = 0 → SlotHas25 rows1 r p c' w' := by
  unfold place_copy_endpoint at success
  simp only [lift,bind_ok] at success
  obtain ⟨⟨row,back⟩,hidx,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨hbd,erow,eback⟩ := slice_index_mut_read rows _ row back hidx
  have hcast : (UScalar.cast .Usize tuple.row).val = tuple.row.val := by simp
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
      have hrows1 : rows1 = Slice.set rows (UScalar.cast .Usize tuple.row) { row with consumer_values := a1,consumer_weights := a2 } := by
        rw [← e.2,eback]
      have hq' : linkCompressRes trace tag tuple lambda = ok q := by
        simp [linkCompressRes,ha,hq,lift,bind_ok]
      have hw : rows1.val[tuple.row.val]! = { row with consumer_values := a1,consumer_weights := a2 } := by
        rw [hrows1]
        have := Slice.getElem!_Nat_set_eq rows (UScalar.cast .Usize tuple.row) tuple.row.val { row with consumer_values := a1,consumer_weights := a2 } ⟨hcast,hbd⟩
        simpa only [Slice.getElem!_Nat_eq] using this
      have hframe : ∀ j, j ≠ tuple.row.val → rows1.val[j]! = rows.val[j]! := by
        intro j hj
        rw [hrows1]
        have := Slice.getElem!_Nat_set_ne rows (UScalar.cast .Usize tuple.row) j { row with consumer_values := a1,consumer_weights := a2 } (by rw [hcast]; exact fun h => hj h.symm)
        simpa only [Slice.getElem!_Nat_eq] using this
      have lv := arr2_length row.consumer_values
      have lw := arr2_length row.consumer_weights
      refine ⟨q,hq',hbd,?_,?_⟩
      · refine ⟨found.val,hf,?_⟩
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [hw]
        exact ⟨I2.update_read_written row.consumer_values a1 found q (by omega) ha1,
          I2.update_read_written row.consumer_weights a2 found weight (by omega) ha2⟩
      · rintro r p c' w' ⟨s,hs,hsh⟩ hw0
        by_cases hrr : r = tuple.row.val
        · subst hrr
          refine ⟨s,hs,?_⟩
          rw [hw]
          cases p
          · simp only [Bool.false_eq_true,↓reduceIte] at hsh ⊢
            rw [← erow] at hsh
            have hsne : found.val ≠ s := by
              intro he
              apply hw0
              rw [← hsh.2,← he]
              exact hz
            exact ⟨(I2.update_read_frame row.consumer_values a1 found q s hsne ha1).trans hsh.1,
              (I2.update_read_frame row.consumer_weights a2 found weight s hsne ha2).trans hsh.2⟩
          · simp only [↓reduceIte] at hsh ⊢
            rw [← erow] at hsh
            exact hsh
        · refine ⟨s,hs,?_⟩
          rw [hframe r hrr]
          exact hsh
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
      have hrows1 : rows1 = Slice.set rows (UScalar.cast .Usize tuple.row) { row with producer_values := a1,producer_weights := a2 } := by
        rw [← e.2,eback]
      have hq' : linkCompressRes trace tag tuple lambda = ok q := by
        simp [linkCompressRes,ha,hq,lift,bind_ok]
      have hw : rows1.val[tuple.row.val]! = { row with producer_values := a1,producer_weights := a2 } := by
        rw [hrows1]
        have := Slice.getElem!_Nat_set_eq rows (UScalar.cast .Usize tuple.row) tuple.row.val { row with producer_values := a1,producer_weights := a2 } ⟨hcast,hbd⟩
        simpa only [Slice.getElem!_Nat_eq] using this
      have hframe : ∀ j, j ≠ tuple.row.val → rows1.val[j]! = rows.val[j]! := by
        intro j hj
        rw [hrows1]
        have := Slice.getElem!_Nat_set_ne rows (UScalar.cast .Usize tuple.row) j { row with producer_values := a1,producer_weights := a2 } (by rw [hcast]; exact fun h => hj h.symm)
        simpa only [Slice.getElem!_Nat_eq] using this
      have lv := arr2_length row.producer_values
      have lw := arr2_length row.producer_weights
      refine ⟨q,hq',hbd,?_,?_⟩
      · refine ⟨found.val,hf,?_⟩
        simp only [↓reduceIte]
        rw [hw]
        exact ⟨I2.update_read_written row.producer_values a1 found q (by omega) ha1,
          I2.update_read_written row.producer_weights a2 found weight (by omega) ha2⟩
      · rintro r p c' w' ⟨s,hs,hsh⟩ hw0
        by_cases hrr : r = tuple.row.val
        · subst hrr
          refine ⟨s,hs,?_⟩
          rw [hw]
          cases p
          · simp only [Bool.false_eq_true,↓reduceIte] at hsh ⊢
            rw [← erow] at hsh
            exact hsh
          · simp only [↓reduceIte] at hsh ⊢
            rw [← erow] at hsh
            have hsne : found.val ≠ s := by
              intro he
              apply hw0
              rw [← hsh.2,← he]
              exact hz
            exact ⟨(I2.update_read_frame row.producer_values a1 found q s hsne ha1).trans hsh.1,
              (I2.update_read_frame row.producer_weights a2 found weight s hsne ha2).trans hsh.2⟩
        · refine ⟨s,hs,?_⟩
          rw [hframe r hrr]
          exact hsh

theorem place_link_mem25 (rows rows1 : Slice CLRow) (trace : PoolV1PairForestTraceV1)
    (link : PoolV1PairCopyLinkV1) (weight : aspis_core.field.M31) (lambda : aspis_core.field.QM31)
    (hr : ∀ r ∈ rows.val, RowCanon r) (cw : CanonM31 weight)
    (hlen : rows.val.length = 1024)
    (success : place_copy_link rows trace link weight lambda = ok (.Ok (),rows1)) :
    ∃ cP cC, linkCompressRes trace link.tag link.producer lambda = ok cP ∧
      linkCompressRes trace link.tag link.consumer lambda = ok cC ∧
      (¬ absM31 weight = 0 → SlotHas25 rows1 link.producer.row.val true cP weight ∧
        SlotHas25 rows1 link.consumer.row.val false cC weight) ∧
      ∀ r p c' w', SlotHas25 rows r p c' w' → ¬ absM31 w' = 0 → SlotHas25 rows1 r p c' w' := by
  unfold place_copy_link at success
  obtain ⟨⟨r1,rowsM⟩,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cf,hcf,success⟩ := I1.bind_returns _ _ _ success
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
  | Ok u =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    simp only at success
    obtain ⟨canM,effM⟩ := place_endpoint_effect 0 rows rowsM _ link.tag link.producer true weight lambda hr cw h1
    obtain ⟨cP,hcP,b1,s1,k1⟩ := place_endpoint_mem25 rows rowsM trace link.tag link.producer true weight lambda hr h1
    obtain ⟨cC,hcC,b2,s2,k2⟩ := place_endpoint_mem25 rowsM rows1 trace link.tag link.consumer false weight lambda canM success
    refine ⟨cP,cC,hcP,hcC,fun hw0 => ⟨k2 _ _ _ _ s1 hw0,s2⟩,?_⟩
    intro r p c' w' hsh hw0
    exact k2 _ _ _ _ (k1 _ _ _ _ hsh hw0) hw0

#print axioms place_endpoint_mem25
#print axioms place_link_mem25
end I3
