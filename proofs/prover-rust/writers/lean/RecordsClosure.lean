import RecordFrontier
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.payment_relation
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private theorem zero8_canonical : CanonArray ZERO8 := by
  unfold ZERO8
  exact array_repeat_canonical 8#usize 0#u32 (by simp [CanonM])

private theorem recipient_return (rawClosed : RawConversionClosure) rec out
    (hc : ∀ note, rec = some note → CanonDigest note.owner_key)
    (h : core.option.Option.map records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328 rec () = ok out) :
    CanonArray (core.option.Option.unwrap_or out ZERO8) := by
  cases rec with
  | none =>
    simp only [core.option.Option.map] at h
    have he := Result.ok_injective h
    rw [← he]
    exact zero8_canonical
  | some note =>
    simp only [core.option.Option.map, records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
      records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once] at h
    obtain ⟨a, ha, h⟩ := bind_returns _ _ _ h
    have ca := rawClosed _ _ (hc note rfl) ha
    have he := Result.ok_injective h
    rw [← he]
    exact ca

private theorem recipient_1_return (rawClosed : RawConversionClosure) rec out
    (hc : ∀ note, rec = some note → CanonDigest note.salt)
    (h : core.option.Option.map records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328 rec () = ok out) :
    CanonArray (core.option.Option.unwrap_or out ZERO8) := by
  cases rec with
  | none =>
    simp only [core.option.Option.map] at h
    have he := Result.ok_injective h
    rw [← he]
    exact zero8_canonical
  | some note =>
    simp only [core.option.Option.map, records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
      records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once] at h
    obtain ⟨a, ha, h⟩ := bind_returns _ _ _ h
    have ca := rawClosed _ _ (hc note rfl) ha
    have he := Result.ok_injective h
    rw [← he]
    exact ca

theorem records_closure (std : StdFromFnPreserves) : RecordsClosure := by
  have rawClosed := raw_conversion_closure std
  intro platform input rec chg snapshot asset out w p scan hin hout hchg h
  unfold records at h
  simp only [lift, bind_ok] at h
  obtain ⟨other, hother, h⟩ := bind_returns _ _ _ h
  have cother : CanonDigest other := by
    split at hother
    · have he := Result.ok_injective hother
      rw [← he]
      exact scan.first_commitment
    · have he := Result.ok_injective hother
      rw [← he]
      exact scan.second_commitment
  obtain ⟨⟨bits, sibs⟩, hloop, h⟩ := bind_returns _ _ _ h
  have hbits : ∀ x ∈ (Array.repeat 24#usize 0#u32).val, x.val ≤ 1 :=
    array_repeat_preserves _ _ _ (by simp)
  have hsibs := array_repeat_preserves (fun d : Array U32 8#usize => CanonArray d)
    24#usize (Array.repeat 8#usize 0#u32)
    (array_repeat_canonical 8#usize 0#u32 (by simp [CanonM]))
  have loopC := records_loop_return rawClosed _ _ _ _ _ _ _ _ _ scan.super_root
    scan.membership cother hbits hsibs hloop
  obtain ⟨empty, hempty, h⟩ := bind_returns _ _ _ h
  have cempty := empty_roots_closure _ hempty
  obtain ⟨a1, ha1, h⟩ := bind_returns _ _ _ h
  have ca1 := rawClosed _ _ scan.nullifier_key ha1
  obtain ⟨a2, ha2, h⟩ := bind_returns _ _ _ h
  have ca2 := rawClosed _ _ scan.salt ha2
  obtain ⟨a3, ha3, h⟩ := bind_returns _ _ _ h
  have ca3 := rawClosed _ _ scan.first_commitment ha3
  obtain ⟨a4, ha4, h⟩ := bind_returns _ _ _ h
  have ca4 := rawClosed _ _ scan.second_commitment ha4
  obtain ⟨ro, hro, h⟩ := bind_returns _ _ _ h
  have cro := recipient_return rawClosed rec ro (fun n hn => (scan.recipient_bound n hn).1) hro
  obtain ⟨rs, hrs, h⟩ := bind_returns _ _ _ h
  have crs := recipient_1_return rawClosed rec rs (fun n hn => (scan.recipient_bound n hn).2) hrs
  obtain ⟨co, hco, h⟩ := bind_returns _ _ _ h
  have cco := rawClosed _ _ scan.change_owner hco
  obtain ⟨cs, hcs, h⟩ := bind_returns _ _ _ h
  have ccs := rawClosed _ _ scan.change_salt hcs
  obtain ⟨frontier, hf, h⟩ := bind_returns _ _ _ h
  have cf := records_array2_return std rawClosed _ _ scan.frontier hf
  obtain ⟨empties, he, h⟩ := bind_returns _ _ _ h
  have ce := records_array3_return std rawClosed _ _ cempty he
  have eq := Result.ok_injective h
  cases eq
  exact ⟨hin, hout, hchg, ca1, ca2, loopC.1, loopC.2, ca3, scan.occupied, ca4,
    scan.inverse, cro, crs, cco, ccs, scan.asset_bound, cf, ce⟩

#print axioms records_closure
end I1
