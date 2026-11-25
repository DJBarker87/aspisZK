import CompilerRowScheduleRows26
import RecordsPair12
import PathBit12
import CompileVariant12
import RecordsFlag12
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1 pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem fromBool_le_one26 (b : Bool) : (core.convert.num.FromU32Bool.from b).val ≤ 1 := by
  cases b <;> simp [core.convert.num.FromU32Bool.from]

/-- Every path bit the records loop writes is 0 or 1 (level 0 and levels 21..23 from a Boolean, levels
1..20 masked with 1). -/
theorem records_bits_loop26 (platform : I1.PlatformWord64) a dirs selected membership other bits sibs result
    (h0 : ∀ j, j < 24 → (bits[j]!).val ≤ 1)
    (h : records_loop {start := 0#u32, «end» := 24#u32} a dirs selected membership other bits sibs = ok result) :
    ∀ j, j < 24 → (result.1[j]!).val ≤ 1 := by
  refine I1.loop_return_invariant
    (fun s => records_loop.body a dirs selected other s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => s.1.end.val = 24 ∧ s.1.start.val ≤ 24 ∧ ∀ j, j < 24 → (s.2.2.1[j]!).val ≤ 1)
    (fun out => ∀ j, j < 24 → (out.1[j]!).val ≤ 1)
    ?_ ({start := 0#u32, «end» := 24#u32}, membership, bits, sibs) ⟨rfl, by simp, h0⟩ result h
  rintro ⟨iter, membership, bits, sibs⟩ ⟨hend, hstart, old⟩ cf hh
  dsimp only at hend hstart old
  unfold records_loop.body at hh
  obtain ⟨⟨o, next⟩, hn, hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    exact old
  | some k =>
    obtain ⟨ek, en, ee, elt⟩ := range24_some12 iter next k hend hstart hn
    have kb : k.val < 24 := by have ev := congrArg UScalar.val ek; omega
    have kv : (UScalar.cast .Usize k).val = k.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
      rw [Nat.mod_eq_of_lt (by omega)]
    simp only [lift, bind_ok] at hh
    obtain ⟨⟨mw, it, bit, sib⟩, choice, hh⟩ := I1.bind_returns _ _ _ hh
    have hbit : bit.val ≤ 1 := by
      by_cases zero : k.val = 0
      · have ez : UScalar.cast .Usize k = 0#usize := UScalar.eq_of_val_eq (by rw [kv]; exact zero)
        simp only [ez, ↓reduceIte, lift, bind_ok] at choice
        cases Result.ok_injective choice
        exact fromBool_le_one26 selected
      · have ez : UScalar.cast .Usize k ≠ 0#usize := by
          intro h; have hv := congrArg UScalar.val h; rw [kv] at hv; exact zero hv
        simp only [ez, ↓reduceIte] at choice
        obtain ⟨⟨mw', bit', sib'⟩, rest, choice⟩ := I1.bind_returns _ _ _ choice
        cases Result.ok_injective choice
        split at rest
        · try simp only [lift, bind_ok] at rest
          obtain ⟨a3, _, rest⟩ := I1.bind_returns _ _ _ rest
          cases Result.ok_injective rest
          show (_ &&& 1#u32).val ≤ 1
          rw [UScalar.val_and]
          exact (Nat.and_le_right).trans (by simp)
        · try simp only [lift, bind_ok] at rest
          obtain ⟨b1, _, rest⟩ := I1.bind_returns _ _ _ rest
          obtain ⟨a3, _, rest⟩ := I1.bind_returns _ _ _ rest
          cases Result.ok_injective rest
          exact fromBool_le_one26 b1
    simp only [Aeneas.Std.uncurry, lift, bind_ok] at hh
    obtain ⟨bits', hb', hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨rawsib, hraw, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨sibs', hsib, hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have info : it = next := by
      by_cases zero : k.val = 0
      · have ez : UScalar.cast .Usize k = 0#usize := UScalar.eq_of_val_eq (by rw [kv]; exact zero)
        simp only [ez, ↓reduceIte, lift, bind_ok] at choice
        cases Result.ok_injective choice
        rfl
      · have ez : UScalar.cast .Usize k ≠ 0#usize := by
          intro h; have hv := congrArg UScalar.val h; rw [kv] at hv; exact zero hv
        simp only [ez, ↓reduceIte] at choice
        obtain ⟨⟨mw', bit', sib'⟩, rest, choice⟩ := I1.bind_returns _ _ _ choice
        cases Result.ok_injective choice
        rfl
    rw [info]
    dsimp only
    refine ⟨by simpa only [ee] using hend, by omega, ?_⟩
    intro j hj
    by_cases hjk : j = k.val
    · subst hjk
      have br := update_read_written bits bits' (UScalar.cast .Usize k) bit
        (by rw [kv]; simpa [Array.length] using kb) hb'
      rw [kv] at br
      rw [br]; exact hbit
    · have bf := update_read_frame bits bits' (UScalar.cast .Usize k) bit j (by rw [kv]; omega) hb'
      rw [bf]; exact old j hj


theorem records_bits26 (platform : I1.PlatformWord64) input out rec chg snapshot asset wp
    (h : records input out rec chg snapshot asset = ok wp) : ∀ j, j < 24 → (wp.1.bits[j]!).val ≤ 1 := by
  unfold records at h
  obtain ⟨other, ho, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨bits, sibs⟩, hloop, h⟩ := I1.bind_returns _ _ _ h
  have fl := records_bits_loop26 platform _ _ _ _ other _ _ (bits, sibs)
    (fun j hj => by rw [repeat_read25 0#u32 j (by simpa using hj)]; simp) hloop
  obtain ⟨empty, he, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sk, hsk, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨salt, hsalt, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨pairFirst, hfirst, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨pairSecond, hsecond, h⟩ := I1.bind_returns _ _ _ h
  repeat' first
    | (solve | cases Result.ok_injective h; exact fl)
    | (simp only [lift, bind_ok, Aeneas.Std.uncurry] at h)
    | (obtain ⟨v, hv, h⟩ := I1.bind_returns _ _ _ h)
    | split at h

theorem copy_records_bits26 (platform : I1.PlatformWord64) input out rec chg snapshot asset records
    (h : CopyRecords.new input out rec chg snapshot asset = ok records) : ∀ j, j < 24 → (records.w.bits[j]!).val ≤ 1 := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w, p⟩, hp, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact records_bits26 platform _ _ _ _ _ _ _ hp

/-- Single-execution storage, variant tag and Boolean path bits. -/
def PathFacts26 (c : I1.Compilation) : Prop :=
  ∃ w p, NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1 ∧
    c.trace.variant = (if p.transfer then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer
      else pair_trace.PoolV1PairTraceVariantV1.Withdrawal) ∧ ∀ j, j < 24 → (w.bits[j]!).val ≤ 1

theorem compile_pathfacts26 (platform : I1.PlatformWord64) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (same : core.option.Option.is_some rec = core.option.Option.is_some pub.recipient_commitment) :
    PathFacts26 c := by
  obtain ⟨records, hr, hs⟩ := compile_storage input out rec chg pub anchor snapshot c h
  have hv := compile_variant12 input out rec chg pub anchor snapshot c h
  have flag := copy_records_flag12 input out rec chg snapshot pub.asset records hr
  exact ⟨records.w, records.p, hs, by rw [flag, same]; exact hv, copy_records_bits26 platform _ _ _ _ _ _ records hr⟩

theorem transfer_pathfacts26 (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    PathFacts26 c := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | exact compile_pathfacts26 platform _ _ _ _ _ _ _ _ h (by rfl)
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry, bind_tc_eq, lift,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h)
    | (obtain ⟨v, _, h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h

theorem withdrawal_pathfacts26 (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    PathFacts26 c := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | exact compile_pathfacts26 platform _ _ _ _ _ _ _ _ h (by rfl)
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry, bind_tc_eq, lift,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h)
    | (obtain ⟨v, _, h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h

#print axioms transfer_pathfacts26
#print axioms withdrawal_pathfacts26

end I2
