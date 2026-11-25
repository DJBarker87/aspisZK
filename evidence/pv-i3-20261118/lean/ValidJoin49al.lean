import ValidJoin49ak
import AppendClosure12
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
/-- Cell core extracted from append_family12. ADDED shape names only local
constructor and row-table equations; registry existence is not assumed. -/
theorem append_link_shape49 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (hcan : I1.CanonicalCompilation c) w p
    (storage : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (index : p.next_pair_index=c.public_statement.live_snapshot.next_pair_index) 
    (link : PoolV1PairCopyLinkV1) (hk : familyOf link.kind = .append)
    (added_shape49 : LegacyAppendShape12 link ∧ AppendTable12 link) (weight : aspis_core.field.M31)
    (hw : copy_weight link.weight c.public_statement.live_snapshot.next_pair_index c.trace.variant = ok weight)
    (hnz : weight ≠ aspis_core.field.M31.ZERO) : LinkEqual c.trace link := by
  obtain ⟨shape,table⟩ := added_shape49
  cases he : link.kind <;> simp only [he,familyOf,reduceCtorEq] at hk
  all_goals
    simp only [LegacyAppendShape12,AppendTable12,he] at shape table
    obtain ⟨hp,hc,ww⟩ := shape
    obtain ⟨hn,pr,cr⟩ := table
    have rp : (UScalar.cast .Usize link.producer.row).val=link.producer.row.val := by
      simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
      rw [Nat.mod_eq_of_lt (by omega)]
    have rc : (UScalar.cast .Usize link.consumer.row).val=link.consumer.row.val := by
      simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
      rw [Nat.mod_eq_of_lt (by omega)]
  case AppendCurrentLeft level =>
    have lv := core.convert.num.FromU32U8.from_val_eq level
    have bit : app_bit_r p (core.convert.num.FromU32U8.from level) = ok false := by
      apply append_weight_bit12 p level _ c.trace.variant weight false index ?_ hnz
      simpa only [Bool.false_eq_true,↓reduceIte,ww] using hw
    have words := append_word_reads12 std platform c hcan w p storage
      (core.convert.num.FromU32U8.from level) (by rw [lv]; exact hn) false bit
    simp only [AppendWords12,Bool.false_eq_true,↓reduceIte,lv] at words
    apply simple_tuple_equal12 platform c hcan _ _ _ _ _ link.producer link.consumer
      (by rw [rp]; omega) (by rw [rc]; omega) (by decide) (by decide) (by decide) hp hc
    simpa only [rp,rc,pr,cr,show (0#usize).val=0 from rfl,Nat.zero_add,show (8#usize).val=8 from rfl] using words
  case AppendCurrentRight level =>
    have lv := core.convert.num.FromU32U8.from_val_eq level
    have bit : app_bit_r p (core.convert.num.FromU32U8.from level) = ok true := by
      apply append_weight_bit12 p level _ c.trace.variant weight true index ?_ hnz
      simpa only [↓reduceIte,ww] using hw
    have words := append_word_reads12 std platform c hcan w p storage
      (core.convert.num.FromU32U8.from level) (by rw [lv]; exact hn) true bit
    simp only [AppendWords12,↓reduceIte,lv] at words
    obtain ⟨out,cons,prod⟩ := tweaked_tuple_equal12 platform c hcan _ _ _ _ link.consumer link.producer
      (by rw [rc]; omega) (by rw [rp]; omega) (by decide) (by decide) hc hp
      (by simpa only [rp,rc,pr,cr,show (0#usize).val=0 from rfl,Nat.zero_add,show (8#usize).val=8 from rfl] using words)
    exact ⟨out,prod,cons⟩

#print axioms append_link_shape49
end I3
