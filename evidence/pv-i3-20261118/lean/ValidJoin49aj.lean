import ValidJoin49ai
import ValueClosure12
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
/-- Cell core extracted from value_family12. ADDED shape names only local
constructor and row-table equations; registry existence is not assumed. -/
theorem value_link_shape49 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (hcan : I1.CanonicalCompilation c) w p
    (storage : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (variant : c.trace.variant = if p.transfer then PoolV1PairTraceVariantV1.PrivateTransfer else PoolV1PairTraceVariantV1.Withdrawal) 
    (link : PoolV1PairCopyLinkV1) (hk : familyOf link.kind = .value)
    (added_shape49 : ForestValueShape12 link ∧ ForestValueTable12 link) (weight : aspis_core.field.M31)
    (hw : copy_weight link.weight c.public_statement.live_snapshot.next_pair_index c.trace.variant = ok weight)
    (hnz : weight ≠ aspis_core.field.M31.ZERO) : LinkEqual c.trace link := by
  obtain ⟨shape,table⟩ := added_shape49
  have words := value_words12 std platform c w p storage
  cases he : link.kind <;> simp only [he,familyOf,reduceCtorEq] at hk
  case ValueSource f =>
    simp only [ForestValueShape12,ForestValueTable12,he] at shape table
    obtain ⟨hp,hc,ww⟩ := shape
    have active (hf : f.val=1) : p.transfer=true := by
      have fe : f=1#u8 := UScalar.eq_of_val_eq hf
      apply carry_active12 p.transfer c.trace.variant 27#u8 link.weight _ weight variant ?_ hw hnz (Or.inl rfl)
      simpa [carryWeight12,fe] using ww
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Prod.mk.injEq] at table
    rcases table with tab | tab | tab
    all_goals
      obtain ⟨ff,pr,cr⟩ := tab
      have rp : (UScalar.cast .Usize link.producer.row).val = link.producer.row.val := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        rw [Nat.mod_eq_of_lt (by omega)]
      have rc : (UScalar.cast .Usize link.consumer.row).val = link.consumer.row.val := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        rw [Nat.mod_eq_of_lt (by omega)]
      apply simple_tuple_equal12 platform c hcan _ _ _ _ _ link.producer link.consumer
        (by rw [rp,pr]; decide) (by rw [rc,cr]; decide) (by decide) (by decide) (by decide) hp hc
      intro k hlen
      have ek : k=0 := by change k<1 at hlen; omega
      subst k
    · simpa only [rp,rc,pr,cr,Nat.add_zero,show (0#usize).val=0 from rfl,show (10#usize).val=10 from rfl] using words.1
    · simpa only [rp,rc,pr,cr,Nat.add_zero,show (0#usize).val=0 from rfl,show (10#usize).val=10 from rfl] using words.2.1 (active ff)
    · simpa only [rp,rc,pr,cr,Nat.add_zero,show (0#usize).val=0 from rfl,show (10#usize).val=10 from rfl] using words.2.2.1
  all_goals
    simp only [ForestValueShape12,he] at shape
    obtain ⟨hp,hc⟩ := shape
    apply simple_tuple_equal12 platform c hcan _ _ _ _ _ link.producer link.consumer
      (by decide) (by decide) (by decide) (by decide) (by decide) hp hc
    intro k hlen
    have ek : k=0 := by change k<1 at hlen; omega
    subst k
  · simpa only [show (10#usize).val=10 from rfl,show (0#usize).val=0 from rfl,show (1008#usize).val=1008 from rfl,show (1014#usize).val=1014 from rfl,Nat.add_zero] using words.2.2.2.1
  · simpa only [show (10#usize).val=10 from rfl,show (1#usize).val=1 from rfl,show (1010#usize).val=1010 from rfl,show (1014#usize).val=1014 from rfl,Nat.add_zero] using words.2.2.2.2.1
  · simpa only [show (10#usize).val=10 from rfl,show (1#usize).val=1 from rfl,show (1012#usize).val=1012 from rfl,show (1015#usize).val=1015 from rfl,Nat.add_zero] using words.2.2.2.2.2.1
  · simpa only [show (2#usize).val=2 from rfl,show (0#usize).val=0 from rfl,show (1014#usize).val=1014 from rfl,show (1015#usize).val=1015 from rfl,Nat.add_zero] using words.2.2.2.2.2.2

#print axioms value_link_shape49
end I3
