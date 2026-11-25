import CarryWeight12
import TupleValues12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem carry_family12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (hcan : I1.CanonicalCompilation c) w p
    (storage : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (variant : c.trace.variant = if p.transfer then PoolV1PairTraceVariantV1.PrivateTransfer else PoolV1PairTraceVariantV1.Withdrawal) :
    FamilyPaired .carry c := by
  intro registry hr link hl hk weight hw hnz
  obtain ⟨shape,table⟩ := registry_carry_shape12 platform registry hr link hl hk
  cases he : link.kind <;> simp only [he,familyOf,reduceCtorEq] at hk
  case SpongeCarry f t =>
    simp only [LegacyCarryShape12,CarryTable12,he] at shape table
    obtain ⟨hp,hc,ww⟩ := shape
    have active := carry_active12 p.transfer c.trace.variant f link.weight _ weight variant ww hw hnz
    simp only [carryNumbers12,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Prod.mk.injEq] at table
    rcases table with tab | tab | tab | tab | tab | tab | tab
    all_goals
      obtain ⟨ff,tt,pr,cr⟩ := tab
      have rp : (UScalar.cast .Usize link.producer.row).val = link.producer.row.val := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        rw [Nat.mod_eq_of_lt (by omega)]
      have rc : (UScalar.cast .Usize link.consumer.row).val = link.consumer.row.val := by
        simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
        rw [Nat.mod_eq_of_lt (by omega)]
      apply simple_tuple_equal12 platform c hcan _ _ _ _ _ link.producer link.consumer
        (by rw [rp,pr]; decide) (by rw [rc,cr]; decide) (by decide) (by decide) (by decide) hp hc
      have fv := usizen9_val f.val (by omega)
      have tv := usizen9_val t.val (by omega)
      have hfrom : CarryFrom12 (usizen9 f.val).val := by rw [fv,ff]; simp [CarryFrom12]
      have hto : (usizen9 t.val).val = (usizen9 f.val).val+1 := by rw [tv,fv,ff,tt]
      have hactive : ((usizen9 f.val).val=27 ∨ (usizen9 f.val).val=28) → p.transfer=true := by simpa only [fv] using active
      have reads := carry_bank_equal12 std platform c w p storage (usizen9 f.val) (usizen9 t.val) hfrom hto hactive
      simp only [fv,tv] at reads
      intro k hlen
      simpa only [rp,rc,pr,cr,fv,tv,ff,tt,show (0#usize).val=0 from rfl,Nat.zero_add] using reads k hlen

#print axioms carry_family12
end I2
