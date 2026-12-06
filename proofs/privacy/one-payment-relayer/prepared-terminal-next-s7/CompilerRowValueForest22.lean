import CompilerRowValueRecords22
import StorageAttachment
import ReadbackJoin7
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_builder aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Branch 2 witness side at forest level: for a successful `compile_forest_from_copies` whose
input/output/change values are canonical and conserve with the explicit fee as natural numbers, the emitted banks satisfy
the two value-conservation rows `z0-z1-z2` at row 1014 and `succ0-succ1-fee` at row 1015. -/
theorem value_conservation_forest22 (platform : I1.PlatformWord64) (fee : U32) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (cin : CanonM31 input.pair.value) (cout : CanonM31 out) (cchg : CanonM31 chg.value)
    (hsum : out.val+chg.value.val+fee.val=input.pair.value.val) :
    absM31 (bankWord9 c 0 1014)-absM31 (bankWord9 c 1 1014)-absM31 (bankWord9 c 2 1014)=0 ∧
    absM31 (bankWord9 c 0 1015)-absM31 (bankWord9 c 1 1015)-absM31 fee=0 := by
  obtain ⟨records,hr,storage⟩ := compile_storage input out rec chg pub anchor snapshot c h
  obtain ⟨vin,vout,vchg⟩ := copy_records_values22 input out rec chg snapshot pub.asset records hr
  obtain ⟨pt,cur,left,right,hpt,_⟩ := native_readback_join platform records.w records.p _ _ _ storage
  obtain ⟨wi,wo,wc,b0,b1,b2,_⟩ := aux_value_words12 platform c records.w records.p pt storage hpt
  obtain ⟨part,hpart,hp0,hp1⟩ := aux_value_partial22 platform c records.w records.p pt storage hpt
  rw [vin] at wi
  rw [vout] at wo
  rw [vchg] at wc
  rw [vin,vout] at hpart
  have hsub : aspis_r0_writer_copies.m31_sub input.pair.value out=aspis_core.field.M31.sub input.pair.value out := by
    simp only [aspis_r0_writer_copies.m31_sub,aspis_core.field.M31.sub,
      aspis_r0_writer_copies.P,aspis_core.field.P,lift,bind_ok]
  rw [hsub] at hpart
  obtain ⟨part',hpart',cpart,epart⟩ := m31_sub_refines input.pair.value out cin cout
  have hpe : part'=part := Result.ok_injective (hpart'.symm.trans hpart)
  subst hpe
  have z0 : bankWord9 c 0 1014=input.pair.value := b0.symm.trans wi
  have z1 : bankWord9 c 1 1014=out := b1.symm.trans wo
  have s1 : bankWord9 c 1 1015=chg.value := b2.symm.trans wc
  rw [z0,z1,hp0,s1,hp1,epart]
  have hcast : ((input.pair.value.val : Nat) : M31Exact)=((out.val : Nat) : M31Exact)+((chg.value.val : Nat) : M31Exact)+((fee.val : Nat) : M31Exact) := by
    rw [← Nat.cast_add,← Nat.cast_add]; exact congrArg _ hsum.symm
  simp only [absM31]
  constructor
  · ring
  · rw [hcast]; ring

#print axioms value_conservation_forest22
end I2
