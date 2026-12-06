import CarryWriter12
import EndpointRead9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem carry_bank_equal12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) w p
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (f t : Usize) (hf : CarryFrom12 f.val) (ht : t.val=f.val+1)
    (active : (f.val=27 ∨ f.val=28) → p.transfer=true) :
    ∀ k, k < 16 → bankWord9 c k (16*f.val+11) = bankWord9 c k (16*t.val) := by
  obtain ⟨pt,cur,left,right,hpt,ha,blocks,hpath,rest⟩ := native_readback_join platform w p _ _ _ hs
  have ff : f.val=1 ∨ f.val=2 ∨ f.val=25 ∨ f.val=27 ∨ f.val=28 ∨ f.val=30 ∨ f.val=31 := by
    simpa [CarryFrom12] using hf
  have reads := carry_writer_equal12 std platform w p f t _ _ hf ht active
    (blocks f (by omega)) (blocks t (by omega))
  intro k hk
  rw [block_bank_word9 platform c w p pt hs hpt k _ hk (by omega),
    block_bank_word9 platform c w p pt hs hpt k _ hk (by omega)]
  have df : (16*f.val+11)/16=f.val := by omega
  have mf : (16*f.val+11)%16=11 := by omega
  have dt : (16*t.val)/16=t.val := by omega
  have mt : (16*t.val)%16=0 := by omega
  simpa only [df,mf,dt,mt,Nat.zero_mul,Nat.zero_add] using reads k hk

#print axioms carry_bank_equal12
end I2
