import AspisV2Codec35

/-! Round 35. Plain byte image of the V2 registry entry accepted by the emitted V2 entry decoder, field by
field. Premise: the adopted byte-comparison row only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix35
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open aspis_statement.pool_v1.verifier_registry

theorem entry_v2_valid35 (pool verifier profile release loader programdata hash policyBinding : Array U8 32#usize)
    (bump pbump : U8) (activation : U64)
    (nonzero : ∀ b ∈ [pool,verifier,profile,release,loader,programdata,hash,policyBinding], NonzeroBytes18 b) :
    validate_verifier_registry_entry_v2 (EntryV2Value35 pool verifier profile release loader programdata hash policyBinding bump pbump activation) =
      .ok (.Ok ()) := by
  have h1 := nonzero pool (by simp)
  have h2 := nonzero verifier (by simp)
  have h3 := nonzero profile (by simp)
  have h4 := nonzero release (by simp)
  have h5 := nonzero loader (by simp)
  have h6 := nonzero programdata (by simp)
  have h7 := nonzero hash (by simp)
  have h8 := nonzero policyBinding (by simp)
  unfold validate_verifier_registry_entry_v2
  simp [EntryV2Value35,required_binding_is_zero,nonzero_compare3 _ h1,nonzero_compare3 _ h2,
    nonzero_compare3 _ h3,nonzero_compare3 _ h4,nonzero_compare3 _ h5,nonzero_compare3 _ h6,
    nonzero_compare3 _ h7,nonzero_compare3 _ h8,ZeroKey35,core.array.equality.PartialEqArray.ne,byte_array_eq3,
    VerifierRegistryEntryV2.has_no_retirement_slot,POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,lift,bind_ok]

#print axioms entry_v2_valid35
end AspisRefine.BorrowFix35
end
