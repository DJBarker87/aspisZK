import AspisV2Client.Funs
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

structure Amounts (input paid change fee : U32) : Prop where
  positive : 0 < paid.val
  limit : input.val < 1073741824
  total : paid.val + change.val + fee.val = input.val

variable {x y z f : U32}

theorem Amounts.bounds (h : Amounts x y z f) :
    x ≠ 0#u32 ∧ ¬ x ≥ 1073741824#u32 ∧ y ≠ 0#u32 ∧ ¬ y ≥ 1073741824#u32 ∧
      ¬ z ≥ 1073741824#u32 ∧ ¬ f ≥ 1073741824#u32 := by
  obtain ⟨p,l,e⟩ := h
  simp only [ge_iff_le,UScalar.le_equiv,UScalar.ofNatCore_val_eq]
  refine ⟨fun a => ?_,by omega,fun a => ?_,by omega,by omega,by omega⟩
  · subst x; change _ = 0 at e; omega
  subst y; exact Nat.lt_irrefl 0 p

theorem Amounts.add (h : Amounts x y z f) :
    ∃ s, U32.checked_add y z = some s ∧ U32.checked_add s f = some x := by
  obtain ⟨_,l,e⟩ := h
  have a := U32.checked_add_bv_spec y z
  have big : U32.max = 4294967295 := by scalar_tac
  split at a
  · rename_i s hs
    have b := U32.checked_add_bv_spec s f
    split at b
    · rename_i t ht
      exact ⟨s,hs,ht.trans (congrArg some (UScalar.val_eq_imp t x (by omega)))⟩
    omega
  omega

theorem optionSame (x : U32) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32)
      (some x) (some x) = .ok false := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.impls.PartialEqU32.eq]

theorem valueLimit : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
  with_unfolding_all rfl

#print axioms Amounts.bounds
#print axioms Amounts.add
#print axioms optionSame
#print axioms valueLimit
end V2.ClientProof.Construction
