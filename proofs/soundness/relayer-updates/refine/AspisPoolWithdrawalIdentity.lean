import AspisPoolWithdrawalPlan
import AspisPoolWithdrawalDelta

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

open Lean Meta Elab Tactic in
elab "name_checked_inputs" h:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getFVarId h).getDecl).type
  let lhs := t.getAppArgs[1]!
  let args := lhs.getAppArgs
  unless lhs.isAppOf ``vault.withdrawal_plan_from_checked_values_v1 do
    throwError "not checked-value planning"
  let recordOf (e : Expr) : Expr := match e with
    | .proj _ _ r => r
    | _ => e.getAppArgs.back!
  let values := #[args[0]!,args[1]!,args[2]!,args[3]!,args[7]!,args[8]!,recordOf args[5]!,recordOf args[6]!]
  let names := #["mintKey","vaultKey","destKey","authKey","decimals","bump","vstate","dstate"]
  let mut expectedAuthority : Option Expr := none
  let mut expectedMint : Option Expr := none
  let authorityExpr ← mkAppM ``vault.LegacyTokenAccountV1.authority #[values[6]!]
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOf ``Eq then
      let left := t.getAppArgs[1]!
      let right := t.getAppArgs[2]!
      if left.isAppOf ``core.cmp.PartialEq.ne.trait_default then
        let a := left.getAppArgs
        if ← isDefEq a[a.size - 2]! authorityExpr then
          expectedAuthority := some a.back!
      if left.isAppOf ``solana_pubkey.Pubkey.new_from_array && right.isAppOf ``Aeneas.Std.Result.ok then
        expectedMint := some right.getAppArgs.back!
  let some ea := expectedAuthority | throwError "authority comparison missing"
  let some em := expectedMint | throwError "mint constructor missing"
  let names := names ++ #["expectedAuthority", "expectedMint"]
  let values := values ++ #[ea,em]
  for (n,v) in names.zip values do
    let ns := mkIdent (Name.mkSimple n)
    let vs ← Term.exprToSyntax v
    evalTactic (← `(tactic| let $ns := $vs))

/-- Accepted identity planning calls the checked-value planner with the actual
parsed balances, after its destination, mint, authority and address checks. -/
theorem identity_plan_calls
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
      accounts destination amount hints = .ok (.Ok p)) :
    amount ≠ 0#u32 ∧ p.destination = destination ∧
    ∃ (mintKey vaultKey authorityKey expectedMint expectedAuthority : solana_pubkey.Pubkey)
      (bump decimals : U8)
      (v d : vault.LegacyTokenAccountV1) (vb db : Slice U8),
      solana_pubkey.Pubkey.new_from_array identity.asset_mint = .ok expectedMint ∧
      mintKey = expectedMint ∧ v.mint = expectedMint ∧ d.mint = expectedMint ∧
      v.authority = expectedAuthority ∧
      vault.withdrawal_vault_address_ok_v1 program pool vaultKey hints = .ok true ∧
      vault.parse_legacy_token_account_v1 vb = .ok (.Ok v) ∧
      vault.parse_legacy_token_account_v1 db = .ok (.Ok d) ∧
      vault.withdrawal_plan_from_checked_values_v1 mintKey vaultKey destination authorityKey
        amount v.amount d.amount decimals bump = .ok (.Ok p) ∧
      ∃ unit : U64, vault.value_unit_from_decimals decimals = .ok (.Ok unit) ∧
        p.amount.val = amount.val * unit.val := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    obtain ⟨unit,hunit,hpm,hpv,hpd,hpa,hpamt,_⟩ := checked_plan_values _ _ _ _ _ _ _ _ _ p h
    have hdest : p.destination = destination := hpd.trans
      (key_eq_of_ne_false eqContract _ _ (by assumption))
    name_checked_inputs h
    have hdk : destKey = destination := key_eq_of_ne_false eqContract _ _ (by assumption)
    refine ⟨by assumption,hdest,mintKey,vaultKey,authKey,expectedMint,expectedAuthority,bump,decimals,
      vstate,dstate,_,_,by assumption,?_,?_,?_,?_,by assumption,by assumption,by assumption,?_⟩
    · exact key_eq_of_ne_false eqContract _ _ (by assumption)
    · exact key_eq_of_ne_false eqContract _ _ (by assumption)
    · exact key_eq_of_ne_false eqContract _ _ (by assumption)
    · exact key_eq_of_ne_false eqContract _ _ (by assumption)
    · have hc : vault.withdrawal_plan_from_checked_values_v1 mintKey vaultKey destKey authKey
          amount vstate.amount dstate.amount decimals bump = .ok (.Ok p) := h
      rw [hdk] at hc
      exact ⟨hc,unit,hunit,hpamt⟩

#print axioms identity_plan_calls
end AspisRefine.Pool
