import R2LCompileCanonicalWords

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Two public serializer obligations already forced by every actual compiler
return: the asset word and the source-attached live frontier. -/
theorem compile_asset_live_canonical (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (c : I1.Compilation)
    (returned : I3.CompileReturn32 payment c) :
    let p := semanticView (I3.publicOf32 payment c)
    p.asset_id < aspis_core.field.P ∧
      (∀ row ∈ frontierWords p.transition.live_snapshot.frontier,
        ∀ v ∈ row, v < aspis_core.field.P) ∧
      payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = ok (.Ok ()) := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w,ctx,s,h⟩ := returned
    have hc := transfer_witness_canonical platform p w ctx s c h
    have hfee := transfer_validate_fee p w ctx s c h
    rcases hc with ⟨_,_,_,_,_,_,_,_,ha,_,_,_,hs⟩
    obtain ⟨anchor,hf,_⟩ := I2.transfer_entry28 p w ctx s c h
    obtain ⟨records,op,val,_,_,_,_,hsource⟩ := I2.compile_late30 _ _ _ _ _ _ _ c hf
    change p.asset_id < aspis_core.field.P ∧
      (∀ row ∈ frontierWords c.public_statement.live_snapshot.frontier,
        ∀ v ∈ row, v < aspis_core.field.P) ∧
      payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = ok (.Ok ())
    rw [hsource]
    exact ⟨ha,frontier_tail_words _ hs,hfee⟩
  | Withdrawal p =>
    obtain ⟨w,ctx,s,h⟩ := returned
    have hc := withdrawal_witness_canonical platform p w ctx s c h
    have hfee := withdrawal_validate_fee p w ctx s c h
    rcases hc with ⟨_,_,_,_,_,_,_,_,ha,_,_,_,hs⟩
    obtain ⟨anchor,hf,_⟩ := I2.withdrawal_entry28 p w ctx s c h
    obtain ⟨records,op,val,_,_,_,_,hsource⟩ := I2.compile_late30 _ _ _ _ _ _ _ c hf
    change p.asset_id < aspis_core.field.P ∧
      (∀ row ∈ frontierWords c.public_statement.live_snapshot.frontier,
        ∀ v ∈ row, v < aspis_core.field.P) ∧
      payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = ok (.Ok ())
    rw [hsource]
    exact ⟨ha,frontier_tail_words _ hs,hfee⟩

#print axioms compile_asset_live_canonical
end PTOP.R2L.Compile
end
