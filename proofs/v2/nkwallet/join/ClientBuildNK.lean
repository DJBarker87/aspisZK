import nkwallet.join.ClientOutputsNK
import ClientBuild

noncomputable section
namespace V2.ClientProof.Construction.NK
open Aeneas Aeneas.Std AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)
open V2.ClientProof.NK V2.ClientProof.Construction V2.NKWallet.ClientParityNK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem transferSuccessNK (p : PrivateTransferPublic24) (x : InputNK) (r c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : SendNK p x r c s) :
    ∃ t st, AspisV2ClientPin8.f5w24_prover.client_wallet.transfer p x r c s l n = .ok (.Ok (t, st)) ∧
      Good t ∧ OccupancyNK t x := by
  obtain ⟨nz, bx, ny, by', bz, bf⟩ := h.amounts.bounds
  obtain ⟨j, add, fee⟩ := h.amounts.add
  have pub := transferValid p h.fields bf h.recipient
  obtain ⟨cx, cy, cz, _⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t₀, h₀, g₀⟩ := Matrix.init
  obtain ⟨state, t₁, h₁, g₁, cs, es⟩ := commonNK x _ _ _ h.opening t₀ g₀ cx ca
    (cleanPublic h.fields.nullifierBound)
  obtain ⟨_, _, v, d, setD, writeD, getD, gv, cd, ed⟩ := salt t₁ 29#usize state DOMAIN_CHANGE_SALT
    g₁ (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at ed
  obtain ⟨_, _, w, e, setE, writeE, getE, gw, ce, ee⟩ := salt v 32#usize state DOMAIN_RECIPIENT_SALT
    gv (by decide) cs (by unfold DOMAIN_RECIPIENT_SALT; decide)
  rw [es] at ee
  obtain ⟨_, m, inR, writeR, gm⟩ := writeOutputNK h.payment w 27#usize e gw (by decide)
    ca cy h.recipient ce ee
  obtain ⟨_, u, inC, writeC, gu⟩ := writeOutputNK h.change m 30#usize d gm (by decide)
    ca cz h.fields.changeBound cd ed
  have change := cleanPublic h.fields.changeBound
  have recipient := cleanPublic h.recipient
  obtain ⟨_, _, _, _, _, out, pair, values, occupy, append, g⟩ := finishPaymentNK x _ _ _ s u _ _
    true gu recipient change h.amounts h.opening.canonical h.live
  unfold zeroRate at setD setE
  unfold AspisV2ClientPin8.f5w24_prover.client_wallet.transfer
    AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_transfer_trace_24
  simp only [
    eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_validate,
    eq_aspis_statement_spend_VALUE_LIMIT,
    eq_aspis_statement_pool_v1_f5w24_trace_Trace24_zero,
    eq_aspis_core_field_M31_ZERO,
    eq_M31_PartialEq,
    eq_aspis_statement_poseidon24_DOMAIN_CHANGE_SALT,
    eq_aspis_statement_poseidon24_DOMAIN_RECIPIENT_SALT,
    eq_aspis_statement_pool_v1_f5w24_trace_write_permutation_24,
    eq_aspis_statement_poseidon24_extract_packed_salt_24,
    eq_aspis_statement_pool_v1_f5w24_trace_note_input_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_sponge_24,
    eq_aspis_statement_spend_DOMAIN_NOTE,
    eq_aspis_statement_pool_v1_f5w24_types_PairLeafWitness24_two_outputs,
    eq_aspis_statement_pool_v1_f5w24_trace_write_pair_leaf_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_value_aux_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_input_occupancy_24,
    eq_aspis_statement_pool_v1_f5w24_trace_build_late_append_24,
    eq_aspis_statement_pool_v1_f5w24_trace_build_transfer_trace_24_closure_Insts_CoreOpsFunctionFnOnceTupleU32OptionU32_call_once,
    pub, core.result.Result.Insts.CoreOpsTry.branch,
    nz, bx, ny, by', bz, valueLimit, ite_false, add, AspisV2ClientPin8.core.option.Option.and_then, AspisV2Client.core.option.Option.and_then,
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_transfer_trace_24.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32.call_once,
    fee, optionSame, Bool.false_eq_true, h₀, h₁, equal, setD, writeD, getD, setE, writeE, getE,
    inR, writeR, inC, writeC, PairLeafWitness24.two_outputs, checked change, checked recipient,
    ite_true, pair, values, occupy, append, lift, bind_ok, uncurry]
  exact ⟨out, _, rfl, g⟩

theorem withdrawalSuccessNK (p : WithdrawalPublic24) (x : InputNK) (c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : WithdrawNK p x c s) :
    ∃ t st, AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal p x c s l n = .ok (.Ok (t, st)) ∧
      Good t ∧ OccupancyNK t x := by
  obtain ⟨nz, bx, ny, by', bz, bf⟩ := h.amounts.bounds
  obtain ⟨j, add, fee⟩ := h.amounts.add
  have pub := withdrawalValid p h.fields bf ny by' h.destination
  obtain ⟨cx, cy, cz, _⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t₀, h₀, g₀⟩ := Matrix.init
  obtain ⟨state, t₁, h₁, g₁, cs, es⟩ := commonNK x _ _ _ h.opening t₀ g₀ cx ca
    (cleanPublic h.fields.nullifierBound)
  obtain ⟨_, t₂, h₂, g₂⟩ := padding t₁ 27#usize g₁ (by decide)
  obtain ⟨_, t₃, h₃, g₃⟩ := padding t₂ 28#usize g₂ (by decide)
  obtain ⟨_, _, v, d, setD, writeD, getD, gv, cd, ed⟩ := salt t₃ 29#usize state DOMAIN_CHANGE_SALT
    g₃ (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at ed
  obtain ⟨_, u, inC, writeC, gu⟩ := writeOutputNK h.change v 30#usize d gv (by decide)
    ca cz h.fields.changeBound cd ed
  have change := cleanPublic h.fields.changeBound
  obtain ⟨_, w, h₄, gw⟩ := padding u 32#usize gu (by decide)
  have empty : DigestCanonical (Array.repeat 10#usize AspisV2Client.aspis_core.field.M31.ZERO) := by
    intro i
    simp only [Array.repeat, Array.from_val, List.getElem_replicate, AspisV2Client.aspis_core.field.M31.ZERO]
    decide
  unfold zeroState zeroRate at h₂ h₃ h₄
  obtain ⟨_, _, _, _, _, out, pair, values, occupy, append, g⟩ := finishPaymentNK x _ _ _ s w _ _
    false gw change empty h.amounts h.opening.canonical h.live
  unfold zeroRate at setD
  unfold AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal
    AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_withdrawal_trace_24
  simp only [
    eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_validate,
    eq_aspis_statement_spend_VALUE_LIMIT,
    eq_aspis_statement_pool_v1_f5w24_trace_Trace24_zero,
    eq_aspis_core_field_M31_ZERO,
    eq_M31_PartialEq,
    eq_aspis_statement_poseidon24_DOMAIN_CHANGE_SALT,
    eq_aspis_statement_pool_v1_f5w24_trace_write_permutation_24,
    eq_aspis_statement_poseidon24_extract_packed_salt_24,
    eq_aspis_statement_pool_v1_f5w24_trace_note_input_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_sponge_24,
    eq_aspis_statement_spend_DOMAIN_NOTE,
    eq_aspis_statement_pool_v1_f5w24_types_PairLeafWitness24_single_output,
    eq_aspis_statement_pool_v1_f5w24_trace_write_pair_leaf_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_value_aux_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_input_occupancy_24,
    eq_aspis_statement_pool_v1_f5w24_trace_build_late_append_24,
    eq_aspis_statement_pool_v1_f5w24_trace_build_withdrawal_trace_24_closure_Insts_CoreOpsFunctionFnOnceTupleU32OptionU32_call_once,
    pub, core.result.Result.Insts.CoreOpsTry.branch,
    nz, bx, bz, valueLimit, ite_false, add, AspisV2ClientPin8.core.option.Option.and_then, AspisV2Client.core.option.Option.and_then,
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_withdrawal_trace_24.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32.call_once,
    fee, optionSame, Bool.false_eq_true, h₀, h₁, equal, h₂, h₃, setD, writeD, getD,
    inC, writeC, h₄, PairLeafWitness24.single_output, checked change,
    ite_true, pair, values, occupy, append, lift, bind_ok, uncurry]
  exact ⟨out, _, rfl, g⟩

def witnessInputNK : ArgsNK → InputNK
  | .send _ x _ _ _ _ _ => x
  | .withdraw _ x _ _ _ _ => x

theorem buildNK (a : ArgsNK) (h : ValidInputNK a) :
    ∃ t st, callNK a = .ok (.Ok (t, st)) ∧ Runtime.Columns t ∧ OriginNK a t st ∧
      OccupancyNK t (witnessInputNK a) := by
  have run : ∃ t st, callNK a = .ok (.Ok (t, st)) ∧ Good t ∧ OccupancyNK t (witnessInputNK a) := by
    cases a with
    | send => exact transferSuccessNK _ _ _ _ _ _ _ h
    | withdraw => exact withdrawalSuccessNK _ _ _ _ _ _ h
  obtain ⟨t, st, e, g, o⟩ := run
  exact ⟨t, st, e, columns _ g, originNK _ _ _ e, o⟩

#print axioms transferSuccessNK
#print axioms withdrawalSuccessNK
#print axioms buildNK
end V2.ClientProof.Construction.NK
