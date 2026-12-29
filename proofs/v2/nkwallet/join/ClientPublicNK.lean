import nkwallet.join.ClientB3NK
import ClientPublic

noncomputable section
namespace V2.ClientProof.Construction.Request.NK
open Aeneas Aeneas.Std AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open ZK3.Campaign.Seeded.Online Coupling.R3
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.NK V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.ClientProof.Construction.Request
open V2.NKWallet.ClientParityNK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def fieldsNK : ArgsNK → Fields
  | .send p _ _ _ s l n => ⟨.PrivateTransfer p, s, l, n⟩
  | .withdraw p _ _ s l n => ⟨.Withdrawal p, s, l, n⟩

theorem computedNK (x : InputNK) (y z f : U32) (s : Snapshot) (t : CTrace)
    (l r : Words) (b : Bool) (g : Good t) (cl : DigestCanonical l) (cr : DigestCanonical r)
    (amt : Amounts x.value y z f) (bit : x.pair_leaf.second_occupied.val < P24) (hs : Live s) :
    ∃ pair v w u after out,
      write_pair_leaf_24 t 33#usize l r b = .ok (pair, v) ∧
      write_value_aux_24 v (Array.make 3#usize [x.value, y, z]) = .ok w ∧
      write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      build_late_append_24 u s pair = .ok (.Ok after, out) ∧ calculated s l r b after := by
  obtain ⟨p, v, w, u, a, out, hw, hv, ho, ha, _⟩ := finishPaymentNK x y z f s t l r b g cl cr amt bit hs
  obtain ⟨d, _, hd, _, cd, ed⟩ := leaf t 33#usize l r b g (by decide)
    (cleanOfCanonical _ cl) (cleanOfCanonical _ cr)
  have dp : d = p := congrArg Prod.fst (Result.ok_injective (hd.symm.trans hw))
  obtain ⟨q, hq, cq, eq⟩ := Path.pairHash l r b
  rw [← sameWords cd cq (ed.trans eq.symm), dp] at hq
  exact ⟨p, v, w, u, a, out, hw, hv, ho, ha, afterAppend _ _ _ _ _ _ _ _ hq ha⟩

theorem transferAfterNK (p : PrivateTransferPublic24) (x : InputNK) (r c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : SendNK p x r c s) :
    ∃ t after, AspisV2ClientPin8.f5w24_prover.client_wallet.transfer p x r c s l n =
      .ok (.Ok (t, ⟨.PrivateTransfer p, ⟨s, after, l, n⟩⟩)) ∧
      calculated s p.recipient_commitment p.change_commitment true after := by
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
  obtain ⟨_, _, _, _, a, out, pair, values, occupy, append, calc_ok⟩ := computedNK x _ _ _ s u _ _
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
  exact ⟨out, a, rfl, calc_ok⟩

theorem withdrawalAfterNK (p : WithdrawalPublic24) (x : InputNK) (c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : WithdrawNK p x c s) :
    ∃ t after, AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal p x c s l n =
      .ok (.Ok (t, ⟨.Withdrawal p, ⟨s, after, l, n⟩⟩)) ∧
      calculated s p.change_commitment (Array.repeat 10#usize AspisV2Client.aspis_core.field.M31.ZERO) false after := by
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
  obtain ⟨_, _, _, _, a, out, pair, values, occupy, append, calc_ok⟩ := computedNK x _ _ _ s w _ _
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
  exact ⟨out, a, rfl, calc_ok⟩

theorem projectedNK (a : ArgsNK) (h : ValidInputNK a) :
    ∃ t i, (fieldsNK a).append = .ok (.Ok (t, i)) ∧
      publishedNK a h = (fieldsNK a).finish t := by
  have run := (builtNK a h).1
  cases a with
  | send p x r c s l n =>
    obtain ⟨_, _, ok, t, i, app, rfl⟩ := transferAfterNK p x r c s l n h
    exact ⟨t, i, app, congrArg Prod.snd (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))⟩
  | withdraw p x c s l n =>
    obtain ⟨_, _, ok, t, i, app, rfl⟩ := withdrawalAfterNK p x c s l n h
    exact ⟨t, i, app, congrArg Prod.snd (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))⟩

theorem builtStatementNK (a : ArgsNK) (h : ValidInputNK a) (p : Wire.PublicPayment)
    (eq : fieldsNK a = inputs p) (treeOK : correctTree p) :
    statement (publishedNK a h) = Builder.pub p := by
  obtain ⟨t, i, app, e⟩ := projectedNK a h
  rw [eq] at app e
  rw [e, Fields.finish, treeOK t i app]
  exact statement_inverse _

theorem bytesNK (a : ArgsNK) (h : ValidInputNK a) (p : Wire.PublicPayment)
    (eq : fieldsNK a = inputs p) (treeOK : correctTree p) :
    ∃ v, (publishedNK a h).encode_public_bytes = .ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement p).bytes.bytes ∧ v.val.length = 2037 := by
  rw [← encode, builtStatementNK a h p eq treeOK]
  obtain ⟨v, ok, e, n⟩ := Builder.encoding p
  exact ⟨v, ok, by simpa only [alloc.vec.Vec.deref, Slice.from_val] using e, n⟩

#print axioms projectedNK
#print axioms builtStatementNK
#print axioms bytesNK
end V2.ClientProof.Construction.Request.NK
