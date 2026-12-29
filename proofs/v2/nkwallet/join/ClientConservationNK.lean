import nkwallet.join.ClientPublicNK
import ClientConservation

noncomputable section
namespace V2.ClientProof.Construction.Value.NK
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment
open AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open ZK3.Campaign.Seeded.Online Coupling.R3
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.NK V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.ClientProof.Construction.Request V2.ClientProof.Construction.Request.NK
open V2.ClientProof.Construction.Value
open V2.NKWallet.ClientParityNK
open scoped V2.Sound.Concrete Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem stampNK (w : CTrace) (x : InputNK) (g : Good w) (bit : x.pair_leaf.second_occupied.val < P24)
    (y z : U32) (h : layout x.value y z 30 w.state) :
    ∃ u, write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      Good u ∧ layout x.value y z 30 u.state := by
  obtain ⟨_, _, hv, mv, fit, r⟩ := save w.state 0#usize 1017#usize _ g.1 (by decide) (by decide) bit
  have ok : (core.convert.num.FromU32Bool.from x.selected_second).val < P24 := by
    cases x.selected_second <;> with_unfolding_all decide
  obtain ⟨_, _, hw, mw, fit', s⟩ := save _ 1#usize 1017#usize _ fit (by decide) (by decide) ok
  simp only [write_input_occupancy_24, hv, mv, bind_ok, uncurry, occupancyRow, lift, hw, mw]
  refine ⟨_, rfl, ⟨fit', g.2⟩, transport ?_ h⟩
  intro i j _ hj
  have ne : (1017#usize).val ≠ j := by change 1017 ≠ j; omega
  exact (s.2 i j (.inr ne)).trans (r.2 i j (.inr ne))

theorem finishNK (x : InputNK) (y z f : U32) (s : Snapshot) (t : CTrace)
    (l r : Words) (b : Bool) (g : Good t) (cl : DigestCanonical l) (cr : DigestCanonical r)
    (amt : Amounts x.value y z f) (bit : x.pair_leaf.second_occupied.val < P24) (hs : Live s) :
    ∃ pair v w u after out,
      write_pair_leaf_24 t 33#usize l r b = .ok (pair, v) ∧
      write_value_aux_24 v (Array.make 3#usize [x.value, y, z]) = .ok w ∧
      write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      build_late_append_24 u s pair = .ok (.Ok after, out) ∧ layout x.value y z 30 out.state := by
  obtain ⟨pair, v, hv, gv, c, _⟩ := leaf t 33#usize l r b g (by decide) (cleanOfCanonical _ cl)
    (cleanOfCanonical _ cr)
  obtain ⟨w, hw, gw, r⟩ := writeHeader v _ _ _ _ gv amt
  obtain ⟨u, hu, gu, q⟩ := stampNK w x gw bit y z r
  obtain ⟨after, out, ho, ⟨_, frame⟩, _⟩ := Framed.late (before := u) s hs u pair
    ⟨⟨gu.1, fun _ _ _ => rfl⟩, gu.2⟩ c
  exact ⟨pair, v, w, u, after, out, hv, hw, hu, ho, transport (fun i j h _ => frame i j (by omega)) q⟩

theorem transferLayoutNK (p : PrivateTransferPublic24) (x : InputNK) (r c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : SendNK p x r c s) :
    ∃ t st, AspisV2ClientPin8.f5w24_prover.client_wallet.transfer p x r c s l n = .ok (.Ok (t, st)) ∧
      layout x.value r.value c.value 30 t.state := by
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
  obtain ⟨_, _, _, _, _, out, pair, values, occupy, append, g⟩ := finishNK x _ _ _ s u _ _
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

theorem withdrawalLayoutNK (p : WithdrawalPublic24) (x : InputNK) (c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : WithdrawNK p x c s) :
    ∃ t st, AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal p x c s l n = .ok (.Ok (t, st)) ∧
      layout x.value p.amount c.value 30 t.state := by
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
  obtain ⟨_, _, _, _, _, out, pair, values, occupy, append, g⟩ := finishNK x _ _ _ s w _ _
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

attribute [local irreducible] madeNK actual
theorem retainedNK (a : ArgsNK) (h : ValidInputNK a) :
    ∃ x y z, Amounts x y z (fee (fieldsNK a).payment) ∧
      layout x y z 30 (madeNK a h).state := by
  have run := (builtNK a h).1
  cases a with
  | send p x r c s l n =>
    change SendNK p x r c s at h
    obtain ⟨t, _, ok, g⟩ := transferLayoutNK p x r c s l n h
    have eq := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))
    exact ⟨_, _, _, h.amounts, by rw [show madeNK (.send p x r c s l n) h = t from eq]; exact g⟩
  | withdraw p x c s l n =>
    change WithdrawNK p x c s at h
    obtain ⟨t, _, ok, g⟩ := withdrawalLayoutNK p x c s l n h
    have eq := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))
    exact ⟨_, _, _, h.amounts, by rw [show madeNK (.withdraw p x c s l n) h = t from eq]; exact g⟩

theorem equationNK (a : ArgsNK) (h : ValidInputNK a) (p : Wire.PublicPayment)
    (fields : fieldsNK a = inputs p) (D : Geometry M F G) (k : Nat) :
    conservation p.data.toStatement (cell (matrix D (madeNK a h)) 1014)
      (cell (matrix D (madeNK a h)) 1015) k = 0 := by
  obtain ⟨x, y, z, amt, ⟨hx, hy, hd, hd', hz⟩, digits⟩ := retainedNK a h
  have total := amt.total
  rw [fields, feeField] at total
  have lt := amt.limit
  have sub : (delta x y).val = x.val - y.val := Matrix.difference x y (by omega)
  let v := fun j => if j < 16 then cell (matrix D (madeNK a h)) 1014 (3 + j)
    else cell (matrix D (madeNK a h)) 1015 (j - 14)
  have digit : ∀ j < 30, v j = (bit (delta x y) j : F) := by
    intro j hj
    obtain ⟨b, hb, e⟩ := digits j hj
    rw [← e]
    by_cases l : j < 16
    · simp only [col, row, l, ite_true] at hb
      exact (ite_eq_left l).trans (readCell D _ _ _ (by omega) (by decide) b hb)
    simp only [col, row, l, ite_false] at hb
    exact (ite_eq_right l).trans (readCell D _ _ _ (by omega) (by decide) b hb)
  obtain ⟨val, zero⟩ := binary _ (by omega : (delta x y).val < 2 ^ 30) v digit
  unfold conservation
  dsimp only
  split
  · rw [readCell D _ _ _ (by decide) (by decide) _ hd, val, sub_self]
  split
  · rw [readCell D _ _ _ (by decide) (by decide) _ hx, readCell D _ _ _ (by decide) (by decide) _ hy,
      sub_eq_zero, ← Nat.cast_sub (by omega : y.val ≤ x.val), readCell D _ _ _ (by decide) (by decide) _ hd, sub]
  split
  · have ef : algebraMap M F p.data.fee = (p.data.fee.val : F) := by
      exact (congrArg (algebraMap M F) (ZMod.natCast_zmod_val p.data.fee).symm).trans (map_natCast _ _)
    rw [readCell D _ _ _ (by decide) (by decide) _ hd', readCell D _ _ _ (by decide) (by decide) _ hz,
      sub_eq_zero, ← Nat.cast_sub (by omega : z.val ≤ (delta x y).val), ef,
      show (delta x y).val - z.val = p.data.fee.val by omega]
  exact zero k

theorem copiedNK (a : ArgsNK) (h : ValidInputNK a) :
    actual (madeNK a h) 2 1014 = actual (madeNK a h) 0 1015 := by
  obtain ⟨x, y, z, _, ⟨_, _, u, v, _⟩, _⟩ := retainedNK a h
  have size : (madeNK a h).state.val.length = 24 := Array.property _
  simp only [read, List.getElem?_eq_getElem (by omega : 2 < (madeNK a h).state.val.length),
    List.getElem?_eq_getElem (by omega : 0 < (madeNK a h).state.val.length), Option.bind_some] at u v
  unfold actual words clientColumn
  simp only [show (2 : Fin 27).val = 2 from rfl, show (0 : Fin 27).val = 0 from rfl,
    show (1014 : Fin 1024).val = 1014 from rfl, show (1015 : Fin 1024).val = 1015 from rfl,
    dite_eq_left (by decide : 2 < 24), dite_eq_left (by decide : 0 < 24), List.getElem?_map, u, v]

#print axioms retainedNK
#print axioms equationNK
#print axioms copiedNK
end V2.ClientProof.Construction.Value.NK
