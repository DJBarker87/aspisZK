import nkwallet.join.CommonBlocksNK
import nkwallet.join.ClientOutputsNK
import TraceSchedule

noncomputable section
namespace V2.ClientProof.Round.NK
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words packed squeeze)
open V2.ClientProof.NK V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.ClientProof.Interval (inc number more ended)
open V2.ClientProof.Round
open AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open V2.NKWallet.ClientParityNK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option pp.maxSteps 140

def toInput7 (x : InputNK) : Input :=
  ⟨x.nullifier_key, x.value, x.salt, x.pair_leaf, x.selected_second,
   x.membership_siblings, x.membership_index, x.input_lane, x.super_root_siblings⟩

theorem finishPaymentSlotsNK (x : InputNK) (y z f : U32) (s : Snapshot) (t : CTrace)
    (l r : Words) (occB : Bool) (g : Good t) (zt : ZeroTails t)
    (cl : DigestCanonical l) (cr : DigestCanonical r)
    (amt : Amounts x.value y z f) (bit : x.pair_leaf.second_occupied.val < P24) (hs : Live s) :
    ∃ pair v w u after out,
      write_pair_leaf_24 t 33#usize l r occB = .ok (pair, v) ∧
      write_value_aux_24 v (Array.make 3#usize [x.value, y, z]) = .ok w ∧
      write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      build_late_append_24 u s pair = .ok (.Ok after, out) ∧
      Good out ∧ ZeroTails out ∧
      AppendRecord s pair l r occB after out ∧
      PreservedBlocks t out (fun blk => 33 ≤ blk ∧ blk < 54) ∧
      PathPreserved t out (fun _ => False) :=
  finishPaymentSlots (toInput7 x) y z f s t l r occB g zt cl cr amt bit hs

theorem writeOutputSlotsNK {x : InputNK} {a dom : U32} {o : Construction.Output} {cm : Words}
    (h : OutputOpeningNK x a o dom cm) (t : CTrace) (k : Usize) (d : Words)
    (g : Good t) (room : k.val + 1 < 57) (ca : a.val < P24) (cv : o.value.val < P24)
    (cc : Forest.clean cm) (cd : DigestCanonical d)
    (ed : digest24OfArray d = squeeze (nf x.nullifier_key x.salt) dom.val) :
    let xs := o.owner_key.val ++ d.val ++ [o.value, a]
    let mid := Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14)
    ∃ inp u, note_input_24 o.owner_key d o.value a = .ok inp ∧
      write_sponge_24 t k AspisV2Client.aspis_statement.spend.DOMAIN_NOTE inp.to_slice = .ok (cm, u) ∧
      Good u ∧
      Slot u k.val (ClientProof.initial 0x41530003 22) (fun j => wordAt xs j) mid ∧
      Slot u (k.val + 1) mid (fun j => if j < 8 then wordAt xs (14 + j) else 0) (sponge 0x41530003 xs) ∧
      digestOfState24 (sponge 0x41530003 xs) = digest24OfArray cm ∧
      PreservedBlocks t u (fun blk => blk = k.val ∨ blk = k.val + 1) ∧
      PathPreserved t u (fun _ => False) ∧ (ZeroTails t → ZeroTails u) := by
  dsimp only
  obtain ⟨inp, y, u, hi, hw, gu, cy, ey, sl1, sl2, pb, pp, zt⟩ :=
    writeNoteSlots t k o.owner_key d o.value a g room h.key cd cv ca
  have eqCm : y = cm := sameWords cy (cleanPublic cc) (ey.trans (h.commitment d cd ed))
  rw [eqCm] at hw
  exact ⟨inp, u, hi, hw, gu, sl1, sl2, h.commitment d cd ed, pb, pp, zt⟩

structure TransferBlocksNK (p : PrivateTransferPublic24) (x : InputNK) (r c : Construction.Output) (s : Snapshot)
    (after : PairVerifiedAfterstate24) (u : CTrace)
    (ak owner dCh dRec pair : Words) (chSaltSt recSaltSt : State24) : Prop where
  common : CommonRecordNK ak owner x p.asset_id p.anchor_root p.nullifier u
  b29 : Slot u 29 (nf x.nullifier_key x.salt) (fun j => if j = 0 then (0x41530007 : M24) else 0) chSaltSt
  dChEq : digest24OfArray dCh = ClientProof.packed chSaltSt
  b32 : Slot u 32 (nf x.nullifier_key x.salt) (fun j => if j = 0 then (0x41530008 : M24) else 0) recSaltSt
  dRecEq : digest24OfArray dRec = ClientProof.packed recSaltSt
  b27 : let xs := r.owner_key.val ++ dRec.val ++ [r.value, p.asset_id]
    Slot u 27 (ClientProof.initial 0x41530003 22) (fun j => wordAt xs j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
  b28 : let xs := r.owner_key.val ++ dRec.val ++ [r.value, p.asset_id]
    Slot u 28 (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
      (fun j => if j < 8 then wordAt xs (14 + j) else 0) (sponge 0x41530003 xs)
  b28Out : digestOfState24 (sponge 0x41530003 (r.owner_key.val ++ dRec.val ++ [r.value, p.asset_id])) =
    digest24OfArray p.recipient_commitment
  b30 : let xs := c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id]
    Slot u 30 (ClientProof.initial 0x41530003 22) (fun j => wordAt xs j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
  b31 : let xs := c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id]
    Slot u 31 (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
      (fun j => if j < 8 then wordAt xs (14 + j) else 0) (sponge 0x41530003 xs)
  b31Out : digestOfState24 (sponge 0x41530003 (c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id])) =
    digest24OfArray p.change_commitment
  app : AppendRecord s pair p.recipient_commitment p.change_commitment true after u

structure WithdrawalBlocksNK (p : WithdrawalPublic24) (x : InputNK) (c : Construction.Output) (s : Snapshot)
    (after : PairVerifiedAfterstate24) (u : CTrace)
    (ak owner dCh pair : Words) (chSaltSt : State24) : Prop where
  common : CommonRecordNK ak owner x p.asset_id p.anchor_root p.nullifier u
  b27 : Slot u 27 (fun _ => 0) (fun _ => 0) (Perm.permute24 (fun _ => 0))
  b28 : Slot u 28 (fun _ => 0) (fun _ => 0) (Perm.permute24 (fun _ => 0))
  b29 : Slot u 29 (nf x.nullifier_key x.salt) (fun j => if j = 0 then (0x41530007 : M24) else 0) chSaltSt
  dChEq : digest24OfArray dCh = ClientProof.packed chSaltSt
  b30 : let xs := c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id]
    Slot u 30 (ClientProof.initial 0x41530003 22) (fun j => wordAt xs j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
  b31 : let xs := c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id]
    Slot u 31 (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14))
      (fun j => if j < 8 then wordAt xs (14 + j) else 0) (sponge 0x41530003 xs)
  b31Out : digestOfState24 (sponge 0x41530003 (c.owner_key.val ++ dCh.val ++ [c.value, p.asset_id])) =
    digest24OfArray p.change_commitment
  b32 : Slot u 32 (fun _ => 0) (fun _ => 0) (Perm.permute24 (fun _ => 0))
  app : AppendRecord s pair p.change_commitment (Array.repeat 10#usize AspisV2Client.aspis_core.field.M31.ZERO) false after u

theorem transferSlotsNK (p : PrivateTransferPublic24) (x : InputNK) (r c : Construction.Output) (s : Snapshot)
    (l : U8) (n : U64) (h : SendNK p x r c s) :
    ∃ t after ak owner dCh dRec pair chSaltSt recSaltSt,
      AspisV2ClientPin8.f5w24_prover.client_wallet.transfer p x r c s l n =
        .ok (.Ok (t, ⟨.PrivateTransfer p, ⟨s, after, l, n⟩⟩)) ∧
      TransferBlocksNK p x r c s after t ak owner dCh dRec pair chSaltSt recSaltSt := by
  obtain ⟨nz, bx, ny, by', bz, bf⟩ := h.amounts.bounds
  obtain ⟨j, add, fee⟩ := h.amounts.add
  have pub := transferValid p h.fields bf h.recipient
  obtain ⟨cx, cy, cz, _⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t0, h0, g0⟩ := Matrix.init
  have zt0 := ZeroTails.init h0
  obtain ⟨state, t1, ak, owner, h1, g1, cs, es, com1⟩ := commonSlotsNK x _ _ _ h.opening t0 g0 zt0 cx ca
    (cleanPublic h.fields.nullifierBound)
  obtain ⟨_, v29, v, dCh, setD, writeD, getD, gv, cdCh, pkCh, edCh, sl29, aw29⟩ :=
    saltSlot t1 29#usize state DOMAIN_CHANGE_SALT g1 (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at edCh sl29
  have domCh : DOMAIN_CHANGE_SALT.val = 0x41530007 := by unfold DOMAIN_CHANGE_SALT; rfl
  rw [domCh] at sl29
  have ztv := com1.zt.away aw29
  obtain ⟨_, v32, w, dRec, setE, writeE, getE, gw, cdRec, pkRec, edRec, sl32, aw32⟩ :=
    saltSlot v 32#usize state DOMAIN_RECIPIENT_SALT gv (by decide) cs (by unfold DOMAIN_RECIPIENT_SALT; decide)
  rw [es] at edRec sl32
  have domRec : DOMAIN_RECIPIENT_SALT.val = 0x41530008 := by unfold DOMAIN_RECIPIENT_SALT; rfl
  rw [domRec] at sl32
  have ztw := ztv.away aw32
  obtain ⟨_, m, inR, writeR, gm, sl27, sl28, out28, pb27, pp27, zt27⟩ := writeOutputSlotsNK h.payment w 27#usize dRec gw
    (by decide) ca cy h.recipient cdRec edRec
  have ztm := zt27 ztw
  obtain ⟨_, u, inC, writeC, gu, sl30, sl31, out31, pb30, pp30, zt30⟩ := writeOutputSlotsNK h.change m 30#usize dCh gm
    (by decide) ca cz h.fields.changeBound cdCh edCh
  have ztu := zt30 ztm
  have change := cleanPublic h.fields.changeBound
  have recipient := cleanPublic h.recipient
  obtain ⟨pair, _, _, _, after, out, pairW, values, occupy, append, _, ztout, appRec, pbApp, ppApp⟩ :=
    finishPaymentSlotsNK x _ _ _ s u _ _ true gu ztu recipient change h.amounts h.opening.canonical h.live
  unfold zeroRate at setD setE
  have hRun : AspisV2ClientPin8.f5w24_prover.client_wallet.transfer p x r c s l n =
      .ok (.Ok (out, ⟨.PrivateTransfer p, ⟨s, after, l, n⟩⟩)) := by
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
      fee, optionSame, Bool.false_eq_true, h0, h1, equal, setD, writeD, getD, setE, writeE, getE,
      inR, writeR, inC, writeC, PairLeafWitness24.two_outputs, checked change, checked recipient,
      ite_true, pairW, values, occupy, append, lift, bind_ok, uncurry]
  change Away t1 v (16 * 29) at aw29
  change Away v w (16 * 32) at aw32
  change PreservedBlocks w m (fun b => b = 27 ∨ b = 28) at pb27
  change PreservedBlocks m u (fun b => b = 30 ∨ b = 31) at pb30
  have pbFromM : PreservedBlocks m out (fun blk => blk = 30 ∨ blk = 31 ∨ (33 ≤ blk ∧ blk < 54)) :=
    (pb30.trans pbApp).mono (by intro blk h; rcases h with (h | h) | h <;> omega)
  have pbFromW : PreservedBlocks w out (fun blk => blk = 27 ∨ blk = 28 ∨ blk = 30 ∨ blk = 31 ∨ (33 ≤ blk ∧ blk < 54)) :=
    (pb27.trans pbFromM).mono (by intro blk h; rcases h with (h | h) | h <;> omega)
  have pbFromV : PreservedBlocks v out (fun blk => blk = 32 ∨ blk = 27 ∨ blk = 28 ∨ blk = 30 ∨ blk = 31 ∨ (33 ≤ blk ∧ blk < 54)) :=
    ((PreservedBlocks.ofAway aw32).trans pbFromW).mono (by intro blk h; rcases h with h | h; exact .inl h; exact .inr h)
  have pbFrom1 : PreservedBlocks t1 out (fun blk => 27 ≤ blk ∧ blk < 54) :=
    ((PreservedBlocks.ofAway aw29).trans pbFromV).mono (by intro blk h; rcases h with h | h | h | h | h | h | h <;> omega)
  have ppFrom1 : PathPreserved t1 out (fun _ => False) :=
    (((((PathPreserved.ofAway (by decide) aw29).trans (PathPreserved.ofAway (by decide) aw32)).trans pp27).trans pp30).trans ppApp).mono
      (by intro _ h; rcases h with (((h | h) | h) | h) | h <;> exact h)
  exact ⟨out, after, ak, owner, dCh, dRec, pair, state24OfArray v29, state24OfArray v32, hRun, {
    common := com1.preserved ztout pbFrom1 (by intro blk h; omega) ppFrom1
    b29 := sl29.preserved (by decide) pbFromV (by omega)
    dChEq := pkCh
    b32 := sl32.preserved (by decide) pbFromW (by omega)
    dRecEq := pkRec
    b27 := sl27.preserved (by decide) pbFromM (by omega)
    b28 := sl28.preserved (by decide) pbFromM (by omega)
    b28Out := out28
    b30 := sl30.preserved (by decide) pbApp (by omega)
    b31 := sl31.preserved (by decide) pbApp (by omega)
    b31Out := out31
    app := appRec
  }⟩

theorem withdrawalSlotsNK (p : WithdrawalPublic24) (x : InputNK) (c : Construction.Output) (s : Snapshot)
    (l : U8) (n : U64) (h : WithdrawNK p x c s) :
    ∃ t after ak owner dCh pair chSaltSt,
      AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal p x c s l n =
        .ok (.Ok (t, ⟨.Withdrawal p, ⟨s, after, l, n⟩⟩)) ∧
      WithdrawalBlocksNK p x c s after t ak owner dCh pair chSaltSt := by
  obtain ⟨nz, bx, ny, by', bz, bf⟩ := h.amounts.bounds
  obtain ⟨j, add, fee⟩ := h.amounts.add
  have pub := withdrawalValid p h.fields bf ny by' h.destination
  obtain ⟨cx, cy, cz, _⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t0, h0, g0⟩ := Matrix.init
  have zt0 := ZeroTails.init h0
  obtain ⟨state, t1, ak, owner, h1, g1, cs, es, com1⟩ := commonSlotsNK x _ _ _ h.opening t0 g0 zt0 cx ca
    (cleanPublic h.fields.nullifierBound)
  obtain ⟨_, t2, h2, g2, sl27, aw27⟩ := paddingSlot t1 27#usize g1 (by decide)
  have zt2 := com1.zt.away aw27
  obtain ⟨_, t3, h3, g3, sl28, aw28⟩ := paddingSlot t2 28#usize g2 (by decide)
  have zt3 := zt2.away aw28
  obtain ⟨_, v29, v, dCh, setD, writeD, getD, gv, cdCh, pkCh, edCh, sl29, aw29⟩ :=
    saltSlot t3 29#usize state DOMAIN_CHANGE_SALT g3 (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at edCh sl29
  have domCh : DOMAIN_CHANGE_SALT.val = 0x41530007 := by unfold DOMAIN_CHANGE_SALT; rfl
  rw [domCh] at sl29
  have ztv := zt3.away aw29
  obtain ⟨_, u, inC, writeC, gu, sl30, sl31, out31, pb30, pp30, zt30⟩ := writeOutputSlotsNK h.change v 30#usize dCh gv
    (by decide) ca cz h.fields.changeBound cdCh edCh
  have ztu := zt30 ztv
  have change := cleanPublic h.fields.changeBound
  obtain ⟨_, w, h4, gw, sl32, aw32⟩ := paddingSlot u 32#usize gu (by decide)
  have ztw := ztu.away aw32
  have empty : DigestCanonical (Array.repeat 10#usize AspisV2Client.aspis_core.field.M31.ZERO) := by
    intro i; simp only [Array.repeat, Array.from_val, List.getElem_replicate, AspisV2Client.aspis_core.field.M31.ZERO]; decide
  unfold zeroState zeroRate at h2 h3 h4
  obtain ⟨pair, _, _, _, after, out, pairW, values, occupy, append, _, ztout, appRec, pbApp, ppApp⟩ :=
    finishPaymentSlotsNK x _ _ _ s w _ _ false gw ztw change empty h.amounts h.opening.canonical h.live
  unfold zeroRate at setD
  have hRun : AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal p x c s l n =
      .ok (.Ok (out, ⟨.Withdrawal p, ⟨s, after, l, n⟩⟩)) := by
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
      fee, optionSame, Bool.false_eq_true, h0, h1, equal, h2, h3, setD, writeD, getD,
      inC, writeC, h4, PairLeafWitness24.single_output, checked change,
      ite_true, pairW, values, occupy, append, lift, bind_ok, uncurry]
  change Away t1 t2 (16 * 27) at aw27
  change Away t2 t3 (16 * 28) at aw28
  change Away t3 v (16 * 29) at aw29
  change PreservedBlocks v u (fun b => b = 30 ∨ b = 31) at pb30
  change Away u w (16 * 32) at aw32
  have pbFromU : PreservedBlocks u out (fun blk => blk = 32 ∨ (33 ≤ blk ∧ blk < 54)) :=
    ((PreservedBlocks.ofAway aw32).trans pbApp).mono (by intro blk h; rcases h with h | h; exact .inl h; exact .inr h)
  have pbFromV : PreservedBlocks v out (fun blk => blk = 30 ∨ blk = 31 ∨ blk = 32 ∨ (33 ≤ blk ∧ blk < 54)) :=
    (pb30.trans pbFromU).mono (by intro blk h; rcases h with (h | h) | h <;> omega)
  have pbFrom3 : PreservedBlocks t3 out (fun blk => blk = 29 ∨ blk = 30 ∨ blk = 31 ∨ blk = 32 ∨ (33 ≤ blk ∧ blk < 54)) :=
    ((PreservedBlocks.ofAway aw29).trans pbFromV).mono (by intro blk h; rcases h with h | h; exact .inl h; exact .inr h)
  have pbFrom2 : PreservedBlocks t2 out (fun blk => blk = 28 ∨ blk = 29 ∨ blk = 30 ∨ blk = 31 ∨ blk = 32 ∨ (33 ≤ blk ∧ blk < 54)) :=
    ((PreservedBlocks.ofAway aw28).trans pbFrom3).mono (by intro blk h; rcases h with h | h; exact .inl h; exact .inr h)
  have pbFrom1 : PreservedBlocks t1 out (fun blk => 27 ≤ blk ∧ blk < 54) :=
    ((PreservedBlocks.ofAway aw27).trans pbFrom2).mono (by intro blk h; rcases h with h | h | h | h | h | h | h <;> omega)
  have ppFrom1 : PathPreserved t1 out (fun _ => False) :=
    ((((((PathPreserved.ofAway (by decide) aw27).trans (PathPreserved.ofAway (by decide) aw28)).trans
      (PathPreserved.ofAway (by decide) aw29)).trans pp30).trans (PathPreserved.ofAway (by decide) aw32)).trans ppApp).mono
      (by intro _ h; rcases h with ((((h | h) | h) | h) | h) | h <;> exact h)
  exact ⟨out, after, ak, owner, dCh, pair, state24OfArray v29, hRun, {
    common := com1.preserved ztout pbFrom1 (by intro blk h; omega) ppFrom1
    b27 := sl27.preserved (by decide) pbFrom2 (by omega)
    b28 := sl28.preserved (by decide) pbFrom3 (by omega)
    b29 := sl29.preserved (by decide) pbFromV (by omega)
    dChEq := pkCh
    b30 := sl30.preserved (by decide) pbFromU (by omega)
    b31 := sl31.preserved (by decide) pbFromU (by omega)
    b31Out := out31
    b32 := sl32.preserved (by decide) pbApp (by omega)
    app := appRec
  }⟩

#print axioms transferSlotsNK
#print axioms withdrawalSlotsNK
end V2.ClientProof.Round.NK
