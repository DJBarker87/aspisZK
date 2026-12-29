import nkwallet.join.ClientFamiliesNK
import WriterBridge

noncomputable section
namespace V2.ClientProof.Construction.Auxiliary.NK
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment
open AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open ZK3.Campaign.Seeded.Online Coupling.R3
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.NK V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.ClientProof.Construction.Request V2.ClientProof.Construction.Request.NK
open V2.ClientProof.Construction.Value V2.ClientProof.Construction.Value.NK
open V2.ClientProof.Construction.Auxiliary
open V2.NKWallet.ClientParityNK V2Model.NK
open scoped V2.Sound.Concrete Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

private theorem copy2A :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop2 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy3A :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop3 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1 := by
  with_unfolding_all rfl
private theorem copy4A :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop4 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy5A :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop5 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1 := by
  with_unfolding_all rfl
private theorem copy6A :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop6 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy7A :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop7 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1 := by
  with_unfolding_all rfl

theorem openNoteTrackedNK {sel : U32} {x : InputNK} {a : U32} {anchor nullifier : Words}
    (h : OpeningNK x a anchor nullifier) (t : CTrace) (g : Tracked sel t)
    (cv : x.value.val < P24) (ca : a.val < P24) :
    ∃ ak t₁ pre2 abs1 out t₂ o inp t₃,
      write_sponge_24 t 3#usize AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN
        x.auth_secret.to_slice = .ok (ak, t₁) ∧
      ownerInputsNK ak x.nullifier_key = .ok (pre2, abs1) ∧
      write_permutation_24 t₁ 0#usize pre2 abs1 = .ok (out, t₂) ∧
      firstTen out = .ok o ∧
      note_input_24 o x.salt x.value a = .ok inp ∧
      write_sponge_24 t₂ 1#usize AspisV2Client.aspis_statement.spend.DOMAIN_NOTE inp.to_slice =
        .ok (chosenNK x, t₃) ∧
      Tracked sel t₃ := by
  have eauth : x.auth_secret.to_slice.val = x.auth_secret.val := by simp [Array.to_slice]
  have lenauth : x.auth_secret.to_slice.val.length = 10 := by
    rw [eauth, x.auth_secret.property]; rfl
  obtain ⟨ak, t₁, hak, gt₁, cak, eak⟩ := Auxiliary.spongeWrite t 3#usize
    AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN
    x.auth_secret.to_slice g (by decide) (fun _ => by decide)
    (by unfold AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN; decide)
    (by rw [eauth]; exact cleanOfCanonical _ h.auth) (by omega) (by omega)
  obtain ⟨pre2, abs1, hinp, cpre2, cabs1, eabs⟩ := ownerInputsNK_spec ak x.nullifier_key cak h.key
  obtain ⟨out, t₂, hout, gt₂, cout, eout⟩ := Auxiliary.block t₁ 0#usize pre2 abs1 gt₁ (by decide) cpre2 cabs1
  obtain ⟨o, ho, eo, co_of⟩ := firstTen_spec out
  have co : DigestCanonical o := co_of cout
  obtain ⟨inp, d, t₃, hi, hd, gt₃, cd, ed⟩ := Auxiliary.writeNote t₂ 1#usize o x.salt x.value a gt₂
    (by decide) co h.salt cv ca
  have c : DigestCanonical (chosenNK x) := by unfold chosenNK; split; exact h.second; exact h.first
  have eq := sameWords cd c (ed.trans (h.commitment ak o cak
    (by rw [eak, eauth]; unfold AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN; rfl)
    co (by rw [eo, eout, eabs])))
  exact ⟨ak, t₁, pre2, abs1, out, t₂, o, inp, t₃, hak, hinp, hout, ho, hi, by rw [hd, eq], gt₃⟩

theorem openPairTrackedNK {sel : U32} {x : InputNK} {a : U32} {anchor nullifier : Words}
    (h : OpeningNK x a anchor nullifier) (t : CTrace) (g : Tracked sel t) :
    ∃ u v, ordered_24 (chosenNK x) (otherNK x) (slotNK x) =
        .ok (x.pair_leaf.first_commitment, x.pair_leaf.second_commitment) ∧
      write_path_aux_24 t 0#usize (slotNK x) (chosenNK x) x.pair_leaf.first_commitment
        x.pair_leaf.second_commitment = .ok u ∧
      write_pair_leaf_24 u 4#usize x.pair_leaf.first_commitment x.pair_leaf.second_commitment
        (occNK x) = .ok (Path.leaf x.pair_leaf, v) ∧ Tracked (slotNK x) v ∧
        DigestCanonical (Path.leaf x.pair_leaf) := by
  have c : DigestCanonical (chosenNK x) := by unfold chosenNK; split; exact h.second; exact h.first
  have small : (slotNK x).val < P24 := by unfold slotNK; cases x.selected_second <;> with_unfolding_all decide
  obtain ⟨u, e, f⟩ := Auxiliary.pathAux t 0#usize _ _ _ _ g (by decide) small (cleanOfCanonical _ c)
    (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
    (by unfold Aligned chosenNK slotNK; cases x.selected_second <;> exact ⟨by decide, rfl⟩)
    (slotNK x) rfl
  obtain ⟨d, v, hv, gv, cd, ed⟩ := Auxiliary.leaf u 4#usize _ _ (occNK x) f (by decide)
    (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
  obtain ⟨_, cl, el⟩ := (Path.leafHash x.pair_leaf).choose_spec
  refine ⟨u, v, ?_, e, by rw [hv, sameWords cd cl (ed.trans el.symm)]; rfl, gv, cl⟩
  rw [ordered]
  unfold orient chosenNK otherNK slotNK
  cases x.selected_second <;> with_unfolding_all rfl

theorem finishOpenTrackedNK {sel : U32} {x : InputNK} {a : U32} {anchor nullifier : Words}
    (h : OpeningNK x a anchor nullifier) (t : CTrace) (g : Tracked sel t)
    (cn : DigestCanonical nullifier) :
    ∃ s u, finishInputNK t x anchor (chosenNK x) = .ok (.Ok (anchor, nullifier, chosenNK x, s), u) ∧
      Tracked sel u ∧ StateCanonical s ∧ state24OfArray s = nf x.nullifier_key x.salt := by
  obtain ⟨w, ew, hw⟩ := input20 x.nullifier_key x.salt
  have e : w.to_slice.val = x.nullifier_key.val ++ x.salt.val := by simp [Array.to_slice, ew]
  have len : w.to_slice.val.length = 20 := by
    rw [e, List.length_append, x.nullifier_key.property, x.salt.property]; rfl
  obtain ⟨s, u, hs, gu, cs, es⟩ := Auxiliary.spongeState t 25#usize
    AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER
    w.to_slice g (by decide) (fun _ => by decide)
    (by unfold AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER; decide)
    (by rw [e]; exact appendClean (cleanOfCanonical _ h.key) (cleanOfCanonical _ h.salt))
    (by omega) (by omega)
  have eq : state24OfArray s = nf x.nullifier_key x.salt := by
    rw [es, e]; unfold AspisV2Client.aspis_statement.spend.DOMAIN_NULLIFIER; rfl
  obtain ⟨n, hn, en, c⟩ := firstTen_spec s
  rw [eq] at en
  have nn := sameWords (c cs) cn (en.trans h.serial)
  exact ⟨s, u, by simp only [finishInputNK, hw, hs, hn, nn, bind_ok, uncurry], gu, cs, eq⟩

theorem commonTrackedNK {sel : U32} (x : InputNK) (a : U32) (anchor nullifier : Words)
    (h : OpeningNK x a anchor nullifier) (t : CTrace) (g : Tracked sel t)
    (cv : x.value.val < P24) (ca : a.val < P24) (cn : DigestCanonical nullifier) :
    ∃ s u, AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_common_24 t x a =
      .ok (.Ok (anchor, nullifier, chosenNK x, s), u) ∧
      Tracked (slotNK x) u ∧ StateCanonical s ∧ state24OfArray s = nf x.nullifier_key x.salt := by
  obtain ⟨ak, t₁, pre2, abs1, out, t₂, o, inp, t₃, hak, hinp, hout, ho, hi, ht, g₃⟩ :=
    openNoteTrackedNK h t g cv ca
  obtain ⟨t₄, t₅, ord, path, pair, g₅, c⟩ := openPairTrackedNK h t₃ g₃
  obtain ⟨t₆, localRun, g₆, c₆⟩ := Auxiliary.localWalk _ x.membership_index h.siblings 20 0#usize t₅ _ rfl g₅ c
  obtain ⟨t₇, upper, g₇, _⟩ := Auxiliary.upperWalk _ x.input_lane h.upper 3 0#usize t₆ _ rfl g₆ c₆
  rw [← rootNK.eq_def x, h.membership] at upper
  obtain ⟨s, u, final, gu, cs, es⟩ := finishOpenTrackedNK h t₇ g₇ cn
  refine ⟨s, u, ?_, gu, cs, es⟩
  have leafEq : x.pair_leaf.leaf_digest = .ok (Path.leaf x.pair_leaf) :=
    (Path.leafHash _).choose_spec.1
  have selEq : (if x.selected_second then Result.ok x.pair_leaf.second_commitment
      else Result.ok x.pair_leaf.first_commitment) = .ok (chosenNK x) := by
    unfold chosenNK; split <;> rfl
  have othEq : (if x.selected_second then Result.ok x.pair_leaf.first_commitment
      else Result.ok x.pair_leaf.second_commitment) = .ok (otherNK x) := by
    unfold otherNK; split <;> rfl
  unfold slotNK at ord path
  unfold occNK at pair
  simp only [finishInputNK, nfWords, firstTen, Std.bind_assoc, bind_ok, uncurry, lift,
    AspisV2Client.aspis_core.field.M31.ZERO] at final
  unfold AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_common_24
  simp only [
    eq_aspis_statement_poseidon24_digest24_canonical,
    eq_aspis_statement_pool_v1_f5w24_trace_write_sponge_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_permutation_24,
    eq_aspis_statement_pool_v1_f5w24_trace_note_input_24,
    eq_aspis_statement_pool_v1_f5w24_trace_ordered_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_path_aux_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_pair_leaf_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_sponge_state_24,
    eq_aspis_statement_pool_v1_f5w24_types_PairLeafWitness24_leaf_digest,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop0,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop1,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop2,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop3,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop4,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop5,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop6,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop7,
    eq_aspis_statement_spend_DOMAIN_NOTE,
    eq_aspis_statement_spend_DOMAIN_NULLIFIER,
    eq_aspis_core_field_M31_ZERO,
    eq_M31_ONE, eq_M31_Copy, eq_M31_PartialEq, eq_M31_PartialEq_eq,
    checked h.auth, checked h.key, ite_true,
    lift, bind_ok, uncurry, hak]
  unfold ownerInputsNK at hinp
  simp only [lift, bind_ok] at hinp
  obtain ⟨⟨s1, back1⟩, hs1, hinp⟩ := returned hinp
  obtain ⟨s3, hs3, hinp⟩ := returned hinp
  obtain ⟨pre2', hpre2', hinp⟩ := returned hinp
  obtain ⟨⟨s4, back2⟩, hs4, hinp⟩ := returned hinp
  obtain ⟨s6, hs6, hinp⟩ := returned hinp
  simp only [Result.ok.injEq, Prod.mk.injEq] at hinp
  obtain ⟨rfl, rfl⟩ := hinp
  unfold firstTen at ho
  obtain ⟨m0, hm0, ho⟩ := returned ho
  obtain ⟨m1, hm1, ho⟩ := returned ho
  obtain ⟨m2, hm2, ho⟩ := returned ho
  obtain ⟨m3, hm3, ho⟩ := returned ho
  obtain ⟨m4, hm4, ho⟩ := returned ho
  obtain ⟨m5, hm5, ho⟩ := returned ho
  obtain ⟨m6, hm6, ho⟩ := returned ho
  obtain ⟨m7, hm7, ho⟩ := returned ho
  obtain ⟨m8, hm8, ho⟩ := returned ho
  obtain ⟨m9, hm9, ho⟩ := returned ho
  cases Result.ok_injective ho
  simp only [hs1, hs3, hpre2', hs4, hs6, hout, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9,
    hi, ht, bind_ok, uncurry, lift,
    copy2A, copy3A, copy4A, copy5A, copy6A, copy7A,
    selEq, othEq, equal, ord, path, leafEq, unequal,
    AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
    Bool.false_eq_true, ite_false]
  have one := h.occupied
  rcases h.bit with e | e
  · have off : x.selected_second = false := by
      by_contra! bad
      have f := one (by simpa using bad)
      rw [e] at f
      exact absurd f (by decide)
    simp only [e, ne_eq, not_true_eq_false, decide_false] at pair
    simp only [off, e, AspisV2Client.aspis_core.field.M31.ZERO, ne_eq, not_true_eq_false,
      decide_false, Bool.false_eq_true, ite_false, pair, bind_ok, uncurry, equal,
      localRun, upper]
    exact final
  have diff : (1#u32) ≠ 0#u32 := by decide
  simp only [e, ne_eq, diff, not_false_eq_true, decide_true] at pair
  simp only [e, AspisV2Client.aspis_core.field.M31.ZERO, AspisV2Client.aspis_core.field.M31.ONE,
    diff, ne_eq, not_false_eq_true, not_true_eq_false, decide_true, decide_false,
    Bool.false_eq_true, ite_false, pair, bind_ok, uncurry, equal, localRun, upper, ite_self]
  exact final

theorem writeOutputTrackedNK {sel : U32} {x : InputNK} {a dom : U32} {o : Output} {cm : Words}
    (h : OutputOpeningNK x a o dom cm) (t : CTrace) (k : Usize) (d : Words)
    (g : Tracked sel t) (room : k.val + 1 < 57) (ca : a.val < P24) (cv : o.value.val < P24)
    (cc : Forest.clean cm) (cd : DigestCanonical d)
    (ed : digest24OfArray d = squeeze (nf x.nullifier_key x.salt) dom.val) :
    ∃ inp u, note_input_24 o.owner_key d o.value a = .ok inp ∧
      write_sponge_24 t k AspisV2Client.aspis_statement.spend.DOMAIN_NOTE inp.to_slice = .ok (cm, u) ∧
      Tracked sel u := by
  obtain ⟨inp, y, u, hi, hw, gu, cy, ey⟩ := Auxiliary.writeNote t k o.owner_key d o.value a g room h.key cd cv ca
  exact ⟨inp, u, hi, by rw [hw, sameWords cy (cleanPublic cc) (ey.trans (h.commitment d cd ed))], gu⟩

theorem stampStableNK (w : CTrace) (x : InputNK) (g : Good w) (bit : x.pair_leaf.second_occupied.val < P24) :
    ∃ u, write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      Good u ∧ Stable w.state u.state := by
  obtain ⟨_, _, hv, mv, fit, r⟩ := save w.state 0#usize 1017#usize _ g.1 (by decide) (by decide) bit
  have ok : (core.convert.num.FromU32Bool.from x.selected_second).val < P24 := by
    cases x.selected_second <;> with_unfolding_all decide
  obtain ⟨_, _, hw, mw, fit', s⟩ := save _ 1#usize 1017#usize _ fit (by decide) (by decide) ok
  simp only [write_input_occupancy_24, hv, mv, bind_ok, uncurry, occupancyRow, lift, hw, mw]
  refine ⟨_, rfl, ⟨fit', g.2⟩, ?_⟩
  intro i j hj
  unfold Safe at hj
  have ne : (1017#usize).val ≠ j := by change 1017 ≠ j; omega
  exact (s.2 i j (.inr ne)).trans (r.2 i j (.inr ne))

theorem finishAuxNK (x : InputNK) (y z f : U32) (s : Snapshot) (t : CTrace)
    (l r : Words) (b : Bool) (g : Tracked (slotNK x) t) (cl : DigestCanonical l) (cr : DigestCanonical r)
    (amt : Amounts x.value y z f) (bit : x.pair_leaf.second_occupied.val < P24) (hs : Live s) :
    ∃ pair v w u after out,
      write_pair_leaf_24 t 33#usize l r b = .ok (pair, v) ∧
      write_value_aux_24 v (Array.make 3#usize [x.value, y, z]) = .ok w ∧
      write_input_occupancy_24 w x.pair_leaf.second_occupied x.selected_second = .ok u ∧
      build_late_append_24 u s pair = .ok (.Ok after, out) ∧
      Written (slotNK x) out.state (Array.make 3#usize [x.value, y, z]) 3 ∧
      Value.layout x.value y z 30 out.state := by
  obtain ⟨pair, v, hv, gv, c, _⟩ := Auxiliary.leaf t 33#usize l r b g (by decide)
    (cleanOfCanonical _ cl) (cleanOfCanonical _ cr)
  obtain ⟨w, hw, gw, r, lay⟩ := Auxiliary.writeHeader v _ _ _ _ gv amt
  obtain ⟨u, hu, gu, q⟩ := stampStableNK w x gw bit
  obtain ⟨after, out, ho, ⟨_, frame⟩, _⟩ := Framed.late (before := u) s hs u pair
    ⟨⟨gu.1, fun _ _ _ => rfl⟩, gu.2⟩ c
  obtain ⟨u', hu', _, h'⟩ := stampNK w x gw bit y z lay
  cases Result.ok_injective (hu.symm.trans hu')
  exact ⟨pair, v, w, u, after, out, hv, hw, hu, ho,
    stableWritten (fun i j h => (frame i j h.1).trans (q i j h)) r,
    Value.transport (fun i j h _ => frame i j (by omega)) h'⟩

theorem transferAuxNK (p : PrivateTransferPublic24) (x : InputNK) (r c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : SendNK p x r c s) :
    ∃ t st, AspisV2ClientPin8.f5w24_prover.client_wallet.transfer p x r c s l n = .ok (.Ok (t, st)) ∧
      Written (slotNK x) t.state (Array.make 3#usize [x.value, r.value, c.value]) 3 ∧
      Value.layout x.value r.value c.value 30 t.state := by
  obtain ⟨nz, bx, ny, by', bz, bf⟩ := h.amounts.bounds
  obtain ⟨j, add, fee⟩ := h.amounts.add
  have pub := transferValid p h.fields bf h.recipient
  obtain ⟨cx, cy, cz, _⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t₀, h₀, g₀⟩ := Auxiliary.init
  obtain ⟨state, t₁, h₁, g₁, cs, es⟩ := commonTrackedNK x _ _ _ h.opening t₀ g₀ cx ca
    (cleanPublic h.fields.nullifierBound)
  obtain ⟨_, _, v, d, setD, writeD, getD, gv, cd, ed⟩ := Auxiliary.salt t₁ 29#usize state DOMAIN_CHANGE_SALT
    g₁ (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at ed
  obtain ⟨_, _, w, e, setE, writeE, getE, gw, ce, ee⟩ := Auxiliary.salt v 32#usize state DOMAIN_RECIPIENT_SALT
    gv (by decide) cs (by unfold DOMAIN_RECIPIENT_SALT; decide)
  rw [es] at ee
  obtain ⟨_, m, inR, writeR, gm⟩ := writeOutputTrackedNK h.payment w 27#usize e gw (by decide)
    ca cy h.recipient ce ee
  obtain ⟨_, u, inC, writeC, gu⟩ := writeOutputTrackedNK h.change m 30#usize d gm (by decide)
    ca cz h.fields.changeBound cd ed
  have change := cleanPublic h.fields.changeBound
  have recipient := cleanPublic h.recipient
  obtain ⟨_, _, _, _, _, out, pair, values, occupy, append, g⟩ := finishAuxNK x _ _ _ s u _ _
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

theorem withdrawalAuxNK (p : WithdrawalPublic24) (x : InputNK) (c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : WithdrawNK p x c s) :
    ∃ t st, AspisV2ClientPin8.f5w24_prover.client_wallet.withdrawal p x c s l n = .ok (.Ok (t, st)) ∧
      Written (slotNK x) t.state (Array.make 3#usize [x.value, p.amount, c.value]) 3 ∧
      Value.layout x.value p.amount c.value 30 t.state := by
  obtain ⟨nz, bx, ny, by', bz, bf⟩ := h.amounts.bounds
  obtain ⟨j, add, fee⟩ := h.amounts.add
  have pub := withdrawalValid p h.fields bf ny by' h.destination
  obtain ⟨cx, cy, cz, _⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t₀, h₀, g₀⟩ := Auxiliary.init
  obtain ⟨state, t₁, h₁, g₁, cs, es⟩ := commonTrackedNK x _ _ _ h.opening t₀ g₀ cx ca
    (cleanPublic h.fields.nullifierBound)
  obtain ⟨_, t₂, h₂, g₂⟩ := Auxiliary.padding t₁ 27#usize g₁ (by decide)
  obtain ⟨_, t₃, h₃, g₃⟩ := Auxiliary.padding t₂ 28#usize g₂ (by decide)
  obtain ⟨_, _, v, d, setD, writeD, getD, gv, cd, ed⟩ := Auxiliary.salt t₃ 29#usize state DOMAIN_CHANGE_SALT
    g₃ (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at ed
  obtain ⟨_, u, inC, writeC, gu⟩ := writeOutputTrackedNK h.change v 30#usize d gv (by decide)
    ca cz h.fields.changeBound cd ed
  have change := cleanPublic h.fields.changeBound
  obtain ⟨_, w, h₄, gw⟩ := Auxiliary.padding u 32#usize gu (by decide)
  have empty : DigestCanonical (Array.repeat 10#usize AspisV2Client.aspis_core.field.M31.ZERO) := by
    intro i
    simp only [Array.repeat, Array.from_val, List.getElem_replicate, AspisV2Client.aspis_core.field.M31.ZERO]
    decide
  unfold zeroState zeroRate at h₂ h₃ h₄
  obtain ⟨_, _, _, _, _, out, pair, values, occupy, append, g⟩ := finishAuxNK x _ _ _ s w _ _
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

def paidNK : ArgsNK → U32
  | .send _ _ r _ _ _ _ => r.value
  | .withdraw p _ _ _ _ _ => p.amount

def amountsNK (a : ArgsNK) (z : U32) := Array.make 3#usize [(witnessInputNK a).value, paidNK a, z]

attribute [local irreducible] actual madeNK matrix lanesNK edgeNK edgesNK enabledNK

theorem scheduleNK (a : ArgsNK) (h : ValidInputNK a) :
    ∃ z, Amounts (witnessInputNK a).value (paidNK a) z (fee (fieldsNK a).payment) ∧
      Written (slotNK (witnessInputNK a)) (madeNK a h).state (amountsNK a z) 3 ∧
      Value.layout (witnessInputNK a).value (paidNK a) z 30 (madeNK a h).state := by
  have run := (builtNK a h).1
  cases a with
  | send p x r c s l n =>
    change SendNK p x r c s at h
    obtain ⟨t, _, ok, g⟩ := transferAuxNK p x r c s l n h
    have eq := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))
    exact ⟨_, h.amounts, by rw [show madeNK (.send p x r c s l n) h = t from eq]; exact g⟩
  | withdraw p x c s l n =>
    change WithdrawNK p x c s at h
    obtain ⟨t, _, ok, g⟩ := withdrawalAuxNK p x c s l n h
    have eq := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ok)))
    exact ⟨_, h.amounts, by rw [show madeNK (.withdraw p x c s l n) h = t from eq]; exact g⟩

theorem amountAtNK (a : ArgsNK) (h : ValidInputNK a) (D : Geometry M F G)
    (r : Nat) (hr : r = 1008 ∨ r = 1010 ∨ r = 1012) (k : Nat) :
    Payment.amount (cell (matrix D (madeNK a h)) r) (cell (matrix D (madeNK a h)) (r + 1))
      (cell (matrix D (madeNK a h)) (r ^^^ 12)) k = 0 := by
  obtain ⟨z, amt, w, _⟩ := scheduleNK a h
  let i := (r - 1008) / 2
  have hi : i < 3 := by unfold i; omega
  have p := w.2 i hi
  rw [ite_eq_left hi] at p
  have len : i < (amountsNK a z).val.length := by rw [Array.property]; exact hi
  have mem := List.getElem_mem len
  have small : ∀ x ∈ (amountsNK a z).val, x.val < 2 ^ 30 := by
    obtain ⟨_, l, e⟩ := amt
    simp only [amountsNK, Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) <;> omega
  rw [show r = base i by unfold base i; omega]
  exact amountEquation D _ i hi _ (small _ mem) (p _ (List.getElem?_eq_getElem len)) k

theorem withdrawalAtNK (a : ArgsNK) (h : ValidInputNK a) (D : Geometry M F G) (p : Wire.PublicPayment)
    (fields : fieldsNK a = inputs p) (wd : p.data.transfer = false) :
    cell (matrix D (madeNK a h)) 1010 10 = algebraMap M F p.data.amount := by
  have e : (publicValue (fieldsNK a).payment).map UScalar.val = some p.data.amount.val := by
    rw [fields]
    simp only [inputs, unstatement, Builder.pub, Builder.variant, wd, Bool.false_eq_true, ite_false]
    rfl
  have v : (paidNK a).val = p.data.amount.val := by
    cases a
    · cases e
    exact Option.some.inj e
  obtain ⟨z, _, w, _⟩ := scheduleNK a h
  have q := w.2 1 (by decide)
  rw [ite_eq_left (by decide)] at q
  have word := (q (paidNK a) rfl).2.1
  change read _ 10 1010 = _ at word
  rw [readCell D _ _ _ (by decide) (by decide) _ word, v]
  exact (map_natCast (algebraMap M F) _).symm.trans
    (congrArg (algebraMap M F) (ZMod.natCast_zmod_val _))

def BlocksNK (s : Statement) (D : Geometry M F G) (t : CTrace) :=
  ∀ i : Row, ∀ j : Fin 31, (number i).val < 912 → pending s (number i).val j.val →
    lanesNK s (matrix D t) i j = 0

theorem familiesNK (a : ArgsNK) (h : ValidInputNK a) (p : Wire.PublicPayment)
    (fields : fieldsNK a = inputs p) (D : Geometry M F G)
    (blocks : BlocksNK p.data.toStatement D (madeNK a h)) :
    FamiliesNK p.data.toStatement D (madeNK a h) := by
  intro i j pend
  by_cases low : (number i).val < 912
  · exact blocks _ _ low pend
  let r := (number i).val
  change ¬r < 912 at low
  change pending _ r _ at pend
  unfold pending at pend
  have ge : ¬r / 16 < 57 := by omega
  have high : ¬j.val < 7 := by intro lt; rw [ite_eq_left lt] at pend; exact ge pend.1
  rw [ite_eq_right high, ite_eq_right ge] at pend
  unfold lanesNK
  dsimp only
  rw [ite_eq_right high]
  unfold pack
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  unfold paymentNK
  rw [show (number i).val = r from rfl]
  split at pend
  · have j1 : 24 ≤ 4 * (j.val - 7) + k.val := by omega
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    obtain ⟨_, _, w, _⟩ := scheduleNK a h
    have eq : r = 913 + 4 * ((r - 913) / 4) := by omega
    have route := w.1.2 ((r - 913) / 4) (by omega)
    rw [← eq] at route
    exact pathEquation D _ _ (by omega) route _
  obtain ⟨src, range⟩ := pend
  rcases range with range | ⟨q, m, wd⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left src]
    exact amountAtNK a h D r src _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  split
  · unfold digests; dsimp only; split_ifs <;> first | omega | rfl
  unfold scalar
  split
  · exact ite_eq_right (by omega)
  rw [ite_eq_right (by omega), ite_eq_left ⟨wd, m⟩, m, withdrawalAtNK a h D p fields wd, sub_self]

def BlockLinksNK (s : Statement) (t : CTrace) :=
  ∀ i : LinkNK, (i.val < 11 ∨ i.val = 15 ∨ 16 < i.val) → enabledNK s i = true →
    let e := edgeNK i
    ∀ k < e.src.width, actual t (Fin.ofNat 27 (e.src.start + k)) (Fin.ofNat 1024 e.src.r) =
      actual t (Fin.ofNat 27 (e.dst.start + k)) (Fin.ofNat 1024 e.dst.r)

theorem copiedAmountsNK (a : ArgsNK) (h : ValidInputNK a) (n : Nat) (lt : n < 3) :
    let e := valueLink n
    ∀ k < e.src.width, actual (madeNK a h) (Fin.ofNat 27 (e.src.start + k)) (Fin.ofNat 1024 e.src.r) =
      actual (madeNK a h) (Fin.ofNat 27 (e.dst.start + k)) (Fin.ofNat 1024 e.dst.r) := by
  obtain ⟨z, _, w, ⟨inVal, outVal, _, _, change⟩, _⟩ := scheduleNK a h
  have p := w.2 n lt
  rw [ite_eq_left lt] at p
  have len : n < (amountsNK a z).val.length := by rw [Array.property]; exact lt
  let x := (amountsNK a z).val[n]
  have src := (p x (List.getElem?_eq_getElem len)).2.1
  have dst : read (madeNK a h).state (if n = 0 then 0 else 1) (1014 + n / 2) = some x := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact inVal
    · exact outVal
    exact change
  dsimp only [valueLink]
  intro k hk
  rw [show k = 0 by omega, Nat.add_zero, Nat.add_zero,
    stored _ _ _ (by decide) (by unfold base; omega) _ src,
    stored _ _ _ (by split <;> decide) (by omega) _ dst]

theorem linksNK (s : Statement) (a : ArgsNK) (h : ValidInputNK a)
    (blocks : BlockLinksNK s (madeNK a h)) : OtherCopiesNK s (madeNK a h) := by
  intro i skip enabled
  by_cases rem : i.val < 11 ∨ i.val = 15 ∨ 16 < i.val
  · exact blocks _ rem enabled
  by_cases slotEdge : i.val = 16
  · have eq : i = ⟨16, by decide⟩ := Fin.ext slotEdge
    subst i
    have edge : edgeNK ⟨16, by decide⟩ = ⟨0, 0, ⟨913, 0, 0, 1⟩, ⟨1017, 1, 1, 1⟩⟩ := by
      rw [edgeNK_lt ⟨16, by decide⟩]; rfl
    rw [edge]
    dsimp only
    intro k hk
    obtain ⟨_, _, w, _⟩ := scheduleNK a h
    have flag := (builtNK a h).2.2.2.selected
    have eq : slotNK (witnessInputNK a) = (if (witnessInputNK a).selected_second then 1#u32 else 0#u32) := by
      unfold slotNK; cases (witnessInputNK a).selected_second <;> rfl
    rw [show k = 0 by omega, stored _ _ _ (by decide) (by decide) _ w.1.1,
      stored _ _ _ (by decide) (by decide) _ flag, eq]
  let n := i.val - 11
  have lt : n < 3 := by unfold n; omega
  have eq : i = ⟨11 + n, by omega⟩ := Fin.ext (show i.val = 11 + n by unfold n; omega)
  have hval : edgeNK ⟨11 + n, by omega⟩ = valueLink n := by
    rw [edgeNK_lt ⟨11 + n, by omega⟩]
    have e2 : (⟨11 + n, by omega⟩ : Fin 138) = Fin.ofNat 138 (11 + n) := by
      apply Fin.ext; simp [Fin.ofNat]; omega
    rw [e2]
    exact valueEdges n lt
  rw [eq, hval]
  exact copiedAmountsNK a h n lt

#print axioms familiesNK
#print axioms copiedAmountsNK
#print axioms linksNK
end V2.ClientProof.Construction.Auxiliary.NK
