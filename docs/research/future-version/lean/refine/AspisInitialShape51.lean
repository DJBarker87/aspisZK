import AspisVaultInitialLive13
import AspisFrozenVault48

/-! Round 51, part 1. The initial vault image has the legacy non-native shape, and every image with the same
custody configuration bytes has it too.

`initial_shape51` is read off the pinned parser `vault.parse_legacy_token_account_v1` in the accepted case: the image
width is `LEGACY_SPL_TOKEN_ACCOUNT_BYTES` (165) and the is_native option tag bytes (offsets 109 to 112) are zero,
because the parser decodes the tag as a little-endian `u32`, takes the `none` branch only for tag 0, and `Clean`
says the decoded option is `none`. `shape_of_custody51` transports this to any image whose
`custodyConfigurationBytes` equal the initial image's: owner, width and tag bytes are all inside that projection. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix48

theorem fromLEBytes_zero51 (l : List Byte) (h : BitVec.fromLEBytes l = 0#(8 * l.length)) :
    ∀ b ∈ l, b = 0#8 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [BitVec.fromLEBytes.eq_2, BitVec.or_eq_zero_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hw : 2 ^ (8 * (b :: l).length) = 2 ^ (8 * l.length) * 256 := by
      have e : 8 * (b :: l).length = 8 * l.length + 8 := by simp only [List.length_cons]; omega
      rw [e, Nat.pow_add]
    have hf : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length) := (BitVec.fromLEBytes l).isLt
    have hP : 0 < 2 ^ (8 * l.length) := Nat.two_pow_pos _
    have hb : b = 0#8 := by
      have t := congrArg BitVec.toNat h1
      rw [BitVec.toNat_setWidth, hw] at t
      have hb8 : b.toNat < 256 := b.isLt
      have : b.toNat < 2 ^ (8 * l.length) * 256 := by nlinarith
      rw [Nat.mod_eq_of_lt this] at t
      apply BitVec.eq_of_toNat_eq
      simpa using t
    have hz : BitVec.fromLEBytes l = 0#(8 * l.length) := by
      have t := congrArg BitVec.toNat h2
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hw] at t
      have e1 : (BitVec.fromLEBytes l).toNat % (2 ^ (8 * l.length) * 256) = (BitVec.fromLEBytes l).toNat :=
        Nat.mod_eq_of_lt (by nlinarith)
      rw [e1, Nat.shiftLeft_eq] at t
      have e2 : (BitVec.fromLEBytes l).toNat * 2 ^ 8 < 2 ^ (8 * l.length) * 256 := by
        have : (BitVec.fromLEBytes l).toNat * 2 ^ 8 = (BitVec.fromLEBytes l).toNat * 256 := by norm_num
        rw [this]; nlinarith
      rw [Nat.mod_eq_of_lt e2] at t
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      simp at t
      exact t
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact ih hz x hx

theorem result_of_spec51 {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

theorem coption_u64_none_tag51 (bytes : Slice U8) (h : vault.parse_coption_u64 bytes = .ok (.Ok none)) :
    bytes.val.take 4 = List.replicate 4 (0#u8) := by
  unfold vault.parse_coption_u64 at h
  accepted_steps h
  rename_i h3 hc s hs h2 r hr h1 a hbr h0 bv hbv
  clear h3 h2 h1 h0
  have hlen : bytes.val.length = 12 := by simpa using hc
  simp only [lift] at hbv
  have hsv : s.val = bytes.val.take 4 := by
    obtain ⟨s', hs', hsv', _⟩ := result_of_spec51 _ _
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec {«end» := 4#usize} bytes
        (by simp [Slice.length, hlen]))
    change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes {«end» := 4#usize} = .ok s' at hs'
    rw [hs] at hs'
    have : s = s' := Result.ok_injective hs'
    subst this
    simpa [List.slice] using hsv'
  have hs4 : s.val.length = 4 := by rw [hsv]; simp [hlen]
  obtain ⟨res, hres, hpost⟩ := result_of_spec51 _ _
    (core.array.TryFromArrayCopySlice.try_from.step 4#usize core.marker.CopyU8 s)
  unfold vault.token_array at hr
  rw [hres] at hr
  cases res with
  | Err e =>
    exfalso
    exact hpost (by simpa [Slice.length] using hs4)
  | Ok a' =>
    simp [core.result.Result.map_err] at hr
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hbr
    subst hbr
    have hav : a'.val = bytes.val.take 4 := hpost.1.trans hsv
    split at h
    · rename_i i1 heq
      have hle : core.num.U32.from_le_bytes a' = bv#uscalar := Result.ok_injective hbv
      have hz : (core.num.U32.from_le_bytes a').bv = 0#32 := by
        rw [hle, heq]
      have hz2 : BitVec.fromLEBytes (a'.val.map U8.bv) = 0#(8 * (a'.val.map U8.bv).length) := by
        have hz' : BitVec.cast (by simp) (BitVec.fromLEBytes (a'.val.map U8.bv)) = (0#32) := hz
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat hz'
        rw [BitVec.toNat_cast] at this
        rw [this]
        simp
      have hall := fromLEBytes_zero51 _ hz2
      have hlen4 : a'.val.length = 4 := by simp
      rw [← hav]
      rw [List.eq_replicate_iff]
      refine ⟨by simpa using hlen4, ?_⟩
      intro b hb
      have := hall b.bv (List.mem_map_of_mem hb)
      apply U8.bv_eq_imp_eq
      simpa using this
    · exfalso
      accepted_steps h
    · exfalso
      accepted_steps h

theorem initial_shape51 (token mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (h : Initial11 token mint pda initial) :
    initial.copied_data.deref.val.length = 165 ∧
    (initial.copied_data.deref.val.drop 109).take 4 = List.replicate 4 (0#u8) := by
  obtain ⟨_,_,parsed,parse,_,_,clean⟩ := h
  unfold vault.parse_legacy_token_account_v1 at parse
  accepted_steps parse
  have hlen : ¬ (initial.copied_data.deref.len != vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES) = true := by assumption
  obtain ⟨s1, r1, a1, hs1, hco, hbr, hn⟩ : ∃ (s1 : Slice U8) (r1 : core.result.Result (Option U64) solana_program_error.ProgramError) (a1 : Option U64),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) initial.copied_data.deref
        { start := vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET, «end» := vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET } = .ok s1 ∧
      vault.parse_coption_u64 s1 = .ok r1 ∧
      core.result.Result.Insts.CoreOpsTry.branch r1 = .ok (core.ops.control_flow.ControlFlow.Continue a1) ∧
      parsed.is_native = core.option.Option.is_some a1 :=
    ⟨_, _, _, by assumption, by assumption, by assumption,
      by have e := Result.ok_injective parse; injection e with e2; subst e2; rfl⟩
  have hlen165 : initial.copied_data.deref.val.length = 165 := by
    have h1 : initial.copied_data.deref.val.length = ↑vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES := by simpa using hlen
    simpa [vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES] using h1
  have hnone : a1 = none := by
    have := clean.2.2.2
    rw [this] at hn
    cases a1 <;> simp [core.option.Option.is_some] at hn ⊢
  have hr1 : r1 = core.result.Result.Ok none := by
    cases r1 with
    | Ok x => simp [core.result.Result.Insts.CoreOpsTry.branch] at hbr; rw [hbr, hnone]
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at hbr
  rw [hr1] at hco
  have tag := coption_u64_none_tag51 s1 hco
  obtain ⟨s', hs', hsv', _⟩ := result_of_spec51 _ _
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      {start := vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET, «end» := vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET}
      initial.copied_data.deref
      (by simp [vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET, vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET, UScalar.le_equiv])
      (by simp [vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET, UScalar.le_equiv, Slice.length, hlen165]))
  change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) initial.copied_data.deref
    {start := vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET, «end» := vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET} = .ok s' at hs'
  rw [hs1] at hs'
  have : s1 = s' := Result.ok_injective hs'
  subst this
  refine ⟨hlen165, ?_⟩
  simp [List.slice, vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET, vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET] at hsv'
  rw [hsv', List.take_take] at tag
  simpa using tag

theorem shape_of_custody51 (token : solana_pubkey.Pubkey) (initial a : account_write.AccountCopyV1)
    (owner : initial.copied_owner = token)
    (width : initial.copied_data.deref.val.length = 165)
    (tag : (initial.copied_data.deref.val.drop 109).take 4 = List.replicate 4 (0#u8))
    (h : custodyConfigurationBytes a = custodyConfigurationBytes initial) :
    NonNativeShape48 token a := by
  unfold custodyConfigurationBytes at h
  obtain ⟨ho, hd⟩ := Prod.mk.inj h
  have hl := congrArg List.length hd
  simp only [List.length_append, List.length_take, List.length_drop, width] at hl
  have hL : a.copied_data.deref.val.length = 165 := by omega
  have eq := List.append_inj hd (by simp [List.length_take, List.length_drop, hL, width])
  refine ⟨ho.trans owner, hL, ?_⟩
  rw [eq.2]; exact tag

theorem shape_of_inv51 (token mint pda : solana_pubkey.Pubkey) (initial a : account_write.AccountCopyV1)
    (init : Initial11 token mint pda initial)
    (h : custodyConfigurationBytes a = custodyConfigurationBytes initial) :
    NonNativeShape48 token a :=
  shape_of_custody51 token initial a init.1 (initial_shape51 token mint pda initial init).1
    (initial_shape51 token mint pda initial init).2 h

#print axioms fromLEBytes_zero51
#print axioms coption_u64_none_tag51
#print axioms initial_shape51
#print axioms shape_of_custody51
#print axioms shape_of_inv51
end AspisRefine.BorrowFix51
end
