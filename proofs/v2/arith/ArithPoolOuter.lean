import Outer15
noncomputable section
namespace V2.Coupling.Fifteen.Pool.Arith
open Aeneas Aeneas.Std Sound.RO Sound.RO.Exchange Refine Settlement History
open Funds2.RuntimeRows24 Funds3.WholeDispatch24 Funds4.NativePoolHandlers24
open Funds5 Funds5P Funds5P.Pin5VerifierCpi Funds10
open AspisV2Pool pair_forest_w24
open V2.Coupling.Fifteen.Pool
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : Std.bind m f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b :=
  V2.Prover8.Term.bind_result h

private theorem branch_eq {α ε : Type}
    {r : core.result.Result α ε}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = Result.ok cf) :
    (∃ a, r = .Ok a ∧ cf = .Continue a) ∨
    (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok a => left; exact ⟨a, rfl, (Result.ok_injective h).symm⟩
  | Err e => right; exact ⟨e, rfl, (Result.ok_injective h).symm⟩

private theorem from_residual_ne_ok {β γ ε : Type}
    (inst : core.convert.From γ ε) (e : ε) (b : β) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      β inst (core.result.Result.Err (T := Never) e) ≠ Result.ok (core.result.Result.Ok b) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h2⟩ := bind_ok_inv h
  cases Result.ok_injective h2

private theorem from_residual_pair_ne_ok {β γ ε δ : Type}
    (inst : core.convert.From γ ε) (e : ε) (b : β) (s d : δ) :
    (do
      let res ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        β inst (core.result.Result.Err (T := Never) e)
      Result.ok (res, s)) ≠ Result.ok (core.result.Result.Ok b, d) := by
  intro h
  obtain ⟨res, h1, h2⟩ := bind_ok_inv h
  have hok : res = .Ok b := (Prod.mk.inj (Result.ok_injective h2)).1
  subst hok
  exact from_residual_ne_ok inst e b h1

private theorem map_err_ok_inv {α β γ F : Type}
    {inst : core.ops.function.FnOnce F β γ} {f : F}
    {r : core.result.Result α β} {a : α}
    (h : core.result.Result.map_err inst r f = .ok (.Ok a)) :
    r = .Ok a := by
  cases r with
  | Ok x =>
    unfold core.result.Result.map_err at h
    exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj (Result.ok_injective h))
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h2⟩ := bind_ok_inv h
    cases Result.ok_injective h2

private theorem array_ne_false_eq {n : Usize} {a b : Array U8 n}
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) :
    a = b := by
  unfold core.array.equality.PartialEqArray.ne at h
  obtain ⟨eqb, heq, hnot⟩ := bind_ok_inv h
  cases eqb with
  | false => cases Result.ok_injective hnot
  | true =>
    unfold core.array.equality.PartialEqArray.eq at heq
    rw [ite_eq_left (by simp [a.property, b.property])] at heq
    have hzip : ∀ (l1 l2 : List U8), l1.length = l2.length →
        List.allM (fun p : U8 × U8 => do
          let b ← liftFun2 core.cmp.impls.PartialEqU8.ne p.1 p.2
          Result.ok (decide (¬ b = true))) (List.zip l1 l2) = .ok true → l1 = l2 := by
      intro l1; induction l1 with
      | nil =>
        intro l2 hl _; cases l2 with
        | nil => rfl
        | cons _ _ => simp at hl
      | cons x xs ih =>
        intro l2 hl hm; cases l2 with
        | nil => simp at hl
        | cons y ys =>
          simp only [List.zip_cons_cons, List.allM_cons] at hm
          obtain ⟨b0, hb0, hrest⟩ := bind_ok_inv hm
          cases b0 with
          | false => cases Result.ok_injective hrest
          | true =>
            have hxy : x = y := by
              obtain ⟨b1, hb1, hb2⟩ := bind_ok_inv hb0
              have hb1' : b1 = decide (x ≠ y) := Result.ok_injective hb1.symm
              subst hb1'
              have hb2' := Result.ok_injective hb2
              by_contra hne
              simp [hne] at hb2'
            subst hxy
            simp only [ite_true] at hrest
            exact congrArg (List.cons x) (ih ys (by simpa using hl) hrest)
    exact Aeneas.Std.Array.ext a b (hzip a.val b.val (by rw [a.property, b.property]) heq)

/-- Unfold an accepting delivery-carrier validation to recover the exact sysvar
slice and program-id bytes passed to `check_delivery_carrier_bytes_v1`. -/
theorem validate_delivery_carrier_ok
    (pid : solana_pubkey.Pubkey) (sysvar : AspisV2Pool.solana_account_info.AccountInfo)
    (wd : Bool) (digest : Block)
    (h : validate_delivery_carrier_w24 pid sysvar wd digest = .ok (.Ok ())) :
    ∃ ref back data pidBytes a,
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data sysvar = .ok (.Ok ref, back) ∧
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok data ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes pid = .ok pidBytes ∧
      pair_forest.check_delivery_carrier_bytes_v1 data pidBytes wd digest = .ok (.Ok ()) ∧
      inspect15 data pidBytes wd digest = .ok (.Ok a) ∧
      check15 digest a = .ok (.Ok ()) := by
  unfold validate_delivery_carrier_w24 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b with
  | true =>
    obtain ⟨_, _, h2⟩ := bind_ok_inv h; cases Result.ok_injective h2
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · obtain ⟨_, _, h2⟩ := bind_ok_inv h; cases Result.ok_injective h2
    split at h
    · obtain ⟨_, _, h2⟩ := bind_ok_inv h; cases Result.ok_injective h2
    obtain ⟨⟨r, back⟩, hbor, h⟩ := bind_ok_inv h
    cases r with
    | Err _ => cases Result.ok_injective h
    | Ok ref =>
      obtain ⟨data, hderef, h⟩ := bind_ok_inv h
      obtain ⟨pidBytes, hpid, hchk⟩ := bind_ok_inv h
      obtain ⟨a, hi, hc⟩ := delivery data pidBytes wd digest hchk
      exact ⟨ref, back, data, pidBytes, a, hbor, hderef, hpid, hchk, hi, hc⟩

/-- Unfold an accepting `prepare_marker_account_24` call to recover the actual
master-key slice passed to `pool_v1_pair_forest_marker_seed_24`. -/
theorem prepare_marker_ok {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (rt rt' : R) (pid : solana_pubkey.Pubkey)
    (master : AspisV2Pool.solana_account_info.AccountInfo) (mint : Block) (bump : U8)
    (nf : Array U8 40#usize) (payer marker sys : AspisV2Pool.solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (len : Option Usize)
    (h : prepare_marker_account_24 inst rt pid master mint bump nf payer marker sys rent =
      .ok (.Ok len, rt')) :
    ∃ u,
      AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok u := by
  unfold prepare_marker_account_24 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
  rcases branch_eq hcf with ⟨val, hval, rfl⟩ | ⟨e, _, rfl⟩
  · rw [hval] at hr
    unfold pool_v1_pair_forest_nullifier_marker_24_address at hr
    obtain ⟨_, _, hr⟩ := bind_ok_inv hr
    obtain ⟨r1, _, hr⟩ := bind_ok_inv hr
    obtain ⟨cf1, hcf1, hr⟩ := bind_ok_inv hr
    rcases branch_eq hcf1 with ⟨_, _, rfl⟩ | ⟨e1, _, rfl⟩
    · obtain ⟨_, hseed, _⟩ := bind_ok_inv hr
      unfold pool_v1_pair_forest_marker_seed_24 at hseed
      obtain ⟨_, _, hseed⟩ := bind_ok_inv hseed
      obtain ⟨u, hu, _⟩ := bind_ok_inv hseed
      exact ⟨u, hu⟩
    · exact absurd hr (from_residual_ne_ok _ e1 _)
  · exact absurd h (from_residual_pair_ne_ok _ e _ _ _)

/-- Unfold an accepting `verify_return_data_w24` call to identify the exact
pool binding arguments and equality with the decoded `binding_hash`. -/
theorem verify_return_data_ok
    (req : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (masterKey : solana_pubkey.Pubkey)
    (lane : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
    (ret : Slice U8) (laneBytes : Array U8 928#usize)
    (root : Array AspisV2Pool.aspis_core.field.M31 10#usize) (idx : U64)
    (h : verify_return_data_w24 req masterKey lane ret = .ok (.Ok (laneBytes, root, idx))) :
    ∃ res payPool domPool expectedBinding,
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode ret = .ok (.Ok res) ∧
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode req.payment = .ok (.Ok payPool) ∧
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain req.payment = .ok domPool ∧
      binding_24 req.verifier_profile req.verifier_release req.pool domPool req.output_lane
        req.checkpoint_sequence lane.tree.next_leaf_index (Array.to_slice payPool) = .ok expectedBinding ∧
      res.binding_hash = expectedBinding := by
  unfold verify_return_data_w24 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
  obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv h
  rcases branch_eq hcf1 with ⟨res, hres, rfl⟩ | ⟨e1, _, rfl⟩
  · rw [hres] at hr1
    have hdec := hr.trans (congrArg Result.ok (map_err_ok_inv hr1))
    obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
    obtain ⟨r3, hr3, h⟩ := bind_ok_inv h
    obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv h
    rcases branch_eq hcf2 with ⟨payPool, hpay, rfl⟩ | ⟨e2, _, rfl⟩
    · rw [hpay] at hr3
      have henc := hr2.trans (congrArg Result.ok (map_err_ok_inv hr3))
      obtain ⟨domPool, hdom, h⟩ := bind_ok_inv h
      obtain ⟨s, hs, h⟩ := bind_ok_inv h
      have hs_eq : s = Array.to_slice payPool := (Result.ok_injective hs).symm
      subst hs_eq
      obtain ⟨exp, hexp, h⟩ := bind_ok_inv h
      obtain ⟨b, hb, h⟩ := bind_ok_inv h
      cases b with
      | true =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h; cases Result.ok_injective h
      | false =>
        exact ⟨res, payPool, domPool, exp, hdec, henc, hdom, hexp, array_ne_false_eq hb⟩
    · exact absurd h (from_residual_ne_ok _ e2 _)
  · exact absurd h (from_residual_ne_ok _ e1 _)

private theorem usize_add_val {a b c : Usize}
    (h : a + b = Result.ok c)
    (ha : a.val + b.val ≤ UScalar.max UScalarTy.Usize) :
    c.val = a.val + b.val := by
  have hsp := UScalar.add_spec (ty := UScalarTy.Usize) (x := a) (y := b) ha
  rw [h] at hsp
  exact (Aeneas.Std.WP.spec_ok (x := c)).mp hsp

private theorem usize_mul_val {a b c : Usize}
    (h : a * b = Result.ok c)
    (ha : a.val * b.val ≤ UScalar.max UScalarTy.Usize) :
    c.val = a.val * b.val := by
  have hsp := UScalar.mul_spec (ty := UScalarTy.Usize) (x := a) (y := b) ha
  rw [h] at hsp
  exact (Aeneas.Std.WP.spec_ok (x := c)).mp hsp

private theorem usize_max_ge : 1000 ≤ UScalar.max UScalarTy.Usize := by
  have hdef : UScalar.max UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 := by
    simp [UScalar.max, UScalarTy.numBits]
  rw [hdef]
  rcases System.Platform.numBits_eq with hb | hb <;> simp [hb]

private theorem vec_setSlice_val (v : alloc.vec.Vec U8) (i : ℕ) (s : List U8) :
    (alloc.vec.Vec.setSlice! v i s).val = v.val.setSlice! i s := by
  change (Slice.setSlice! v.slice i s).val = v.slice.val.setSlice! i s
  exact Slice.setSlice!_val v.slice i s

private theorem v2_tree_state_bytes_val {n : Usize}
    (h : AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES = .ok n) : n.val = 848 := by
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
    AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES at h
  obtain ⟨i0, hi0, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hm := usize_max_ge
  have h1v : (1#usize).val = 1 := rfl
  have h20v : (20#usize).val = 20 := rfl
  have h40v : (40#usize).val = 40 := rfl
  have h8v : (8#usize).val = 8 := rfl
  have h0 : i0.val = 21 := by have := usize_add_val hi0 (by omega); omega
  have h1 : i1.val = 840 := by
    have := usize_mul_val hi1 (by rw [h40v, h0]; omega)
    rw [h40v, h0] at this; exact this
  have h2 := usize_add_val h (by omega); omega

private theorem v2_terminal_result_bytes_val {n : Usize}
    (h : AspisV2.aspis_statement.pool_v1.f5w24_types.TERMINAL_RESULT_24_BYTES = .ok n) : n.val = 888 := by
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TERMINAL_RESULT_24_BYTES at h
  obtain ⟨i0, hi0, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hm := usize_max_ge
  have h8v : (8#usize).val = 8 := rfl
  have h32v : (32#usize).val = 32 := rfl
  have h0 : i0.val = 40 := by have := usize_add_val hi0 (by omega); omega
  have h1 : i1.val = 848 := v2_tree_state_bytes_val hi1
  have h2 := usize_add_val h (by omega); omega

private theorem pool_tree_state_bytes_val {n : Usize}
    (h : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES = .ok n) : n.val = 848 := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    AspisV2Pool.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES at h
  obtain ⟨i0, hi0, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hm := usize_max_ge
  have h1v : (1#usize).val = 1 := rfl
  have h20v : (20#usize).val = 20 := rfl
  have h40v : (40#usize).val = 40 := rfl
  have h8v : (8#usize).val = 8 := rfl
  have h0 : i0.val = 21 := by have := usize_add_val hi0 (by omega); omega
  have h1 : i1.val = 840 := by
    have := usize_mul_val hi1 (by rw [h40v, h0]; omega)
    rw [h40v, h0] at this; exact this
  have h2 := usize_add_val h (by omega); omega

private theorem pool_terminal_result_bytes_val {n : Usize}
    (h : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_RESULT_24_BYTES = .ok n) : n.val = 888 := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_RESULT_24_BYTES at h
  obtain ⟨i0, hi0, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hm := usize_max_ge
  have h8v : (8#usize).val = 8 := rfl
  have h32v : (32#usize).val = 32 := rfl
  have h0 : i0.val = 40 := by have := usize_add_val hi0 (by omega); omega
  have h1 : i1.val = 848 := pool_tree_state_bytes_val hi1
  have h2 := usize_add_val h (by omega); omega

/-- Unfold an accepting `AspisV2.r1_pool_adapter_w24.encode_result_w24` call to
identify the exact adapter binding arguments and the returned digest slice. -/
theorem encode_result_w24_ok
    (reqVer : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (liveSeq : U64) (payVer : Array U8 316#usize) (afterstate : Slice U8)
    (vec : alloc.vec.Vec U8)
    (h : AspisV2.r1_pool_adapter_w24.encode_result_w24 reqVer liveSeq payVer afterstate = .ok (.Ok vec)) :
    ∃ domVer adapterBinding,
      AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain reqVer.payment = .ok domVer ∧
      AspisV2.r1_pool_adapter_w24.binding_24 reqVer.verifier_profile reqVer.verifier_release
        reqVer.pool domVer reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer =
        .ok adapterBinding ∧
      (vec.val.drop 8).take 32 = adapterBinding.val := by
  unfold AspisV2.r1_pool_adapter_w24.encode_result_w24 at h
  obtain ⟨domVer, hdom, h⟩ := bind_ok_inv h
  obtain ⟨ab, hab, h⟩ := bind_ok_inv h
  obtain ⟨totLen, htot, h⟩ := bind_ok_inv h
  have htot_val : totLen.val = 888 := v2_terminal_result_bytes_val htot
  obtain ⟨out0, hout0, h⟩ := bind_ok_inv h
  have hout0_len : out0.val.length = 888 := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 totLen rfl
    rw [hout0] at hsp
    rw [((Aeneas.Std.WP.spec_ok _).mp hsp).1, List.length_replicate, htot_val]
  obtain ⟨⟨s, back0⟩, hmut0, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have hs1_eq : s1 = Array.to_slice AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_RESULT_24 :=
    (Result.ok_injective hs1).symm
  subst hs1_eq
  obtain ⟨s2, hcp0, h⟩ := bind_ok_inv h
  have hout1_len : (back0 s2).val.length = 888 := by
    have hsp := alloc.vec.Vec.index_mut_Range_spec out0 { start := 0#usize, «end» := 8#usize }
      (by decide) (by change (8#usize).val ≤ out0.val.length; have : (8#usize).val = 8 := rfl; omega)
    rw [hmut0] at hsp
    have ⟨_, hlen_s, hback⟩ := (Aeneas.Std.WP.spec_ok _).mp hsp
    unfold core.slice.Slice.copy_from_slice at hcp0
    split at hcp0
    · cases Result.ok_injective hcp0
      rw [hback, vec_setSlice_val]
      have hmag_l : (Array.to_slice AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_RESULT_24).val.length = 8 := by
        simp [AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_RESULT_24.property]
      have h0v : (0#usize).val = 0 := rfl
      rw [show ({ start := 0#usize, «end» := 8#usize } : core.ops.range.Range Usize).start.val = 0 from rfl,
        List.setSlice!]
      simp [List.length_append, List.length_take, List.length_drop, hout0_len, hmag_l]
    · simp at hcp0
  obtain ⟨⟨s3, back1⟩, hmut1, h⟩ := bind_ok_inv h
  obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
  have hs4_eq : s4 = Array.to_slice ab := (Result.ok_injective hs4).symm
  subst hs4_eq
  obtain ⟨s5, hcp1, h⟩ := bind_ok_inv h
  have hs5 : s5 = Array.to_slice ab := by
    unfold core.slice.Slice.copy_from_slice at hcp1
    split at hcp1
    · exact (Result.ok_injective hcp1).symm
    · simp at hcp1
  subst hs5
  have hout2_spec : (back1 (Array.to_slice ab)).val.length = 888 ∧
      ((back1 (Array.to_slice ab)).val.drop 8).take 32 = ab.val := by
    have hsp := alloc.vec.Vec.index_mut_Range_spec (back0 s2)
      { start := 8#usize, «end» := 40#usize } (by decide)
      (by change (40#usize).val ≤ (back0 s2).val.length; have : (40#usize).val = 40 := rfl; omega)
    rw [hmut1] at hsp
    have ⟨_, _, hback⟩ := (Aeneas.Std.WP.spec_ok _).mp hsp
    rw [hback, vec_setSlice_val]
    rw [show ({ start := 8#usize, «end» := 40#usize } : core.ops.range.Range Usize).start.val = 8 from rfl,
      List.setSlice!]
    have hab_l : (Array.to_slice ab).val.length = 32 := by simp [ab.property]
    have hmin : min (Array.to_slice ab).val.length ((back0 s2).val.length - 8) = 32 := by omega
    rw [hmin]
    constructor
    · simp [List.length_append, List.length_take, List.length_drop, hout1_len, hab_l]
    · have ht8 : ((back0 s2).val.take 8).length = 8 := by rw [List.length_take]; omega
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.take_append_of_le_length (by rw [List.length_take]; omega),
        List.take_take, Nat.min_self, List.take_of_length_le (by omega)]
      simp [Array.to_slice]
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  have hi2_eq : i2 = Usize.wrapping_add 40#usize i1 := (Result.ok_injective hi2).symm
  subst hi2_eq
  obtain ⟨⟨s6, back2⟩, hmut2, h⟩ := bind_ok_inv h
  obtain ⟨s7, hcp2, h⟩ := bind_ok_inv h
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  have hi1_val : i1.val = 848 := v2_tree_state_bytes_val hi1
  have hi2_val : (Usize.wrapping_add 40#usize i1).val = 888 := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi1_val]
    have h40v : (40#usize).val = 40 := rfl
    have hsz : 888 < 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
    rw [h40v]; exact Nat.mod_eq_of_lt hsz
  have hsp2 := alloc.vec.Vec.index_mut_Range_spec (back1 (Array.to_slice ab))
    { start := 40#usize, «end» := Usize.wrapping_add 40#usize i1 }
    (by change (40#usize).val ≤ (Usize.wrapping_add 40#usize i1).val; have : (40#usize).val = 40 := rfl; omega)
    (by change (Usize.wrapping_add 40#usize i1).val ≤ (back1 (Array.to_slice ab)).val.length; omega)
  rw [hmut2] at hsp2
  have ⟨_, _, hback2⟩ := (Aeneas.Std.WP.spec_ok _).mp hsp2
  refine ⟨domVer, ab, hdom, hab, ?_⟩
  rw [hback2, vec_setSlice_val]
  rw [show ({ start := 40#usize, «end» := Usize.wrapping_add 40#usize i1 } : core.ops.range.Range Usize).start.val = 40 from rfl,
    List.setSlice!]
  have ht40 : ((back1 (Array.to_slice ab)).val.take 40).length = 40 := by
    rw [List.length_take]; omega
  rw [List.append_assoc, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop, ht40])]
  rw [List.take_drop, List.take_take, Nat.min_self, ← List.take_drop]
  exact hout2_spec.2

/-- Extract the delivery-carrier check directly from an accepting
`process_pair_forest_terminal_w24` execution. -/
theorem terminal_delivery_ok {p : PK} {a : Slice AI} {ix : Slice U8} {slot : U64}
    {rent : solana_rent.Rent}
    (h : process_pair_forest_terminal_w24 rt p a ix slot rent () = .ok (.Ok (), ())) :
    ∃ n reqBytes req master lane withdrawal, ∃ layout : SpendLayout24, ∃ sysvar delivery,
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        ix { «end» := n } = .ok reqBytes ∧
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytes =
        .ok (.Ok req) ∧
      decode_and_validate_inputs_w24 p a req = .ok (.Ok (master, lane)) ∧
      is_withdrawal_24 req.payment = .ok withdrawal ∧
      Slice.index_usize a layout.sysvar_index = .ok sysvar ∧
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.delivery_digest req.payment =
        .ok delivery ∧
      validate_delivery_carrier_w24 p sysvar withdrawal delivery = .ok (.Ok ()) := by
  unfold process_pair_forest_terminal_w24 at h
  obtain ⟨n, hn, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · cases Result.ok_injective h
  obtain ⟨reqBytes, hrb, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨dec, hdec, h⟩ := bind_ok_inv h
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
  obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv h
  rcases branch_eq hcf1 with ⟨req, hreq1, rfl⟩ | ⟨e1, _, rfl⟩
  · rw [hreq1] at hr1
    have hreq := hdec.trans (congrArg Result.ok (map_err_ok_inv hr1))
    obtain ⟨r2, h2, h⟩ := bind_ok_inv h
    obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv h
    rcases branch_eq hcf2 with ⟨⟨master, lane⟩, h2ok, rfl⟩ | ⟨e2, _, rfl⟩
    · rw [h2ok] at h2
      -- V2-PIN-6: `expiry_slot`, widening cast, and the `PaymentExpired` exit precede the spend layout.
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases Result.ok_injective h
      obtain ⟨wd, hwd, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r3, _, h⟩ := bind_ok_inv h
      obtain ⟨cf3, hcf3, h⟩ := bind_ok_inv h
      rcases branch_eq hcf3 with ⟨_, _, rfl⟩ | ⟨e3, _, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨r4, _, h⟩ := bind_ok_inv h
        obtain ⟨cf4, hcf4, h⟩ := bind_ok_inv h
        rcases branch_eq hcf4 with ⟨layout, _, rfl⟩ | ⟨e4, _, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨sysvar, hsys, h⟩ := bind_ok_inv h
          obtain ⟨r5, _, h⟩ := bind_ok_inv h
          obtain ⟨cf5, hcf5, h⟩ := bind_ok_inv h
          rcases branch_eq hcf5 with ⟨_, _, rfl⟩ | ⟨e5, _, rfl⟩
          · obtain ⟨del, hdel, h⟩ := bind_ok_inv h
            obtain ⟨r6, hcar, h⟩ := bind_ok_inv h
            obtain ⟨cf6, hcf6, h⟩ := bind_ok_inv h
            rcases branch_eq hcf6 with ⟨⟨⟩, hcarok, rfl⟩ | ⟨e6, _, rfl⟩
            · rw [hcarok] at hcar
              exact ⟨n, reqBytes, req, master, lane, wd, layout, sysvar, del,
                hn, hrb, hreq, h2, hwd, hsys, hdel, hcar⟩
            · exact absurd h (from_residual_pair_ne_ok _ e6 _ _ _)
          · exact absurd h (from_residual_pair_ne_ok _ e5 _ _ _)
        · exact absurd h (from_residual_pair_ne_ok _ e4 _ _ _)
      · exact absurd h (from_residual_pair_ne_ok _ e3 _ _ _)
    · exact absurd h (from_residual_pair_ne_ok _ e2 _ _ _)
  · exact absurd h (from_residual_pair_ne_ok _ e1 _ _ _)

/-- Extract `res.binding_hash` from bytes `[8..40)` of `PairForestTerminalResult24.decode`. -/
theorem decode_result_binding_hash
    (ret : Slice U8) (res : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24)
    (ab : Block)
    (hdec : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode ret = .ok (.Ok res))
    (hslice : (ret.val.drop 8).take 32 = ab.val)
    (htry : ∀ (s : Slice U8) (a : Block),
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s = .ok (.Ok a) →
      a.val = s.val) :
    res.binding_hash = ab := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode at hdec
  obtain ⟨i1, hi1, hdec⟩ := bind_ok_inv hdec
  split at hdec
  · cases Result.ok_injective hdec
  rename_i hlen_ne
  simp only [bne_iff_ne, ne_eq, not_not] at hlen_ne
  obtain ⟨_, _, hdec⟩ := bind_ok_inv hdec
  obtain ⟨b, _, hdec⟩ := bind_ok_inv hdec
  cases b with
  | true => cases Result.ok_injective hdec
  | false =>
    obtain ⟨s1, hs1, hdec⟩ := bind_ok_inv hdec
    have hsp := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := 8#usize, «end» := 40#usize } ret (by decide) (by
        have hi1_v : i1.val = 888 := pool_terminal_result_bytes_val hi1
        have := congrArg UScalar.val hlen_ne
        change ret.val.length = i1.val at this
        change (40#usize).val ≤ ret.val.length
        have : (40#usize).val = 40 := rfl; omega)
    have hs1' : core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := 8#usize, «end» := 40#usize } ret = .ok s1 := hs1
    rw [hs1'] at hsp
    have hs1_val : s1.val = ab.val := by
      have ⟨h1, _⟩ := (Aeneas.Std.WP.spec_ok _).mp hsp
      have h1' : s1.val = (ret.val.drop 8).take 32 := by
        simpa [List.slice] using h1
      exact h1'.trans hslice
    obtain ⟨r, hr, hdec⟩ := bind_ok_inv hdec
    obtain ⟨r1, hr1, hdec⟩ := bind_ok_inv hdec
    obtain ⟨cf1, hcf1, hdec⟩ := bind_ok_inv hdec
    rcases branch_eq hcf1 with ⟨val, hval, rfl⟩ | ⟨e1, _, rfl⟩
    · rw [hval] at hr1
      have hr_ok := hr.trans (congrArg Result.ok (map_err_ok_inv hr1))
      have hval_eq : val = ab :=
        Aeneas.Std.Array.ext val ab ((htry s1 val hr_ok).trans hs1_val)
      obtain ⟨_, _, hdec⟩ := bind_ok_inv hdec
      obtain ⟨_, _, hdec⟩ := bind_ok_inv hdec
      obtain ⟨_, _, hdec⟩ := bind_ok_inv hdec
      obtain ⟨r2, _, hdec⟩ := bind_ok_inv hdec
      obtain ⟨cf2, hcf2, hdec⟩ := bind_ok_inv hdec
      rcases branch_eq hcf2 with ⟨_, _, rfl⟩ | ⟨e2, _, rfl⟩
      · have hres_eq := core.result.Result.Ok.inj (Result.ok_injective hdec)
        rw [← hres_eq, hval_eq]
      · exact absurd hdec (from_residual_ne_ok _ e2 _)
    · exact absurd hdec (from_residual_ne_ok _ e1 _)

variable (H : MultiRho3.Hash) (sha : SHA (block ∘ H)) (spec : agrees H)
variable {p sys : PK} {v : Vault} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  {rb : PoolRefBytes24} {s t : Funds5P.State} {q : Query}

include sha spec in
/-- Identify all four outer hash arguments directly from an accepting pool spend
`processAtW24 ... (.spend q)`, with no free outer-argument parameters, and
construct the complete spend row (`Rows` + `supplied`). -/
theorem actualSpend (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (step : processAtW24 p v cb cl s t (.spend q)) :
    ∃ a_del b_mark d_adap f_pool l,
      -- 1. Delivery carrier from the actual sysvar account and payment digest
      (∃ data pidBytes wd digest,
        pair_forest.check_delivery_carrier_bytes_v1 data pidBytes wd digest = .ok (.Ok ()) ∧
        inspect15 data pidBytes wd digest = .ok (.Ok a_del) ∧
        check15 digest a_del = .ok (.Ok ())) ∧
      -- 2. Nullifier marker seed from the actual master pubkey and encoded nullifier
      (∃ u,
        AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref q.master = .ok u ∧
        b_mark = markerKey u q.serial ∧
        pool_v1_pair_forest_marker_seed_24 q.master q.serial =
          nullifier.pack_pool_v1_pair_forest_marker_seed_v1 (reply H b_mark).2) ∧
      -- 3. Adapter binding from the actual verifier CPI call
      (∃ reqVer : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24,
       ∃ liveSeq payVer domVer,
        d_adap = bindingKey reqVer.verifier_profile reqVer.verifier_release
          reqVer.pool domVer reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer ∧
        AspisV2.r1_pool_adapter_w24.binding_24 reqVer.verifier_profile reqVer.verifier_release
          reqVer.pool domVer reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer =
          .ok (reply H d_adap).2) ∧
      -- 4. Pool binding from the actual return-data verification
      (∃ req : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24,
       ∃ lane : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24,
       ∃ payPool domPool,
        f_pool = bindingKey req.verifier_profile req.verifier_release
          req.pool domPool req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payPool ∧
        binding_24 req.verifier_profile req.verifier_release
          req.pool domPool req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index
          (Array.to_slice payPool) = .ok (reply H f_pool).2) ∧
      -- 5. Complete spend row and oracle supply
      let rs := reply H a_del :: reply H b_mark :: (l ++ [reply H d_adap, reply H f_pool])
      Rows p sys v cb cl s t [.spend q] rs 1 ∧ supplied rs := by
  -- Extract the accepted verifier call and trail from `Funds10`
  obtain ⟨c, l, inv, run, io, _⟩ := accepted H sha sdk step
  -- Unfold `step` to reach the actual `process_pair_forest_terminal_w24` execution
  obtain ⟨accounts, ix, top, entry, link⟩ := step
  have step0 : processAtW24 p v cb cl s t (.spend q) := ⟨accounts, ix, top, entry, link⟩
  obtain ⟨_, length, dispatched⟩ := process_instruction_complete_dispatch _ _ _ top
  have route := dispatch_pool_instruction_v1_exact _ _ _ length dispatched
  cases htag : classifyPoolMagic ix with
  | as2i =>
    rw [htag] at link route
    obtain ⟨r, ⟨⟩, hr, hinit⟩ := route
    obtain ⟨_, heq, _, _⟩ := init_effect (initializeAt hinit) (link r hr)
    cases heq
  | as2c =>
    rw [htag] at link route
    obtain ⟨r, ⟨⟩, hr, hck⟩ := route
    obtain ⟨m, c', len', bytes', img, ref', back', buf', master', lanes', ck', calls'⟩ :=
      checkpoint_calls_exact hck
    obtain ⟨heq, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ calls'
    cases heq
  | as2d =>
    rw [htag] at link route
    obtain ⟨r, ⟨⟩, hr, hdep⟩ := route
    obtain ⟨inp, l', c', nat', mode', i', exp', plan', pg', len', upd', adj', calls'⟩ :=
      deposit_calls_exact hdep
    obtain ⟨heq, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls'
    cases heq
  | asq2 =>
    rw [htag] at link route
    obtain ⟨clk, r, ⟨⟩, _, hr, hterm⟩ := route
    -- Delivery carrier from `hterm`
    obtain ⟨_, _, _, _, _, wd0, _, sysvar, del0, _, _, _, _, _, _, _, hcar⟩ :=
      terminal_delivery_ok hterm
    obtain ⟨_, _, data, pidBytes, a_del, _, _, _, hchk, hi, hc⟩ :=
      validate_delivery_carrier_ok _ _ _ _ hcar
    -- Marker, return-data, and CPI from `terminal_calls_exact`
    obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
      mAI, markerAI, payerAI, sysAI, wPlan, fPlan, nf, nfBytes, len, ret, laneBytes, root, idx,
      calls⟩ := terminal_calls_exact hterm
    obtain ⟨heq, dispatch, _⟩ := link r hr n reqBytes hints b0 b1 b2 b3 req master lane native
      wd amt hasFee layout mAI markerAI payerAI sysAI wPlan fPlan nf nfBytes len ret laneBytes
      root idx calls
    cases heq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprep, hcpi, hver, _, _⟩ := calls
    -- Marker slice from `prepare_marker_account_24`
    obtain ⟨u, hu⟩ := prepare_marker_ok _ () () _ mAI _ _ nfBytes _ _ _ _ len hprep
    have hmark := marker H spec mAI.key nfBytes u hu
    -- Pool binding from `verify_return_data_w24`
    obtain ⟨res, payPool, domPool, expBind, _, _, _, hpoolBind, _⟩ :=
      verify_return_data_ok req mAI.key lane ret laneBytes root idx hver
    have hpoolSpec : binding_24 req.verifier_profile req.verifier_release req.pool domPool
        req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index (Array.to_slice payPool) =
        .ok (reply H (bindingKey req.verifier_profile req.verifier_release req.pool domPool
          req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payPool)).2 :=
      (bindings H sha spec req.verifier_profile req.verifier_release req.pool domPool
        req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payPool).2
    -- Adapter binding from `dispatch hcpi` + `pin5_process_w24_sound`
    obtain ⟨verAI, verAccs, verVec, _, _, hproc, _, _⟩ := dispatch hcpi
    rcases pin5_process_w24_sound _ _ _ _ hproc with
      ⟨_, _, _, _, _, _, _, _, reqVer, _, _, _, _, _, _, _, _, _, _, _, liveSeq, _, payVer,
       _, _, _, afterstate, _, hverProps⟩
    have hencRes := hverProps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨domVer, adapBind, _, hadapBind, _⟩ :=
      encode_result_w24_ok reqVer liveSeq payVer afterstate verVec hencRes
    have hadapSpec : AspisV2.r1_pool_adapter_w24.binding_24 reqVer.verifier_profile reqVer.verifier_release
        reqVer.pool domVer reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer =
        .ok (reply H (bindingKey reqVer.verifier_profile reqVer.verifier_release reqVer.pool domVer
          reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer)).2 :=
      (bindings H sha spec reqVer.verifier_profile reqVer.verifier_release reqVer.pool domVer
        reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer).1
    let b_mark := markerKey u nfBytes
    let d_adap := bindingKey reqVer.verifier_profile reqVer.verifier_release reqVer.pool domVer
      reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer
    let f_pool := bindingKey req.verifier_profile req.verifier_release req.pool domPool
      req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payPool
    refine ⟨a_del, b_mark, d_adap, f_pool, l,
      ⟨data, pidBytes, wd0, del0, hchk, hi, hc⟩,
      ⟨u, hu, rfl, hmark⟩,
      ⟨reqVer, liveSeq, payVer, domVer, rfl, hadapSpec⟩,
      ⟨req, lane, payPool, domPool, rfl, hpoolSpec⟩,
      ?_, ?_⟩
    · let recd : Complete ⟨reqBytes, mAI.key, nfBytes, ret, wPlan, fPlan⟩ :=
        ⟨reply H a_del, reply H b_mark, c, reply H d_adap, reply H f_pool, l, inv, run⟩
      have hrow := Rows.spend (sys := sys) recd step0 (.nil _)
      rw [List.append_nil] at hrow
      exact hrow
    · simp only [supplied, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil,
        false_implies, implies_true, and_true]
      exact ⟨.inl (spec a_del), .inl (spec b_mark), io, .inr (sha d_adap), .inl (spec f_pool)⟩
  | _ => rw [htag] at link; exact False.elim link

#print axioms validate_delivery_carrier_ok
#print axioms prepare_marker_ok
#print axioms verify_return_data_ok
#print axioms encode_result_w24_ok
#print axioms terminal_delivery_ok
#print axioms decode_result_binding_hash
#print axioms actualSpend
end V2.Coupling.Fifteen.Pool.Arith
