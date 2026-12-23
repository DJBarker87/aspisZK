import ArithPoolOuter
import Correspondence15
noncomputable section
namespace V2.Coupling.Fifteen.Pool.Arith
open Aeneas Aeneas.Std Sound.RO Sound.RO.Exchange Refine Settlement History Fourteen
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10
open AspisV2Pool pair_forest_w24
open V2.Coupling.Fifteen.Pool V2.Campaign.Meter
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem bind_ok_inv' {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : Std.bind m f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b :=
  V2.Prover8.Term.bind_result h

/-- Every terminating call to `check_delivery_carrier_bytes_v1` either rejects
inside `inspect15` before touching `hashv`, or evaluates `check15` on the exact
slice array `a_del` produced by `inspect15`. -/
theorem delivery_carrier_cases
    (data : Slice U8) (pidBytes : Block) (wd : Bool) (digest : Block)
    (out : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.check_delivery_carrier_bytes_v1 data pidBytes wd digest = .ok out) :
    (∃ e, inspect15 data pidBytes wd digest = .ok (.Err e) ∧ out = .Err e) ∨
    (∃ a_del, inspect15 data pidBytes wd digest = .ok (.Ok a_del) ∧
      check15 digest a_del = .ok out) := by
  have hc := carrier data pidBytes wd digest
  unfold cut at hc
  rw [hc] at h
  obtain ⟨p, hp, hres⟩ := bind_ok_inv' h
  cases p with
  | Err e =>
    left
    exact ⟨e, hp, Result.ok_injective hres.symm⟩
  | Ok a_del =>
    right
    exact ⟨a_del, hp, hres⟩

/-- Non-vacuous four-branch classification of every failing call to
`validate_delivery_carrier_w24`:
1. Pre-borrow guard failure (`InvalidInstructionsSysvar` because the sysvar key is not
   `solana_sdk_ids.sysvar.instructions.ID`, or the account is writable, or it is a signer;
   zero `hashv` calls).
2. `AccountInfo.try_borrow_data` returns `Err e` (zero `hashv` calls).
3. `inspect15` rejects the carrier bytes before hashing (zero `hashv` calls).
4. `inspect15` yields `a_del` and `check15` invokes `hashv` once on `a_del` and rejects. -/
theorem validate_delivery_carrier_err
    (pid : solana_pubkey.Pubkey) (sysvar : AspisV2Pool.solana_account_info.AccountInfo)
    (wd : Bool) (digest : Block) (e : solana_program_error.ProgramError)
    (h : validate_delivery_carrier_w24 pid sysvar wd digest = .ok (.Err e)) :
    (∃ id, solana_sdk_ids.sysvar.instructions.ID = .ok id ∧
      core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
        error.PoolV1ProgramError.InvalidInstructionsSysvar = .ok e ∧
      (core.cmp.PartialEq.ne.trait_default
          AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey sysvar.key id = .ok true ∨
        sysvar.is_writable = true ∨ sysvar.is_signer = true)) ∨
    (∃ back, AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data sysvar = .ok (.Err e, back)) ∨
    (∃ ref back data pidBytes,
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data sysvar = .ok (.Ok ref, back) ∧
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok data ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes pid = .ok pidBytes ∧
      inspect15 data pidBytes wd digest = .ok (.Err e)) ∨
    (∃ ref back data pidBytes a_del,
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data sysvar = .ok (.Ok ref, back) ∧
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok data ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes pid = .ok pidBytes ∧
      inspect15 data pidBytes wd digest = .ok (.Ok a_del) ∧
      check15 digest a_del = .ok (.Err e)) := by
  unfold validate_delivery_carrier_w24 at h
  obtain ⟨id, hid, h⟩ := bind_ok_inv' h
  obtain ⟨b, hb, h⟩ := bind_ok_inv' h
  cases b with
  | true =>
    obtain ⟨pe, hpe, herr⟩ := bind_ok_inv' h
    have hpe_eq : pe = e := core.result.Result.Err.inj (Result.ok_injective herr)
    subst hpe_eq
    exact Or.inl ⟨id, hid, hpe, Or.inl hb⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    by_cases hw : sysvar.is_writable = true
    · rw [ite_eq_left hw] at h
      obtain ⟨pe, hpe, herr⟩ := bind_ok_inv' h
      have hpe_eq : pe = e := core.result.Result.Err.inj (Result.ok_injective herr)
      subst hpe_eq
      exact Or.inl ⟨id, hid, hpe, Or.inr (Or.inl hw)⟩
    · rw [ite_eq_right hw] at h
      by_cases hs : sysvar.is_signer = true
      · rw [ite_eq_left hs] at h
        obtain ⟨pe, hpe, herr⟩ := bind_ok_inv' h
        have hpe_eq : pe = e := core.result.Result.Err.inj (Result.ok_injective herr)
        subst hpe_eq
        exact Or.inl ⟨id, hid, hpe, Or.inr (Or.inr hs)⟩
      · rw [ite_eq_right hs] at h
        obtain ⟨⟨r, back⟩, hbor, h⟩ := bind_ok_inv' h
        cases r with
        | Err e' =>
          have he' : e' = e := core.result.Result.Err.inj (Result.ok_injective h)
          subst he'
          exact Or.inr (Or.inl ⟨back, hbor⟩)
        | Ok ref =>
          obtain ⟨data, hderef, h⟩ := bind_ok_inv' h
          obtain ⟨pidBytes, hpid, hchk⟩ := bind_ok_inv' h
          rcases delivery_carrier_cases data pidBytes wd digest (.Err e) hchk with
            ⟨e', hi, herr⟩ | ⟨a_del, hi, hc⟩
          · have he' : e' = e := core.result.Result.Err.inj herr.symm
            subst he'
            exact Or.inr (Or.inr (Or.inl ⟨ref, back, data, pidBytes, hbor, hderef, hpid, hi⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨ref, back, data, pidBytes, a_del, hbor, hderef, hpid, hi, hc⟩))

/-- When Solana CPI passes the adapter return-data bytes `verVec` unchanged to
the pool as `ret`, the adapter's binding digest (`d_adap`) equals the pool's
expected binding digest (`f_pool`). -/
theorem binding_digest_agreement
    (H : MultiRho3.Hash) (sha : SHA (block ∘ H)) (spec : agrees H)
    (reqVer : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (liveSeq : U64) (payVer : Array U8 316#usize) (afterstate : Slice U8)
    (verVec : alloc.vec.Vec U8)
    (henc : AspisV2.r1_pool_adapter_w24.encode_result_w24 reqVer liveSeq payVer afterstate =
      .ok (.Ok verVec))
    (req : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (masterKey : solana_pubkey.Pubkey)
    (lane : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
    (ret : Slice U8) (laneBytes : Array U8 928#usize)
    (root : Array AspisV2Pool.aspis_core.field.M31 10#usize) (idx : U64)
    (hver : verify_return_data_w24 req masterKey lane ret = .ok (.Ok (laneBytes, root, idx)))
    (hret : ret.val = verVec.val)
    (htry : ∀ (s : Slice U8) (a : Block),
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s = .ok (.Ok a) →
      a.val = s.val) :
    ∃ domVer domPool payPool,
      let d_adap := bindingKey reqVer.verifier_profile reqVer.verifier_release reqVer.pool domVer
        reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer
      let f_pool := bindingKey req.verifier_profile req.verifier_release req.pool domPool
        req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payPool
      (reply H d_adap).2 = (reply H f_pool).2 := by
  obtain ⟨domVer, adapBind, _, hadap, hslice⟩ := encode_result_w24_ok _ _ _ _ _ henc
  obtain ⟨res, payPool, domPool, expBind, hdec, _, _, hpool, hres_eq⟩ :=
    verify_return_data_ok _ _ _ _ _ _ _ hver
  have hret_slice : (ret.val.drop 8).take 32 = adapBind.val := by
    rw [hret]; exact hslice
  have hbh : res.binding_hash = adapBind :=
    decode_result_binding_hash ret res adapBind hdec hret_slice htry
  have hbind_eq : adapBind = expBind := hbh.symm.trans hres_eq
  have hadap_h := (bindings H sha spec reqVer.verifier_profile reqVer.verifier_release
    reqVer.pool domVer reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer).1
  have hpool_h := (bindings H sha spec req.verifier_profile req.verifier_release
    req.pool domPool req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payPool).2
  have h1 : adapBind = (reply H (bindingKey reqVer.verifier_profile reqVer.verifier_release
      reqVer.pool domVer reqVer.output_lane reqVer.checkpoint_sequence liveSeq payVer)).2 :=
    Result.ok_injective (hadap.symm.trans hadap_h)
  have h2 : expBind = (reply H (bindingKey req.verifier_profile req.verifier_release
      req.pool domPool req.output_lane req.checkpoint_sequence lane.tree.next_leaf_index payPool)).2 :=
    Result.ok_injective (hpool.symm.trans hpool_h)
  exact ⟨domVer, domPool, payPool, h1.symm.trans (hbind_eq.trans h2)⟩

/-- Assumed inductive specification of the pre-rollback `hashv` reads executed by
a rejected or rolled-back pool transaction, indexed by the stage at which execution
stopped. Because `FailedTransactionRollbackRow24` constrains only account-state
rollback and Aeneas's pure `Result` monad does not emit a syscall trace for failing
executions, pre-rollback syscall logs are supplied explicitly to
`ActualHistory.rollback` through `PreRollbackCall H`. -/
inductive PreRollbackCall (H : MultiRho3.Hash) : Reads → Prop where
  /-- Rejected before `check15` (including any failed initialize/deposit/checkpoint
  w24 call, or a terminal call rejected during request/account/carrier parsing). -/
  | preDelivery : PreRollbackCall H []
  /-- Reached `check15` on `a_del` (from `inspect15`) and aborted at or after
  delivery validation before `pool_v1_pair_forest_marker_seed_24`. -/
  | atDelivery (data : Slice U8) (pidBytes : Block) (wd : Bool) (digest : Block)
      (a_del : Parts)
      (hi : inspect15 data pidBytes wd digest = .ok (.Ok a_del)) :
      PreRollbackCall H [reply H a_del]
  /-- Passed delivery (`a_del`) and computed the nullifier marker seed
  (`b_mark = markerKey u nf`), then aborted in marker setup or before CPI. -/
  | atMarker (data : Slice U8) (pidBytes : Block) (wd : Bool) (digest : Block)
      (a_del : Parts) (masterKey : solana_pubkey.Pubkey) (u : Slice U8) (nf : Array U8 40#usize)
      (hi : inspect15 data pidBytes wd digest = .ok (.Ok a_del))
      (hc : check15 digest a_del = .ok (.Ok ()))
      (hu : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref masterKey = .ok u) :
      PreRollbackCall H [reply H a_del, reply H (markerKey u nf)]
  /-- Passed delivery and marker seed, entered `verify_unobserved_with_slices`,
  and stopped inside the verifier with metered prefix `p`. -/
  | inVerifier (data : Slice U8) (pidBytes : Block) (wd : Bool) (digest : Block)
      (a_del : Parts) (masterKey : solana_pubkey.Pubkey) (u : Slice U8) (nf : Array U8 40#usize)
      (p : V2.Campaign.Meter.Prefix)
      (hi : inspect15 data pidBytes wd digest = .ok (.Ok a_del))
      (hc : check15 digest a_del = .ok (.Ok ()))
      (hu : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref masterKey = .ok u)
      (hsup : supplied p.reads) :
      PreRollbackCall H (reply H a_del :: reply H (markerKey u nf) :: p.reads)
  /-- Verifier CPI succeeded with trail `l`, then aborted before adapter binding
  (`post = []`), after adapter binding (`post = [reply H d_adap]`), or after
  both adapter and pool bindings (`post = [reply H d_adap, reply H f_pool]`). -/
  | postVerifier (data : Slice U8) (pidBytes : Block) (wd : Bool) (digest : Block)
      (a_del : Parts) (masterKey : solana_pubkey.Pubkey) (u : Slice U8) (nf : Array U8 40#usize)
      (c : Settlement.Call) (l post : Reads)
      (hi : inspect15 data pidBytes wd digest = .ok (.Ok a_del))
      (hc : check15 digest a_del = .ok (.Ok ()))
      (hu : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref masterKey = .ok u)
      (htrail : Trail (program c) l (some (.Ok ())))
      (hsup_l : supplied l)
      (hsup_post : supplied post)
      (hpost_len : post.length ≤ 2) :
      PreRollbackCall H (reply H a_del :: reply H (markerKey u nf) :: (l ++ post))

/-- Every `PreRollbackCall H rs` satisfies both `Aborted rs` (hence `rs.length ≤ 1373`)
and `supplied rs` (every recorded read matches the pool or verifier SHA-256 syscall). -/
theorem preRollback_aborted_supplied
    (H : MultiRho3.Hash) (spec : agrees H)
    {rs : Reads} (h : PreRollbackCall H rs) :
    Aborted rs ∧ supplied rs ∧ rs.length ≤ 1373 := by
  have hrep : ∀ a, hash (reply H a).1 = .ok (reply H a).2 := fun a => spec a
  cases h with
  | preDelivery =>
    exact ⟨.begin, (by intro r hr; cases hr), by simp⟩
  | atDelivery _ _ _ _ a_del _ =>
    refine ⟨.delivery (reply H a_del), ?_, by simp⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact .inl (hrep a_del)
  | atMarker _ _ _ _ a_del _ u nf _ _ _ =>
    refine ⟨.marker (reply H a_del) (reply H (markerKey u nf)), ?_, by simp⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (hrep a_del)
    · exact .inl (hrep (markerKey u nf))
  | inVerifier _ _ _ _ a_del _ u nf p _ _ _ hsup =>
    have hab : Aborted (reply H a_del :: reply H (markerKey u nf) :: p.reads) :=
      .inside (reply H a_del) (reply H (markerKey u nf)) p
    refine ⟨hab, ?_, aborted hab⟩
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hm
    · exact .inl (hrep a_del)
    · exact .inl (hrep (markerKey u nf))
    · exact hsup r hm
  | postVerifier _ _ _ _ a_del _ u nf c l post _ _ _ htrail hsup_l hsup_post hlen =>
    have hab : Aborted (reply H a_del :: reply H (markerKey u nf) :: (l ++ post)) :=
      .after (reply H a_del) (reply H (markerKey u nf)) c l post htrail hlen
    refine ⟨hab, ?_, aborted hab⟩
    intro r hr
    simp only [List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | rfl | hm | hm
    · exact .inl (hrep a_del)
    · exact .inl (hrep (markerKey u nf))
    · exact hsup_l r hm
    · exact hsup_post r hm

/-- A full mixed runtime history combining committed spends (with actual outer
arguments extracted by `actualSpend`), committed non-spend events, fee updates,
and pre-rollback transaction batches (each call justified by `PreRollbackCall H`). -/
inductive ActualHistory (H : MultiRho3.Hash) (p sys : PK) (v : Vault)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24) :
    Funds5P.State → Funds5P.State → List Funds10.Event → ℕ → Prop where
  | nil (s) : ActualHistory H p sys v cb cl s s [] 0
  | spend {s t u q es m} :
      processAtW24 p v cb cl s t (.spend q) →
      ActualHistory H p sys v cb cl t u es m →
      ActualHistory H p sys v cb cl s u (.spend q :: es) (m + 1)
  | other {s t u e es m} :
      Funds10.queries e = [] →
      processAtW24 p v cb cl s t e →
      ActualHistory H p sys v cb cl t u es m →
      ActualHistory H p sys v cb cl s u (e :: es) m
  | fees {s t u es m} :
      PreprocessFeePayerOwnerRow24 sys s t →
      (v.native = true → (s v.key).copied_owner ≠ sys) →
      ActualHistory H p sys v cb cl t u es m →
      ActualHistory H p sys v cb cl s u es m
  | rollback {s t u es m} (ys : List Reads) :
      (∀ l ∈ ys, PreRollbackCall H l) →
      FailedTransactionRollbackRow24 sys s t →
      (v.native = true → (s v.key).copied_owner ≠ sys) →
      ActualHistory H p sys v cb cl t u es m →
      ActualHistory H p sys v cb cl s u es (ys.length + m)

private theorem rows_append {p sys : PK} {v : Vault} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {s t u : Funds5P.State} {es1 es2 : List Funds10.Event} {rs1 rs2 : Reads} {m1 m2 : ℕ}
    (h1 : Rows p sys v cb cl s t es1 rs1 m1) (h2 : Rows p sys v cb cl t u es2 rs2 m2) :
    Rows p sys v cb cl s u (es1 ++ es2) (rs1 ++ rs2) (m1 + m2) := by
  induction h1 with
  | nil => simpa using h2
  | spend a step _ ih =>
    rw [List.cons_append, List.append_assoc, Nat.add_right_comm]
    exact .spend a step (ih h2)
  | other empty step _ ih =>
    rw [List.cons_append]
    exact .other empty step (ih h2)
  | fees step own _ ih =>
    exact .fees step own (ih h2)
  | rollback xs bad step own _ ih =>
    rw [List.append_assoc, Nat.add_assoc]
    exact .rollback xs bad step own (ih h2)

/-- Every `ActualHistory` compiles to an exact `Rows` derivation with `supplied`
oracle reads and therefore discharges `Correspondence15.replayRows`. For committed
spends (`ActualHistory.spend`), all four outer hash arguments (`a_del`, `b_mark`,
`d_adap`, `f_pool`) and the verifier trail `l` are derived from the accepting pool
execution by `actualSpend` without free outer-argument assumptions. For rolled-back
transactions (`ActualHistory.rollback`), the pre-rollback syscall logs are supplied
as an explicit premise through `PreRollbackCall H`, because
`FailedTransactionRollbackRow24` records only account-state rollback and does not
instrument failing `hashv` calls. -/
theorem actualHistory_replay
    (H : MultiRho3.Hash) (sha : SHA (block ∘ H)) (spec : agrees H)
    {p sys : PK} {v : Vault} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {rb : PoolRefBytes24} {s t : Funds5P.State} {es : List Funds10.Event}
    {m : ℕ}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hist : ActualHistory H p sys v cb cl s t es m)
    (z : Trace) (ok : Consistent (block ∘ H) z) :
    ∃ rs, Rows p sys v cb cl s t es rs m ∧ supplied rs ∧
      FundsW24 p v s t es ∧
      ∃ xs ts, Recorded p sys v cb cl s t xs ∧
        Expand H xs ts ∧ xs.flatMap effects = es ∧ (xs.flatMap lost).Sublist ts ∧
        attempts xs = m ∧ replay H ts z = log rs ++ z ∧
        Consistent (block ∘ H) (log rs ++ z) ∧ (log rs ++ z).length ≤ z.length + 1373 * m := by
  have hrows : ∃ rs, Rows p sys v cb cl s t es rs m ∧ supplied rs := by
    induction hist with
    | nil s =>
      exact ⟨[], .nil s, fun r hr => by cases hr⟩
    | @spend s' t' u' q es' m' step _ ih =>
      obtain ⟨rs_tail, htail, hsup_tail⟩ := ih
      obtain ⟨a_del, b_mark, d_adap, f_pool, l, _, _, _, _, hrow1, hsup1⟩ :=
        actualSpend H sha spec sdk step
      have hcomb := rows_append hrow1 htail
      rw [Nat.add_comm 1 m'] at hcomb
      refine ⟨(reply H a_del :: reply H b_mark :: (l ++ [reply H d_adap, reply H f_pool])) ++ rs_tail,
        hcomb, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hsup1 r h1
      · exact hsup_tail r h2
    | other empty step _ ih =>
      obtain ⟨rs_tail, htail, hsup_tail⟩ := ih
      exact ⟨rs_tail, .other empty step htail, hsup_tail⟩
    | fees step own _ ih =>
      obtain ⟨rs_tail, htail, hsup_tail⟩ := ih
      exact ⟨rs_tail, .fees step own htail, hsup_tail⟩
    | rollback ys ys_ok step own _ ih =>
      obtain ⟨rs_tail, htail, hsup_tail⟩ := ih
      have hab : ∀ l ∈ ys, Aborted l := fun l hl =>
        (preRollback_aborted_supplied H spec (ys_ok l hl)).1
      have hsup_ys : supplied ys.flatten := by
        intro r hr
        obtain ⟨l, hl, hrl⟩ := List.mem_flatten.mp hr
        exact (preRollback_aborted_supplied H spec (ys_ok l hl)).2.1 r hrl
      refine ⟨ys.flatten ++ rs_tail, .rollback ys hab step own htail, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hsup_ys r h1
      · exact hsup_tail r h2
  obtain ⟨rs, hrow, hsup⟩ := hrows
  obtain ⟨funds, xs, ts, hrec, hexp, heff, hsub, hatt, hrep, hcon, hlen⟩ :=
    replayRows H sha spec hrow hsup sdk z ok
  exact ⟨rs, hrow, hsup, funds, xs, ts, hrec, hexp, heff, hsub, hatt, hrep, hcon, hlen⟩

#print axioms delivery_carrier_cases
#print axioms validate_delivery_carrier_err
#print axioms binding_digest_agreement
#print axioms preRollback_aborted_supplied
#print axioms actualHistory_replay
end V2.Coupling.Fifteen.Pool.Arith
