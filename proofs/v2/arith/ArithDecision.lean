import ArithOpening
import ArithReplay
import ArithPublicBytes
import ArithStdLib
import Bytes15
import Client15
import Model12
import AttemptFacts6

noncomputable section

open Lean in
partial def V2.Coupling.Fifteen.Arith.abstractHashArith11 (n : Name) (a b : Expr) :
    StateT (NameMap Bool) CoreM Unit := do
  if (← get).contains n then return
  let pub := privateToUserName n
  unless [`AspisV2Prover, `V2.Retry5, `V2.ProverRefine2, `V2.ProverRefine3,
      `V2.ProverRefine4, `V2.ProverRefine5, `V2.Prover7, `V2.Prover8, `V2.Prover9,
      `V2.Prover10, `V2.Prover11, `V2.Coupling.Fifteen.Arith].any (·.isPrefixOf pub) do return
  let rn := `OpenHash ++ n
  if (← getEnv).contains rn then
    modify (·.insert n true)
    return
  let info ← getConstInfo n
  let some val := info.value? (allowOpaque := true) | return
  modify (·.insert n false)
  for k in info.type.getUsedConstants ++ val.getUsedConstants do
    V2.Coupling.Fifteen.Arith.abstractHashArith11 k a b
  let seen ← get
  let hostName := ``aspis_prover.host_hashv
  let fastName := ``speed_kernels.sha256_fast.sha256
  let rewrite (e : Expr) := e.replace fun
    | .const k us =>
      if k == hostName then some a else if k == fastName then some b
      else if seen.find? k == some true then some (mkApp2 (.const (`OpenHash ++ k) us) a b)
      else none
    | .proj k i v =>
      if k == `V2.Prover9.Joint then some (.proj (`OpenHash ++ k) i v) else none
    | _ => none
  let ty := rewrite info.type
  let body := rewrite val
  if ty == info.type && body == val then return
  let hostTy := (← getConstInfo hostName).type
  let fastTy := (← getConstInfo fastName).type
  let ty' := mkForall `host .default hostTy
    (mkForall `fast .default fastTy (ty.abstract #[a, b]))
  let body' := mkLambda `host .default hostTy
    (mkLambda `fast .default fastTy (body.abstract #[a, b]))
  let base : ConstantVal := ⟨rn, info.levelParams, ty'⟩
  match info with
  | .thmInfo _ => addDecl (.thmDecl ⟨base, body', [rn]⟩)
  | .defnInfo d => addDecl (.defnDecl ⟨base, body', d.hints, .safe, [rn]⟩)
  | _ => throwError "unexpected dependency {n}"
  modify (·.insert n true)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
open Lean in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let a := mkFVar (← mkFreshFVarId)
    let b := mkFVar (← mkFreshFVarId)
    let _ ← (V2.Coupling.Fifteen.Arith.abstractHashArith11 ``V2.Coupling.Fifteen.Arith.attempt_to_gate_exact a b).run {}

namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.Prover8.Term
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.Fourteen V2.Coupling.R3 V2.Coupling.R3.FieldOrder
open V2.Helper3 V2.MultiRho3
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

/-- Oracle-independent library record with a dummy `.sha` slot, matching
`OpenHash.V2.Prover7.pinned` on every non-hash Rust stdlib function. -/
private def stdLibRec :=
  _root_.OpenHash.V2.Prover7.pinned (fun _ => Result.ok zeroBlk) (fun _ => Result.ok zeroBlk)

/-- Explicit honest-device allocation premises for the translated V2-PIN-5 prover
(owner 19 Dec 2026 rule: heap allocation success stays inside an explicit named
premise and is never adopted as a runtime row).

Covers:
1. `FreshInsert` (`BTreeSet::default` and inserting one `(Block × Block)` pair).
2. `Box27` (`Vec::into_boxed_slice` and `TryFrom<Box<[T]>>` for `[BaseColumn; 27]`).
3. `Reserve` (`TryReserveExactSpec` restricted to `ReserveElemSize` element types
   and `(v.len() + n) * size_of::<T>() ≤ 262,144` bytes).
4. `shared_lo_1024` and `shared_lo_256` (`SharedLoPoints::new` on 1,024 and 256 points).

All 13 value-only Rust standard-library contracts (`ArrayLess`, `Contains`, `Zeroizing`,
`Truncate`, `Clear`, `IsErr`, `Sort32`, `Dedup32`, `Reverse32`, `Reverse8`,
`IteratorAnySpec`, `SliceSortUnstableU16Spec`, `VecDedupSpec`) are proved unconditionally
in `ArithStdLib.lean` with zero external axioms. -/
structure HonestDeviceAllocations (lo hi : SharedLoPoints) : Prop extends
    V2.Prover7.FreshInsert stdLibRec,
    V2.Prover7.Box27 stdLibRec,
    V2.Prover7.Reserve stdLibRec where
  shared_lo_1024 : SharedLoPoints.new 1024#usize = Result.ok (.Ok lo)
  shared_lo_256 : SharedLoPoints.new 256#usize = Result.ok (.Ok hi)

/-- Every oracle `H : MultiRho3.Hash` satisfies the abstracted `PinnedAt11` contract
under `host H` and `fast H` from `HonestDeviceAllocations` alone (all 13 value-only
Rust standard-library contracts are discharged by `ArithStdLib.lean`). -/
theorem openPinnedAt11_of_alloc {lo hi : SharedLoPoints}
    (halloc : HonestDeviceAllocations lo hi) (H : MultiRho3.Hash) :
    _root_.OpenHash.V2.Prover11.PinnedAt11 (host H) (fast H) (block ∘ H) :=
  ⟨⟨⟨fun _ => rfl⟩, ⟨arrayLess_proved⟩, ⟨contains_proved⟩, ⟨halloc.fresh_eq⟩,
    ⟨zeroizing_proved⟩, ⟨halloc.box_eq⟩, ⟨halloc.reserve_eq⟩, ⟨truncate_proved⟩, ⟨clear_proved⟩,
    ⟨isErr_proved⟩, ⟨sort32_proved⟩, ⟨dedup32_proved⟩, ⟨reverse32_proved⟩, ⟨reverse8_proved⟩,
    ⟨fun _ => rfl⟩, iteratorAny_proved⟩,
   sliceSortUnstableU16_proved, vecDedup16_proved⟩

/-- Both precomputed `SharedLoPoints` tables satisfy their algebraic invariants. -/
theorem shared_lo_points_inv_of_new {lo hi : SharedLoPoints}
    (large : SharedLoPoints.new 1024#usize = Result.ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = Result.ok (.Ok hi)) :
    SharedLoPointsInv 1024 lo ∧ SharedLoPointsInv 256 hi := by
  obtain ⟨lo', hlo', hinv_lo⟩ := shared_lo_points_new_refines reverse32_proved 1024#usize (.inr rfl)
  obtain ⟨hi', hhi', hinv_hi⟩ := shared_lo_points_new_refines reverse32_proved 256#usize (.inl rfl)
  have e1 : lo = lo' := core.result.Result.Ok.inj (Result.ok_injective (large.symm.trans hlo'))
  have e2 : hi = hi' := core.result.Result.Ok.inj (Result.ok_injective (small.symm.trans hhi'))
  exact ⟨e1 ▸ hinv_lo, e2 ▸ hinv_hi⟩

/-- From `Client.build`'s column witness specification, deduce `Trace24WF` and exact
row equality `rawRows u.trace = rows`. -/
theorem trace24WF_and_rawRows_of_client (u : InputPair) (rows : R3.Witness.Rows)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = rows c r) :
    Trace24WF u.trace ∧ rawRows u.trace = rows := by
  have hcol_st : ∀ c (hc : c < 24),
      Client.column u ⟨c, Nat.lt_trans hc (by decide)⟩ =
        u.trace.state.val[c]'(by rw [u.trace.state.property]; exact hc) := fun c hc => by
    unfold Client.column; exact dite_eq_left hc
  have hcol_aux : ∀ c (hc : c < 3),
      Client.column u ⟨24 + c, by omega⟩ =
        u.trace.aux.val[c]'(by rw [u.trace.aux.property]; exact hc) := fun c hc => by
    unfold Client.column
    rw [dite_eq_right (show ¬ (24 + c < 24) by omega)]
    congr 1; simp
  have htc : ∀ (c : Fin 27) (r : Fin 1024),
      ∃ x, (Client.column u c).val[r.val]? = some x ∧
        traceCell u.trace c.val r.val = x ∧ x.val < 2147483647 ∧ (x.val : M) = rows c r := by
    intro c r
    obtain ⟨x, hx, hlt, hval⟩ := (hcols c).2 r
    refine ⟨x, hx, ?_, hlt, hval⟩
    unfold traceCell
    by_cases hc : c.val < 24
    · rw [dite_eq_left hc]; dsimp only
      have hce : Client.column u c = u.trace.state.val[c.val]'(by rw [u.trace.state.property]; exact hc) := by
        simpa using hcol_st c.val hc
      rw [← hce, hx]; rfl
    · rw [dite_eq_right hc, dite_eq_left c.isLt]; dsimp only
      have hc3 : c.val - 24 < 3 := by omega
      have hce : Client.column u c = u.trace.aux.val[c.val - 24]'(by rw [u.trace.aux.property]; exact hc3) := by
        have h1 := hcol_aux (c.val - 24) hc3
        have hfin : (⟨24 + (c.val - 24), by omega⟩ : Fin 27) = c := Fin.ext (by dsimp only; omega)
        rw [hfin] at h1; exact h1
      rw [← hce, hx]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc; rw [← hcol_st c hc]; exact (hcols ⟨c, Nat.lt_trans hc (by decide)⟩).1
  · intro c hc; rw [← hcol_aux c hc]; exact (hcols ⟨24 + c, by omega⟩).1
  · intro c r hc hr
    obtain ⟨x, _, htx, hlt, _⟩ := htc ⟨c, hc⟩ ⟨r, hr⟩
    rw [htx]; exact hlt
  · funext c r
    obtain ⟨x, _, htx, _, hval⟩ := htc c r
    unfold rawRows absM31
    rw [htx]; exact hval

private theorem isFreeCell_eq (r c : ℕ) :
    V2.ProverRefine3.isFreeCell r c = R3.Witness.isFreeCell r c := by
  unfold V2.ProverRefine3.isFreeCell R3.Witness.isFreeCell
  by_cases h1 : r < 1023 <;> by_cases h2 : c < 27 <;> simp [h1, h2]

theorem cleanRows_eq_clean (a : R3.Witness.Rows) :
    cleanRows a = R3.Witness.clean a := by
  funext c r
  unfold cleanRows R3.Witness.clean
  simp only [isFreeCell_eq]
  rfl

private theorem frame_length_eq (b x y z : alloc.vec.Vec U8)
    (hb : b.val.length = 32440) (hf : fit x y z) :
    (frame b x y z).length = 64472 := by
  have hpad : ∀ (v : alloc.vec.Vec U8) (k : ℕ), v.val.length ≤ 32 * k → (padded v k).length = 32 * k := by
    intro v k hk
    unfold padded
    rw [List.length_append, ProverRefine2.bytes, List.length_map, List.length_replicate]
    omega
  unfold frame
  rw [List.length_append, List.length_append, List.length_append,
      ProverRefine2.bytes, List.length_map, hb,
      hpad x 347 hf.1, hpad y 347 hf.2.1, hpad z 307 hf.2.2]

private theorem rustVariantOf_of_statementMatch (pub : PairForestTerminalStatement24) (s : Payment.Statement)
    (hm : StatementMatch pub s) :
    match pub.payment with
    | .PrivateTransfer _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
    | .Withdrawal _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal := by
  have hv := hm.payment_variant
  cases hp : pub.payment with
  | PrivateTransfer p =>
    rw [hp] at hv; unfold rustVariantOf; simp [hv.1]
  | Withdrawal w =>
    rw [hp] at hv; unfold rustVariantOf; simp [hv.1]

private theorem vec_deref_val_d (v : alloc.vec.Vec U8) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

attribute [local irreducible] checkpoint joint columns Wire.encode MultiRho3.logOf Trial.model realArith
  V2.Cost2.v2EquivF_comp Wire.Attempted.coeffWitness Helper3.rustActOf bundle R3.Stop12.live12

/-- Complete per-attempt arithmetic agreement theorem (`V2.Coupling.Fifteen.arithmetic`):
under `HonestDeviceAllocations lo hi` (the three heap-allocation contracts `FreshInsert`,
`Box27`, and the 262,144-byte `ReserveElemSize`-restricted `Reserve`, plus `SharedLoPoints.new`),
`TransitionOK u.pub`, `pay.fingerprints = pinnedFingerprints`, and `Client.build`'s public-byte
and trace equations, the translated prover agrees deterministically with the balanced model on
every live attempt `i : Fin 8` under `R3.FieldOrder.layout`. All 13 value-only Rust
standard-library contracts are discharged by `ArithStdLib.lean`. -/
theorem decision15_arithmetic_exact
    (D : Geometry M F G)
    (pay : Wire.PublicPayment)
    (fp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (halloc : HonestDeviceAllocations lo hi)
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive12 :
      let a_rows : R3.Witness.Rows := fun c r => valid.1 c (Payment.number.symm r)
      let b_rows := R3.Witness.logical (R3.Witness.clean a_rows)
      let t := Wire.Attempted.coeffWitness b_rows
      let req : Online.Request := ⟨(Wire.statement pay).bytes,
        realArith e₀ (Wire.statement pay) t (Helper3.rustActOf (Wire.statement pay).statement t)⟩
      let W := bundle H s e₀ R3.FieldOrder.layout req
      let L := MultiRho3.logOf e₀ H req W
      R3.Stop12.live12 e₀ W L i) :
    let a_rows : R3.Witness.Rows := fun c r => valid.1 c (Payment.number.symm r)
    let b_rows := R3.Witness.logical (R3.Witness.clean a_rows)
    let t := Wire.Attempted.coeffWitness b_rows
    let req : Online.Request := ⟨(Wire.statement pay).bytes,
      realArith e₀ (Wire.statement pay) t (Helper3.rustActOf (Wire.statement pay).statement t)⟩
    V2.Coupling.Fifteen.arithmetic H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout req i := by
  intro a_rows b_rows t req
  obtain ⟨pub_bytes, hpub, hpub_b⟩ := hpub_ex
  have hpub_b_deref : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn (Wire.statement pay).bytes.bytes := by
    rw [vec_deref_val_d]; exact hpub_b
  obtain ⟨hvalid_pub, hmatch⟩ := public_bytes_decode u.pub pay pub_bytes hpub hpub_b
  have hvar := rustVariantOf_of_statementMatch u.pub (Wire.statement pay).statement hmatch
  have happ : (Wire.statement pay).statement.appendIndex = u.pub.transition.live_snapshot.next_pair_index.val :=
    hmatch.append_index.symm
  obtain ⟨hwf, hraw⟩ := trace24WF_and_rawRows_of_client u a_rows hcols
  obtain ⟨hlo, hhi⟩ := shared_lo_points_inv_of_new halloc.shared_lo_1024 halloc.shared_lo_256
  have hb_eq : logicalRows (cleanRows (rawRows u.trace)) = b_rows := by
    rw [hraw, cleanRows_eq_clean]; rfl
  have ht_eq : Wire.Attempted.coeffWitness (logicalRows (cleanRows (rawRows u.trace))) = t := by
    rw [hb_eq]
  have hdec : R3.Witness.logical a_rows = valid.1 := by
    funext c r; simp only [R3.Witness.logical, a_rows, Equiv.symm_apply_apply]
  let hvb : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D) :=
    ⟨b_rows, (R3.Witness.validity D a_rows (Wire.statement pay).statement).mpr (by rw [hdec]; exact valid.2)⟩
  have ht_norm : normal t := R3.Witness.normalised a_rows
  have hv_pay : ValidPayment (Wire.statement pay) t (Helper3.rustActOf (Wire.statement pay).statement t) :=
    Helper3.validPayment_of_valid_rustSkipOnPole (Wire.statement pay) D hvb
  have hfp : (Wire.statement pay).bytes.fingerprints = pinnedFingerprints := fp
  have hgate := _root_.OpenHash.V2.Coupling.Fifteen.Arith.attempt_to_gate_exact
    (host H) (fast H) H (openPinnedAt11_of_alloc halloc H)
    u.pub pub_bytes (Wire.statement pay) s i hpub hpub_b_deref hfp
    hmatch hvalid_pub htrans hvar happ u.trace hwf
    (by rw [ht_eq]; exact ht_norm) (by rw [ht_eq]; exact hv_pay) lo hi hlo hhi
    (by rw [ht_eq]; exact hlive12)
  dsimp only at hgate
  rw [ht_eq] at hgate
  let W := bundle H s e₀ R3.FieldOrder.layout req
  let L := MultiRho3.logOf e₀ H req W
  let z := challenges (replies L i)
  let d := Trial.model e₀ Trial.Domain.node
  unfold V2.Coupling.Fifteen.arithmetic
  dsimp only
  by_cases hcirc : (d z).circle = none
  · rw [ite_eq_left hcirc]; exact hgate.1 hcirc
  rw [ite_eq_right hcirc]
  by_cases hscan : (d z).scan = none
  · rw [ite_eq_left hscan]; exact hgate.2.1 hcirc hscan
  rw [ite_eq_right hscan]
  have hchoose_ne : chooseSet z.1.2 ≠ none := by unfold d Trial.model at hscan; exact hscan
  obtain ⟨q0, hq0⟩ := Option.ne_none_iff_exists'.mp hchoose_ne
  obtain ⟨g, hg_cp, hg_joint, hg_col_ok, hg_col_err, b, x, y, z_mp, r, hg_next, hb_len, hfit, hframe⟩ :=
    hgate.2.2 hcirc hscan q0 hq0
  refine ⟨g, hg_cp, ?_⟩
  by_cases htest : StrictRank.basis e₀ z ∧ StrictRank.four (d z).joint
  · rw [ite_eq_left htest]
    refine ⟨by rw [hg_joint, decide_eq_true htest], ?_⟩
    by_cases hrank : StrictRank.rank12 e₀ Trial.Domain.node z
    · rw [ite_eq_left hrank]
      refine ⟨hg_col_ok hrank, fun q hq => ?_⟩
      have hverd : Online.verdict e₀ L i = Sum.inr (some z) := by
        unfold Online.verdict StrictRank.check12
        dsimp only
        have hc' : (d z).circle ≠ none := hcirc
        have hs' : (d z).scan ≠ none := hscan
        simp only [d] at hc' hs' htest
        rw [ite_eq_right hc', ite_eq_right hs', ite_eq_left htest, ite_eq_left hrank]
      have hterm : TerminalF5W24Spec u.pub (V2.Prover7.terminal (Wire.statement pay).statement) :=
        payment_terminal u.pub (Wire.statement pay).statement hmatch hvalid_pub htrans
      let pref_sl : Slice U8 := alloc.vec.Vec.deref (cut (frame b x y z_mp))
      have hflen : (frame b x y z_mp).length = 64472 := frame_length_eq b x y z_mp hb_len hfit
      have hpref_bytes : ProverRefine2.bytes pref_sl.val = frame b x y z_mp := by
        dsimp only [pref_sl]
        rw [vec_deref_val_d, Fourteen.encoded, List.take_of_length_le (by rw [hflen])]
      have hpref_len : pref_sl.val.length = 64472 := by
        have h1 := congrArg List.length hpref_bytes
        simpa [ProverRefine2.bytes, hflen] using h1
      have hlive : Online.live e₀ W L i := live12_imp_live e₀ W L i hlive12
      have hcirc_v : circles e₀ z.1.1 ≠ none := by unfold d Trial.model at hcirc; exact hcirc
      have hW_eq : W = permSeed R3.FieldOrder.layout e₀ (Wire.statement pay).bytes
          (H (List.ofFn (Wire.statement pay).bytes.bytes)) H s := by
        unfold W bundle; rfl
      obtain ⟨out, hout_ok, hout_bytes⟩ := materials15_exact
        (pureDigest32 (block ∘ H)) () H ⟨fun _ => rfl, fun _ _ => rfl⟩
        halloc.reserve_eq isErr_proved V2.ProverRefine4.optionTry_ok
        u.pub pub_bytes (Wire.statement pay) s i hpub hpub_b_deref hterm
        t ht_norm (Helper3.rustActOf (Wire.statement pay).statement t) hv_pay
        W hW_eq L rfl hlive hcirc_v q hq hverd pref_sl hpref_len (hpref_bytes.trans hframe)
      obtain ⟨buf, cert, hints, hmat_ok, hcert_len, hhints_len, hout_val⟩ :=
        (V2.Coupling.Fifteen.certificate (s := pref_sl) (pureDigest32 (block ∘ H)) u.pub () out.val).mp ⟨out, hout_ok, rfl⟩
      refine ⟨b, x, y, z_mp, r, buf, cert, hints, hg_next, hb_len, hfit, hmat_ok, hcert_len, hhints_len, ?_⟩
      rw [← hout_bytes, hout_val]
      simp only [ProverRefine2.bytes, List.map_append]
      have hpb : List.map ProverRefine2.byte pref_sl.val = frame b x y z_mp := hpref_bytes
      rw [hpb]
    · rw [ite_eq_right hrank]
      exact hg_col_err hrank
  · rw [ite_eq_right htest]
    rw [hg_joint, decide_eq_false htest]

#print axioms openPinnedAt11_of_alloc
#print axioms shared_lo_points_inv_of_new
#print axioms trace24WF_and_rawRows_of_client
#print axioms decision15_arithmetic_exact

end V2.Coupling.Fifteen.Arith
