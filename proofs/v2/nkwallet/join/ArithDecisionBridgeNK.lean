import nkwallet.join.ArithOpeningNK
import nkwallet.join.ArithReplayNK
import nkwallet.join.Bytes15NK
import nkwallet.join.Client15NK
import nkwallet.join.Decision15NK
import nkwallet.arith.ArithDecisionNK
import ArithPublicBytes
import ArithStdLib
import ArithMaskBridge

/-!
# V2-PIN-8 Per-Attempt Arithmetic Agreement Bridge (`ArithDecisionBridgeNK`)

Ports `docs/v2-128/arith/ArithDecision.lean` to V2-PIN-8 (`AspisV2ProverPin8`, `OpenHashPin8`,
`V2.Coupling.NK.Fifteen.arithmetic`, `FieldOrderNK.layoutNK`, `V2.Sound.IOP.Payment.NKCopy.relationNK`,
`V2Model.NK.Privacy.fourNK`, `V2.NKWallet.Mask.GuardSZ.rank12NK`):
- Abstracts `host_hashv` and `sha256_fast.sha256` from `ArithOpeningNK.attempt_to_gate_exact_nk`
  into `OpenHashPin8`, reusing `OpenHashPin8.AspisV2ProverPin8.prove_f5w24_attemptGate` from
  `Ranks15NK`.
- Proves `decision15_arithmetic_exact_nk`: under `HonestDeviceAllocationsNK lo hi`,
  `TransitionOK u.pub`, `pay.fingerprints = pinnedFingerprints`, and `Client.build`'s public-byte
  and trace equations, `V2.Coupling.NK.Fifteen.arithmetic` holds deterministically on every live
  attempt `i : Fin 8` under `FieldOrderNK.layoutNK`.
-/

noncomputable section

open Lean AspisV2Prover in
partial def V2.NKWallet.Join.ArithDecisionBridgeNK.abstractHashArithNK (n : Name) (a b : Expr) :
    StateT (NameMap Bool) CoreM Unit := do
  if (← get).contains n then return
  let pub := privateToUserName n
  unless [`AspisV2ProverPin8, `AspisV2Prover, `V2.Retry5, `V2.Retry5.NK,
      `V2.ProverRefine2, `V2.ProverRefine2.NK, `V2.ProverRefine3, `V2.ProverRefine3.NK,
      `V2.ProverRefine4, `V2.ProverRefine5, `V2.Prover7, `V2.Prover8, `V2.Prover9,
      `V2.Prover10, `V2.Prover11, `V2.Coupling.Fifteen.Arith,
      `V2.NKWallet.Arith, `V2.NKWallet.Join].any (·.isPrefixOf pub) do return
  let rn := `OpenHashPin8 ++ n
  if (← getEnv).contains rn then
    modify (·.insert n true)
    return
  let info ← getConstInfo n
  let some val := info.value? (allowOpaque := true) | return
  modify (·.insert n false)
  for k in info.type.getUsedConstants ++ val.getUsedConstants do
    V2.NKWallet.Join.ArithDecisionBridgeNK.abstractHashArithNK k a b
  let seen ← get
  let hostName := ``aspis_prover.host_hashv
  let fastName := ``speed_kernels.sha256_fast.sha256
  let rewrite (e : Expr) := e.replace fun
    | .const k us =>
      if k == hostName then some a else if k == fastName then some b
      else if seen.find? k == some true then some (mkApp2 (.const (`OpenHashPin8 ++ k) us) a b)
      else none
    | .proj k i v =>
      if k == `V2.Prover9.Joint then some (.proj (`OpenHashPin8 ++ k) i v) else none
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
    let _ ← (V2.NKWallet.Join.ArithDecisionBridgeNK.abstractHashArithNK
      ``V2.NKWallet.Join.ArithOpeningNK.attempt_to_gate_exact_nk a b).run {}

namespace V2.NKWallet.Join.ArithDecisionBridgeNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.Prover8.Term
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen.Arith V2.Coupling.R3 V2.MultiRho3
open V2.Coupling.NK V2.Coupling.NK.Fourteen V2.Coupling.NK.Fifteen
open V2.Coupling.NK.R3.Stop12
open V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Arith V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Mask.HeaderTransport
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK
open V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.ArithTerminalNK
open V2.NKWallet.Join.ArithOpeningNK V2.NKWallet.Join.ArithReplayNK
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

theorem openJointNK (H : MultiRho3.Hash) :
    _root_.OpenHashPin8.V2.Prover9.Joint (V2.Coupling.NK.host H) (V2.Coupling.NK.fast H)
      (V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)) ()
      (V2.Coupling.NK.block ∘ H) :=
  ⟨V2.ProverRefine2.NK.pureDigest32_spec _, fun _ => rfl⟩

theorem legacyGeometry_of_alloc_nk {lo hi : SharedLoPoints}
    (halloc : HonestDeviceAllocationsNK lo hi) :
    LegacyGeometry := by
  apply V2.Prover9.Fill.legacyGeometry_of_counts
  obtain ⟨links, hl, _⟩ := V2.Prover11.schedule halloc.reserve_eq
  obtain ⟨cells, hc, l⟩ := V2.Prover11.count_all iteratorAny_proved 16 0 (alloc.vec.Vec.new _) rfl
    (by simp) V2.Prover11.free_total
  obtain ⟨v, hv, eq⟩ := V2.Prover11.raw halloc.reserve_eq
  obtain ⟨s, d, n, m⟩ := V2.Prover11.sort_dedup sliceSortUnstableU16_proved vecDedup16_proved v
  let z := V2.Prover11.unique (alloc.vec.Vec.mk (V2.Prover11.sorted v.slice))
  have p : z.val.Perm V2.Prover11.ids := by
    apply (List.perm_ext_iff_of_nodup n
      (V2.Prover11.isSorted.imp (S := fun a b => a ≠ b) (by intro a b h e; subst a; exact Nat.lt_irrefl _ h))).mpr
    intro x
    rw [m, eq, V2.Prover11.same]
  have ord : z.val.Pairwise (fun a b => a.val < b.val) := by
    unfold z V2.Prover11.unique
    rw [alloc.vec.Vec.from_val]
    exact V2.Prover11.strict _ (V2.Prover11.sorted_ok v.slice).2
  have ez : z.val = V2.Prover11.ids :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ l r => False.elim (lt_asymm l r)) ord V2.Prover11.isSorted p
  have sn : V2.Prover11.ids.Nodup :=
    V2.Prover11.isSorted.imp (by intro a b h e; subst a; exact Nat.lt_irrefl _ h)
  have ed : (alloc.vec.Vec.deref z).val = V2.Prover11.ids :=
    (V2.ProverRefine4.vec_deref_val z).trans ez
  obtain ⟨a, ha, ia⟩ := V2.Prover11.flag_count (alloc.vec.Vec.deref z) (ed ▸ V2.Prover11.id_count)
    (by rw [ed]; exact V2.Prover11.size_bound) (by rw [ed]; exact sn)
  refine ⟨⟨cells, ?_, l⟩, a, ?_, ia⟩
  · unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1
    rw [hl, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS
    exact (congrArg (fun r => Aeneas.Std.bind r (fun c => Result.ok (core.result.Result.Ok c))) hc).trans
      (bind_ok _ _)
  · exact (V2.Prover10.active_iff a).mpr ⟨v, _, z, hv, s, d, ha⟩

private theorem trace24WF_and_rawRows_of_client_nk' (u : V2.Coupling.NK.InputPair) (rows : V2.Coupling.R3.Witness.Rows)
    (hcols : ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (V2.Coupling.NK.Fifteen.Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = rows c r) :
    Trace24WF u.trace ∧ rawRows u.trace = rows := by
  have h := trace24WF_and_rawRows_of_client_nk ⟨u.pub, u.trace⟩ rows (fun c => by
    have hc := hcols c
    refine ⟨hc.1, fun r => hc.2 r⟩)
  exact ⟨h.1, h.2.1⟩

private theorem frame_length_eq_nk (b x y z : alloc.vec.Vec U8)
    (hb : b.val.length = 32440) (hf : V2.Coupling.NK.Fifteen.fit x y z) :
    (V2.Coupling.NK.Fifteen.frame b x y z).length = 64472 := by
  have hpad : ∀ (v : alloc.vec.Vec U8) (k : ℕ), v.val.length ≤ 32 * k →
      (V2.Coupling.NK.Fifteen.padded v k).length = 32 * k := by
    intro v k hk
    unfold V2.Coupling.NK.Fifteen.padded
    rw [List.length_append, ProverRefine2.bytes, List.length_map, List.length_replicate]
    omega
  unfold V2.Coupling.NK.Fifteen.frame
  rw [List.length_append, List.length_append, List.length_append,
      ProverRefine2.bytes, List.length_map, hb,
      hpad x 347 hf.1, hpad y 347 hf.2.1, hpad z 307 hf.2.2]

private theorem rustVariantOf_of_statementMatch_nk (pub : PairForestTerminalStatement24) (s : Payment.Statement)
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

private theorem vec_deref_val_dnk (v : alloc.vec.Vec U8) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

attribute [local irreducible] checkpoint V2.Coupling.NK.Fifteen.joint V2.Coupling.NK.Fifteen.columns
  Wire.encode logOfNK log12 realArithNK V2.Cost2.v2EquivF_comp Wire.Attempted.coeffWitness
  Helper3NK.rustActOfNK V2.Coupling.NK.Fifteen.bundle live12
  V2.ZK5.Honest.Trial.pointsOf V2.ZK5.Honest.Trial.Domain.node V2.ZK5.Honest.Trial.model
  V2.NKWallet.Mask.GuardSZ.rank12NK
  _root_.OpenHashPin8.AspisV2ProverPin8.prove_f5w24_attemptGate

/-- Complete V2-PIN-8 per-attempt arithmetic agreement theorem (`V2.Coupling.NK.Fifteen.arithmetic`):
under `HonestDeviceAllocationsNK lo hi`, `TransitionOK u.pub`, `pay.fingerprints = pinnedFingerprints`,
and `Client.build`'s public-byte and trace equations, the translated PIN-8 prover agrees
deterministically with the split-key balanced model on every live attempt `i : Fin 8` under
`FieldOrderNK.layoutNK`. -/
theorem decision15_arithmetic_exact_nk
    (D : Geometry M F G)
    (pay : Wire.PublicPayment)
    (fp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (V2.Sound.IOP.Payment.baseNK (Wire.statement pay).statement D))
    (u : V2.Coupling.NK.InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (V2.Coupling.NK.Fifteen.Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (halloc : HonestDeviceAllocationsNK lo hi)
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive12 :
      let a_rows : V2.Coupling.R3.Witness.Rows := fun c r => valid.1 c (Payment.number.symm r)
      let b_rows := V2.Coupling.R3.Witness.logical (cleanNK a_rows)
      let t := Wire.Attempted.coeffWitness b_rows
      let req : Online.Request := ⟨(Wire.statement pay).bytes,
        realArithNK e₀ (Wire.statement pay) t (Helper3NK.rustActOfNK (Wire.statement pay).statement t)⟩
      let W := V2.Coupling.NK.Fifteen.bundle H s e₀ layoutNK req
      let L := log12 e₀ req W H
      live12 e₀ W L i) :
    let a_rows : V2.Coupling.R3.Witness.Rows := fun c r => valid.1 c (Payment.number.symm r)
    let b_rows := V2.Coupling.R3.Witness.logical (cleanNK a_rows)
    let t := Wire.Attempted.coeffWitness b_rows
    let req : Online.Request := ⟨(Wire.statement pay).bytes,
      realArithNK e₀ (Wire.statement pay) t (Helper3NK.rustActOfNK (Wire.statement pay).statement t)⟩
    V2.Coupling.NK.Fifteen.arithmetic H u.pub u.trace s lo hi e₀ layoutNK req i := by
  intro a_rows b_rows t req
  obtain ⟨pub_bytes, hpub, hpub_b⟩ := hpub_ex
  have hpub_b_deref : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn (Wire.statement pay).bytes.bytes := by
    rw [vec_deref_val_dnk]; exact hpub_b
  obtain ⟨hvalid_pub, hmatch⟩ := public_bytes_decode u.pub pay pub_bytes hpub hpub_b
  have hvar := rustVariantOf_of_statementMatch_nk u.pub (Wire.statement pay).statement hmatch
  have happ : (Wire.statement pay).statement.appendIndex = u.pub.transition.live_snapshot.next_pair_index.val :=
    hmatch.append_index.symm
  obtain ⟨hwf, hraw⟩ := trace24WF_and_rawRows_of_client_nk' u a_rows hcols
  obtain ⟨hlo, hhi⟩ := shared_lo_points_inv_of_new_nk halloc.shared_lo_1024 halloc.shared_lo_256
  have hb_eq : logicalRows (cleanRowsNK (rawRows u.trace)) = b_rows := by
    rw [hraw, cleanRowsNK_eq_cleanNK]; rfl
  have ht_eq : Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows u.trace))) = t := by
    rw [hb_eq]
  have hdec : V2.Coupling.R3.Witness.logical a_rows = valid.1 := by
    funext c r; simp only [V2.Coupling.R3.Witness.logical, a_rows, Equiv.symm_apply_apply]
  let hvb : ValidTrace (V2.Sound.IOP.Payment.baseNK (Wire.statement pay).statement D) :=
    ⟨b_rows, (validityNK D a_rows (Wire.statement pay).statement).mpr (by rw [hdec]; exact valid.2)⟩
  have ht_norm : normalNK t := normalisedNK a_rows
  have hv_pay : ValidPaymentRowsNK (Wire.statement pay).statement t
      (Helper3NK.rustActOfNK (Wire.statement pay).statement t) :=
    validPaymentRowsNK_of_valid_nk (Wire.statement pay).statement D hvb
  have hfp : (Wire.statement pay).bytes.fingerprints = pinnedFingerprints := fp
  have hterm : TerminalF5W24SpecNK u.pub (ArithCommitLogNK.terminalNK (Wire.statement pay).statement) :=
    payment_terminal_nk u.pub pay.data hmatch hvalid_pub htrans
  have hlog12_eq : ∀ W, log12 e₀ req W H = logOfNK e₀ (pin8Oracle H) req W := fun _ => by
    unfold log12; rfl
  have hW_eq : V2.Coupling.NK.Fifteen.bundle H s e₀ layoutNK req =
      permSeed layoutNK e₀ (Wire.statement pay).bytes (H (List.ofFn (Wire.statement pay).bytes.bytes)) H s := by
    unfold V2.Coupling.NK.Fifteen.bundle; rfl
  have hlive' :
      let t' := Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows u.trace)))
      let req' : Online.Request := ⟨(Wire.statement pay).bytes,
        realArithNK e₀ (Wire.statement pay) t' (Helper3NK.rustActOfNK (Wire.statement pay).statement t')⟩
      let W' := permSeed layoutNK e₀ (Wire.statement pay).bytes (H (List.ofFn (Wire.statement pay).bytes.bytes)) H s
      let L' := logOfNK e₀ (pin8Oracle H) req' W'
      live12 e₀ W' L' i := by
    dsimp only; rw [ht_eq, ← hW_eq, ← hlog12_eq]; exact hlive12
  have hgate := _root_.OpenHashPin8.V2.NKWallet.Join.ArithOpeningNK.attempt_to_gate_exact_nk
    (V2.Coupling.NK.host H) (V2.Coupling.NK.fast H)
    (V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)) ()
    H (openJointNK H)
    arrayLess_proved contains_proved halloc.fresh_eq zeroizing_proved
    halloc.box_eq V2.ProverRefine4.optionTry_ok halloc.reserve_eq
    truncate_proved clear_proved sort32_proved dedup32_proved
    reverse32_proved reverse8_proved (fun _ => rfl) (legacyGeometry_of_alloc_nk halloc)
    u.pub pub_bytes (Wire.statement pay) s i hpub hpub_b_deref hfp
    hvar happ hterm u.trace hwf
    (by rw [ht_eq]; exact ht_norm) (by rw [ht_eq]; exact hv_pay) lo hi hlo hhi hlive'
  dsimp only at hgate
  rw [ht_eq, ← hW_eq, ← hlog12_eq] at hgate
  let W := V2.Coupling.NK.Fifteen.bundle H s e₀ layoutNK req
  let L := log12 e₀ req W H
  let z := challenges (replies L i)
  let d := V2.ZK5.Honest.Trial.model e₀ V2.ZK5.Honest.Trial.Domain.node
  let pt5 := V2.ZK5.Honest.Trial.pointsOf e₀ V2.ZK5.Honest.Trial.Domain.node (V2.ZK5.Honest.Trial.remaining z)
  have hcp_eq : checkpoint H u.pub u.trace s lo hi i =
      _root_.OpenHashPin8.AspisV2ProverPin8.prove_f5w24_attemptGate
        (V2.Coupling.NK.host H) (V2.Coupling.NK.fast H)
        (V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)) u.pub u.trace lo hi ()
        (V2.Coupling.block (MultiRho3.attemptSeed H s i)) := by
    unfold checkpoint; rfl
  unfold V2.Coupling.NK.Fifteen.arithmetic
  dsimp only
  by_cases hcirc : (d z).circle = none
  · rw [ite_eq_left hcirc, hcp_eq]; exact hgate.1 hcirc
  rw [ite_eq_right hcirc]
  by_cases hscan : (d z).scan = none
  · rw [ite_eq_left hscan, hcp_eq]; exact hgate.2.1 hcirc hscan
  rw [ite_eq_right hscan]
  have hchoose_ne : chooseSet z.1.2 ≠ none := by unfold d V2.ZK5.Honest.Trial.model at hscan; exact hscan
  obtain ⟨q0, hq0⟩ := Option.ne_none_iff_exists'.mp hchoose_ne
  obtain ⟨g, hg_cp, hg_joint, hg_col_ok, hg_col_err, b, x, y, z_mp, r, hg_next, hb_len, hfit, hframe⟩ :=
    hgate.2.2 hcirc hscan q0 hq0
  refine ⟨g, hcp_eq.trans hg_cp, ?_⟩
  by_cases htest : V2.ZK5.StrictRank.basis e₀ z ∧ V2Model.NK.Privacy.fourNK (blocksNK pt5)
  · rw [ite_eq_left htest]
    refine ⟨by rw [hg_joint, decide_eq_true htest], ?_⟩
    by_cases hrank : V2.NKWallet.Mask.GuardSZ.rank12NK e₀ V2.ZK5.Honest.Trial.Domain.node z
    · rw [ite_eq_left hrank]
      refine ⟨hg_col_ok hrank, fun q hq => ?_⟩
      have hverd : verdict12 e₀ L i = Sum.inr (some z) := by
        unfold verdict12 V2.NKWallet.Mask.GuardSZ.check12NK
        dsimp only
        have hc' : (d z).circle ≠ none := hcirc
        have hs' : (d z).scan ≠ none := hscan
        simp only [d] at hc' hs'
        rw [ite_eq_right hc', ite_eq_right hs', ite_eq_left htest, ite_eq_left hrank]
      let pref_sl : Slice U8 := alloc.vec.Vec.deref (V2.Coupling.NK.Fourteen.cut (V2.Coupling.NK.Fifteen.frame b x y z_mp))
      have hflen : (V2.Coupling.NK.Fifteen.frame b x y z_mp).length = 64472 := frame_length_eq_nk b x y z_mp hb_len hfit
      have hpref_bytes : ProverRefine2.bytes pref_sl.val = V2.Coupling.NK.Fifteen.frame b x y z_mp := by
        dsimp only [pref_sl]
        rw [vec_deref_val_dnk, V2.Coupling.NK.Fourteen.encoded, List.take_of_length_le (by rw [hflen])]
      have hpref_len : pref_sl.val.length = 64472 := by
        have h1 := congrArg List.length hpref_bytes
        simpa [ProverRefine2.bytes, hflen] using h1
      have hcirc_v : circles e₀ z.1.1 ≠ none := by unfold d V2.ZK5.Honest.Trial.model at hcirc; exact hcirc
      obtain ⟨out, hout_ok, hout_bytes⟩ := materials15_exact_nk
        (V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)) () H
        ⟨fun _ => rfl, fun _ _ => rfl⟩
        halloc.reserve_eq isErr_proved V2.ProverRefine4.optionTry_ok
        u.pub pub_bytes (Wire.statement pay) s i hpub hpub_b_deref hterm
        t ht_norm (Helper3NK.rustActOfNK (Wire.statement pay).statement t) hv_pay
        W hW_eq L (hlog12_eq W) hlive12 hcirc_v q hq hverd pref_sl hpref_len (hpref_bytes.trans hframe)
      obtain ⟨buf, cert, hints, hmat_ok, hcert_len, hhints_len, hout_val⟩ :=
        (V2.Coupling.NK.Fifteen.certificate (s := pref_sl)
          (V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)) u.pub () out.val).mp ⟨out, hout_ok, rfl⟩
      refine ⟨b, x, y, z_mp, r, buf, cert, hints, hg_next, hb_len, hfit, hmat_ok, hcert_len, hhints_len, ?_⟩
      rw [← hout_bytes, hout_val]
      simp only [ProverRefine2.bytes, List.map_append]
      have hpb : List.map ProverRefine2.byte pref_sl.val = V2.Coupling.NK.Fifteen.frame b x y z_mp := hpref_bytes
      rw [hpb]
    · rw [ite_eq_right hrank]
      exact hg_col_err hrank
  · rw [ite_eq_right htest]
    rw [hg_joint, decide_eq_false htest]

#print axioms openJointNK
#print axioms legacyGeometry_of_alloc_nk
#print axioms decision15_arithmetic_exact_nk
end V2.NKWallet.Join.ArithDecisionBridgeNK
