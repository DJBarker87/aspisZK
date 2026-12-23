import ArithCommit
import ArithTerminal
import Decision15

noncomputable section

open Lean in
partial def V2.Coupling.Fifteen.Arith.abstractHashArith (n : Name) (a b : Expr) :
    StateT (NameMap Bool) CoreM Unit := do
  if (← get).contains n then return
  let pub := privateToUserName n
  unless [`AspisV2Prover, `V2.Retry5, `V2.ProverRefine2, `V2.ProverRefine3,
      `V2.ProverRefine4, `V2.ProverRefine5, `V2.Prover9, `V2.Coupling.Fifteen.Arith].any (·.isPrefixOf pub) do return
  let rn := `OpenHash ++ n
  if (← getEnv).contains rn then
    modify (·.insert n true)
    return
  let info ← getConstInfo n
  let some val := info.value? (allowOpaque := true) | return
  modify (·.insert n false)
  for k in info.type.getUsedConstants ++ val.getUsedConstants do
    V2.Coupling.Fifteen.Arith.abstractHashArith k a b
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
open Lean in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let a := mkFVar (← mkFreshFVarId)
    let b := mkFVar (← mkFreshFVarId)
    let _ ← (V2.Coupling.Fifteen.Arith.abstractHashArith ``V2.Coupling.Fifteen.Arith.commit_helpers_exact a b).run {}

namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.R3.FieldOrder V2.Helper3 V2.MultiRho3
open aspis_core.field aspis_core.field.quintic
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] Concrete.freeMap

private theorem lt27 {α : Type} (a : Array α 27#usize) {n : ℕ} (h : n < 27) : n < a.val.length :=
  a.property.symm ▸ h
private theorem lt1024 {α : Type} (a : Array α 1024#usize) {n : ℕ} (h : n < 1024) : n < a.val.length :=
  a.property.symm ▸ h
private theorem lt10 {α : Type} (a : Array α 10#usize) {n : ℕ} (h : n < 10) : n < a.val.length :=
  a.property.symm ▸ h

/-- Every attempt live under `live12` (`Guard12` / `Decision15`) is also live under `Online.live`. -/
theorem live12_imp_live (e : Fin orderF ≃ F) (w : Coins) (l : Online.Log) (i : Fin 8)
    (h : R3.Stop12.live12 e w l i) : Online.live e w l i := h

private theorem traceStateRefines_of_noised
    (tr : Trace24) (hwf : Trace24WF tr) (t : IOP.Witness M) (x : V M 8246)
    (hnoised : ∀ c r, rawRows tr c r = (t + freeMap x) c (Payment.rowOrder r)) :
    TraceStateRefines tr.state (Payment.base (realTrace t x 0)) := by
  intro col hc
  refine ⟨hwf.1 col hc, fun row hr => ?_⟩
  have htc : traceCell tr col row =
      (tr.state.val[col]'(by rw [tr.state.property]; exact hc)).val[row]'(by rw [hwf.1 col hc]; exact hr) := by
    unfold traceCell
    rw [dite_eq_left hc]
    dsimp only
    have hget : ((tr.state.val[col]'(by rw [tr.state.property]; exact hc)).val[row]?) =
        some ((tr.state.val[col]'(by rw [tr.state.property]; exact hc)).val[row]'(by rw [hwf.1 col hc]; exact hr)) :=
      List.getElem?_eq_getElem (by rw [hwf.1 col hc]; exact hr)
    rw [hget]; rfl
  refine ⟨?_, ?_⟩
  · rw [← htc]; exact hwf.2.2 col row (Nat.lt_trans hc (by decide)) hr
  · have hraw := hnoised ⟨col, Nat.lt_trans hc (by decide)⟩ ⟨row, hr⟩
    unfold rawRows at hraw
    rw [htc] at hraw
    rw [hraw]
    unfold Payment.cell Payment.base realTrace
    have hbc : (baseCol ⟨col % 27, by omega⟩).val = col := by
      unfold baseCol; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
    rw [dite_eq_left (by rw [hbc]; omega)]
    apply congrArg (algebraMap M F)
    have hcol_eq : (⟨(baseCol ⟨col % 27, by omega⟩).val, by rw [hbc]; omega⟩ : Fin 27) =
        ⟨col, Nat.lt_trans hc (by decide)⟩ := Fin.ext (by dsimp only; exact hbc)
    have hrow_eq : (⟨row % 1024, by omega⟩ : Fin 1024) = ⟨row, hr⟩ := Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt hr)
    rw [hcol_eq, hrow_eq]
    have hro : Payment.rowOrder ⟨row, hr⟩ = Payment.perm (Payment.number.symm ⟨row, hr⟩) := rfl
    rw [← hro]
    exact add_comm (t ⟨col, Nat.lt_trans hc (by decide)⟩ (Payment.rowOrder ⟨row, hr⟩))
      (freeMap x ⟨col, Nat.lt_trans hc (by decide)⟩ (Payment.rowOrder ⟨row, hr⟩))

/-- Complete Stage-1 + Stage-2 exact reduction under `OpenHash` for EVERY live attempt `i : Fin 8`
on ANY canonical valid payment input (both `Withdrawal` and `PrivateTransfer`):
- If `(Trial.model e₀ Trial.Domain.node (challenges (replies L i))).circle = none`,
  `checkpoint H pub tr s lo hi i = .ok (.Err .Rejected)` (discharging Branch 1 of `Decision15.arithmetic`)
  and `trial H pub tr s lo hi i = .ok (.Err .Rejected)`.
- Otherwise, `∃ u : HelpersIn, ∃ o : OpeningIn`, reducing `checkpoint` directly to
  `OpenHash.AspisV2Prover.prove_openingGate` and `trial` directly to
  `OpenHash.AspisV2Prover.f5w24_prover.prove_opening` on exact Stage-1 & Stage-2 invariants. -/
theorem attempt_to_opening_exact
    (H : V2.MultiRho3.Hash)
    (lib : V2.Prover11.PinnedAt11 (block ∘ H))
    (pub : PairForestTerminalStatement24) (pub_bytes : alloc.vec.Vec U8)
    (a : Online.Input) (s : Digest) (i : Fin 8)
    (hpub : pub.encode_public_bytes = Result.ok (.Ok pub_bytes))
    (hpub_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn a.bytes.bytes)
    (fp : a.bytes.fingerprints = pinnedFingerprints)
    (hmatch : V2.Prover8.Term.StatementMatch pub a.statement)
    (hvalid_pub : PaymentPublic24Valid pub.payment)
    (htrans_ok : V2.Prover8.Term.TransitionOK pub)
    (hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf a.statement = aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf a.statement = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)
    (happ : a.statement.appendIndex = pub.transition.live_snapshot.next_pair_index.val)
    (tr : Trace24) (hwf : Trace24WF tr)
    (hv : ValidPayment a (Wire.Attempted.coeffWitness (logicalRows (cleanRows (rawRows tr))))
      (V2.Helper3.rustActOf a.statement (Wire.Attempted.coeffWitness (logicalRows (cleanRows (rawRows tr))))))
    (lo hi : f5w24_prover.SharedLoPoints) (hlo : SharedLoPointsInv 1024 lo)
    (hlive12 :
      let t := Wire.Attempted.coeffWitness (logicalRows (cleanRows (rawRows tr)))
      let req : Online.Request := ⟨a.bytes, realArith e₀ a t (V2.Helper3.rustActOf a.statement t)⟩
      let W := bundle H s e₀ R3.FieldOrder.layout req
      let L := MultiRho3.logOf e₀ H req W
      R3.Stop12.live12 e₀ W L i) :
    let t := Wire.Attempted.coeffWitness (logicalRows (cleanRows (rawRows tr)))
    let actOf := V2.Helper3.rustActOf a.statement t
    let req : Online.Request := ⟨a.bytes, realArith e₀ a t actOf⟩
    let W := bundle H s e₀ R3.FieldOrder.layout req
    let L := MultiRho3.logOf e₀ H req W
    let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
    let rawP := replies L i
    let z := challenges rawP
    let pts := Wire.points e₀ z
    ((Trial.model e₀ Trial.Domain.node z).circle = none →
      checkpoint H pub tr s lo hi i = Result.ok (.Err verifier.Error.Rejected) ∧
      trial H pub tr s lo hi i = Result.ok (.Err verifier.Error.Rejected)) ∧
    ((Trial.model e₀ Trial.Domain.node z).circle ≠ none →
      ∃ (u : HelpersIn) (o : OpeningIn),
        checkpoint H pub tr s lo hi i =
          OpenHash.AspisV2Prover.prove_openingGate (host H) (fast H) (pureDigest32 (block ∘ H))
            pub () true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc
            o.c2 o.a1 o.a2 o.sem o.state o.alpha o.z0 o.z1 o.z2 ∧
        trial H pub tr s lo hi i =
          OpenHash.AspisV2Prover.f5w24_prover.prove_opening (host H) (fast H) (pureDigest32 (block ∘ H))
            pub () true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc
            o.c2 o.a1 o.a2 o.sem o.state o.alpha o.z0 o.z1 o.z2 ∧
        u.salt1 = rowBlk H a.bytes s i 7 ∧
        u.salt2 = rowBlk H a.bytes s i 8 ∧
        u.salt3 = rowBlk H a.bytes s i 9 ∧
        TreeCommitted (block ∘ H) (c1LeafDigest (block ∘ H) u.salt1 (c1Col32 u.coeffs u.dc)) u.c1 ∧
        TreeCommitted (block ∘ H) (c2LeafDigest (block ∘ H) u.salt2 (c2Col10 o.a1 o.a2)) o.c2 ∧
        (∀ (c : Fin 27) (j : Fin 1024),
          CanonM31 ((u.coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024, CanonF (u.dc.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024, CanonF (o.a1.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024, CanonF (o.a2.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ (c : Fin 27) (j : Fin 1024),
          absM31 ((u.coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt)) =
            coeffs (freeMap (X (layout raw)) + t) c j) ∧
        (∀ j : Fin 1024,
          jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 0 j) =
            absF (o.a1.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024,
          jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 1 j) =
            absF (o.a2.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024,
          jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 2 j) =
            absF (u.dc.val[j.val]'(lt1024 _ j.isLt))) ∧
        o.sem.val.length = 8024 ∧
        ProverRefine2.bytes o.sem.val = octets (root L i 0) ++ Wire.semantic L i ∧
        o.state = block (rawP 131) ∧
        (∀ m : Fin 10, CanonF (o.alpha.val[m.val]'(lt10 _ m.isLt))) ∧
        (∀ m : Fin 10, absF (o.alpha.val[m.val]'(lt10 _ m.isLt)) = pts.x m) ∧
        OnCircleF (pts.t 0) o.z0 ∧ OnCircleF (pts.t 1) o.z1 ∧ OnCircleF (pts.t 2) o.z2) := by
  intro t actOf req W L raw rawP z pts
  have hlive : Online.live e₀ W L i := live12_imp_live e₀ W L i hlive12
  have hok : (MultiRho3.permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s).ok i = true :=
    hlive.1
  have husable : usable e₀ (layout raw) := usable_of_ok H a.bytes s i hok
  obtain ⟨u, hbh, hs1, hs2, hs3, henc, hwf_u, hnoised_u, hcells, hdc_eq, hcanon_dp, hpad_z, hc1_comm, htry_eq⟩ :=
    beforeHelpers_of_ok H a.bytes s i lib pub pub_bytes hpub hpub_bytes fp tr hwf lo hi hlo hok
  obtain ⟨hd_exact, hh1_exact, hh2_exact⟩ :=
    beforeHelpers_exact_d_pad H a.bytes s i lib pub pub_bytes hpub hpub_bytes fp tr hwf lo hi hok u hbh
  have hlib := V2.Prover11.old lib
  have hterm : TerminalF5W24Spec pub (V2.Prover7.terminal a.statement) :=
    V2.Prover8.Term.payment_terminal pub a.statement hmatch hvalid_pub htrans_ok
  have hWe : (permSeed R3.FieldOrder.layout e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s).expansion i = layout raw := rfl
  have hnoised_u' : ∀ c r, rawRows u.noised c r = (t + freeMap (X (layout raw))) c (Payment.rowOrder r) := by
    intro c r; rw [hnoised_u c r, hWe]
  have hnoised_comm : ∀ c r, rawRows u.noised c r = (freeMap (X (layout raw)) + t) c (Payment.rowOrder r) := by
    intro c r
    rw [hnoised_u' c r]
    exact add_comm (t c (Payment.rowOrder r)) (freeMap (X (layout raw)) c (Payment.rowOrder r))
  have htr_ref : TraceStateRefines u.noised.state (Payment.base (realTrace t (X (layout raw)) 0)) :=
    traceStateRefines_of_noised u.noised hwf_u t (X (layout raw)) hnoised_u'
  have hbase_r : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((u.base.val[l.val]'(by rw [u.base.property]; exact l.isLt)).val[j.val]'(by
        rw [(u.base.val[l.val]'(by rw [u.base.property]; exact l.isLt)).property]; exact j.isLt)) := by
    intro l j; rw [(hcells l.val l.isLt j).1]; exact hwf_u.2.2 l.val j.val l.isLt j.isLt
  have hbase_c : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((u.coeffs.val[l.val]'(by rw [u.coeffs.property]; exact l.isLt)).val[j.val]'(by
        rw [(u.coeffs.val[l.val]'(by rw [u.coeffs.property]; exact l.isLt)).property]; exact j.isLt)) := by
    intro l j; rw [(hcells l.val l.isLt j).2]; exact hwf_u.2.2 l.val (Payment.swapDigits j).val l.isLt (Payment.swapDigits j).isLt
  have hd_c : ∀ j : Fin 1024, CanonF (u.dc.val[j.val]'(by rw [u.dc.property]; exact j.isLt)) := by
    intro j; rw [hdc_eq j]; exact (hcanon_dp (Payment.swapDigits j).val (Payment.swapDigits j).isLt).1
  have hbase_row : ∀ (c : Fin 27) (r : Fin 1024),
      absM31 ((u.base.val[c.val]'(by rw [u.base.property]; exact c.isLt)).val[r.val]'(by
        rw [(u.base.val[c.val]'(by rw [u.base.property]; exact c.isLt)).property]; exact r.isLt)) =
        (freeMap (X (layout raw)) + t) c (Payment.rowOrder r) := by
    intro c r; rw [(hcells c.val c.isLt r).1]; exact hnoised_comm c r
  have hbase_perm : ∀ (c : Fin 27) (j : Fin 1024),
      (u.coeffs.val[c.val]'(by rw [u.coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(u.coeffs.val[c.val]'(by rw [u.coeffs.property]; exact c.isLt)).property]; exact j.isLt) =
      (u.base.val[c.val]'(by rw [u.base.property]; exact c.isLt)).val[(Payment.swapDigits j).val]'(by
        rw [(u.base.val[c.val]'(by rw [u.base.property]; exact c.isLt)).property]; exact (Payment.swapDigits j).isLt) := by
    intro c j; rw [(hcells c.val c.isLt j).2, (hcells c.val c.isLt (Payment.swapDigits j)).1]
  have hpub_b' : ProverRefine2.bytes u.encoded.val = List.ofFn a.bytes.bytes := by
    rw [henc]; exact (congrArg ProverRefine2.bytes (Slice.from_val _ _).symm).trans hpub_bytes
  have hopt : OptionTrySpec := by
    refine ⟨?_, ?_, ?_⟩
    · intro T x
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or_some,
        bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    · intro T
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or_none,
        bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    · intro T
      simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.option.Option.ok_or_none, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  have hch := _root_.OpenHash.V2.Coupling.Fifteen.Arith.commit_helpers_exact (host H) (fast H)
    (pureDigest32 (block ∘ H)) () H (V2.Prover9.openJoint H)
    hopt hlib.reserve_eq hlib.truncate_eq hlib.clear_eq hlib.rev32_eq hlib.rev8_eq (fun _ => rfl)
    pub a s i t hv hvar happ hterm W rfl husable L rfl hlive lo hi hlo u.salt3 u.c1 u.coeffs u.dc
    hc1_comm hbase_c hd_c u.encoded hpub_b' u.noised htr_ref u.base u.d u.pad1 u.pad2
    hbase_r (fun j => (hcanon_dp j.val j.isLt).1)
    (fun r hr => (hcanon_dp r hr).2.1) (fun r hr => (hcanon_dp r hr).2.2)
    (fun r hr ha => (hpad_z r hr ha).1) (fun r hr ha => (hpad_z r hr ha).2)
    (fun c r => hbase_row c r) hbase_perm hd_exact hdc_eq
    (fun r hr => by
      have h1 := hh1_exact r
      rw [ite_eq_right (by rw [hr]; decide)] at h1
      exact h1)
    (fun r hr => by
      have h2 := hh2_exact r
      rw [ite_eq_right (by rw [hr]; decide)] at h2
      exact h2)
  have hcp_step : checkpoint H pub tr s lo hi i =
      OpenHash.AspisV2Prover.commit_helpersGate (host H) (fast H) (pureDigest32 (block ∘ H))
        pub () true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2 := by
    unfold checkpoint
    rw [OpenHash.AspisV2Prover.attemptGate_eq_bind_beforeHelpers, hbh, bind_ok]
  have hcp_open := hcp_step.trans
    (OpenHash.AspisV2Prover.commitHelpersGate_eq_bind_beforeOpening (host H) (fast H) (pureDigest32 (block ∘ H))
      pub () true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2)
  have htr_step : trial H pub tr s lo hi i =
      OpenHash.AspisV2Prover.f5w24_prover.commit_helpers (host H) (fast H) (pureDigest32 (block ∘ H))
        pub () true lo hi u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2 :=
    htry_eq
  have hcirc_eq : (Trial.model e₀ Trial.Domain.node z).circle = circles e₀ z.1.1 := rfl
  rw [hcirc_eq]
  constructor
  · intro hnone
    obtain ⟨hbo, hch_err⟩ := hch.1 hnone
    rw [← hs1, ← hs2] at hbo hch_err
    exact ⟨by rw [hcp_open, hbo, bind_ok], by rw [htr_step, hch_err]⟩
  · intro hne
    obtain ⟨o, hbo, hch_ok, hc2_comm, ha1_c, ha2_c, hj0, hj1, hsem_len, hsem_b, hst, hα_c, hα_pts, hon0, hon1, hon2⟩ :=
      hch.2 hne
    rw [← hs1, ← hs2] at hbo hch_ok
    rw [← hs2] at hc2_comm
    have hcoeff_m : ∀ (c : Fin 27) (j : Fin 1024),
        absM31 ((u.coeffs.val[c.val]'(by rw [u.coeffs.property]; exact c.isLt)).val[j.val]'(by
          rw [(u.coeffs.val[c.val]'(by rw [u.coeffs.property]; exact c.isLt)).property]; exact j.isLt)) =
          coeffs (freeMap (X (layout raw)) + t) c j := by
      intro c j
      rw [hbase_perm c j, hbase_row c (Payment.swapDigits j)]
      have hro : Payment.rowOrder (Payment.swapDigits j) = Payment.number.symm j := by
        apply Payment.number.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        rw [Payment.rowNumber]; exact congrArg Fin.val (Payment.involution j)
      rw [hro]; rfl
    have hj2 : ∀ j : Fin 1024,
        jointVec e₀ (layout raw) (actOf (X (layout raw)) (copyCh e₀ rawP)) (atCol 2 j) =
          absF (u.dc.val[j.val]'(by rw [u.dc.property]; exact j.isLt)) := fun j =>
      jointVec_block2_eq_dc H a.bytes s i husable u.d u.dc hd_exact hdc_eq _ j
    exact ⟨u, o,
      by rw [hcp_open, hbo, bind_ok],
      by rw [htr_step, hch_ok],
      hs1, hs2, hs3,
      by rw [hs1]; exact hc1_comm,
      hc2_comm, hbase_c, hd_c, ha1_c, ha2_c, hcoeff_m, hj0, hj1, hj2,
      hsem_len, hsem_b, hst, hα_c, hα_pts, hon0, hon1, hon2⟩

#print axioms live12_imp_live
#print axioms attempt_to_opening_exact
end V2.Coupling.Fifteen.Arith
