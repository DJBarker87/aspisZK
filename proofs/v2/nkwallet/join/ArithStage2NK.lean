import nkwallet.join.ArithCommitNK
import nkwallet.join.ArithTerminalNK

/-!
# V2-PIN-8 Stage-1 + Stage-2 Exact Attempt Reduction (`ArithStage2NK`)

Composes `ArithPrefixNK.beforeHelpersNK_of_ok`, `ArithExactMasksNK.beforeHelpersNK_exact_d_pad`,
`ArithCommitNK.commit_helpers_exact_nk`, and `ArithGateSplitBridgeNK` to prove
`attempt_to_opening_exact_nk` on concrete `AspisV2ProverPin8.prove_f5w24_attemptGate` and
`AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt` under `V2.Prover9.Joint inst hash (block ∘ H)`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithStage2NK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith V2.Coupling.R3.FieldOrder V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open V2Model.NK.Rank
open V2.NKWallet.Arith V2.NKWallet.Arith.ProverLeaf
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.HeaderTransport
open V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.FieldOrderNK
open V2.NKWallet.Join.Helper3NK V2.NKWallet.Join.RealArithInstanceNK
open V2.NKWallet.Join.ArithPrefixNK V2.NKWallet.Join.ArithExactMasksNK
open V2.NKWallet.Join.ArithCommitNK
open aspis_core.field aspis_core.field.quintic
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] V2.NKWallet.Mask.RealArithNK.freeMapNK V2.NKWallet.Arith.freeMapNK
  realArithNK logOfNK jointVecNK

private theorem lt27 {α : Type} (a : Array α 27#usize) {n : ℕ} (h : n < 27) : n < a.val.length :=
  a.property.symm ▸ h
private theorem lt1024 {α : Type} (a : Array α 1024#usize) {n : ℕ} (h : n < 1024) : n < a.val.length :=
  a.property.symm ▸ h
private theorem lt10 {α : Type} (a : Array α 10#usize) {n : ℕ} (h : n < 10) : n < a.val.length :=
  a.property.symm ▸ h

private theorem traceStateRefines_of_noised_nk
    (tr : Trace24) (hwf : Trace24WF tr) (t : IOP.Witness M) (x : V M 8246)
    (hnoised : ∀ c r, rawRows tr c r = (t + V2.NKWallet.Mask.RealArithNK.freeMapNK x) c (Payment.rowOrder r)) :
    TraceStateRefines tr.state (Payment.base (V2.NKWallet.Arith.realTraceNK t x)) := by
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
    unfold Payment.cell Payment.base V2.NKWallet.Arith.realTraceNK
    have hbc : (baseCol ⟨col % 27, by omega⟩).val = col := by
      unfold baseCol; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
    rw [dite_eq_left (by rw [hbc]; omega)]
    apply congrArg (algebraMap M F)
    have hcol_eq : (⟨(baseCol ⟨col % 27, by omega⟩).val, by rw [hbc]; omega⟩ : Fin 27) =
        ⟨col, Nat.lt_trans hc (by decide)⟩ := Fin.ext (by dsimp only; exact hbc)
    have hrow_eq : (⟨row % 1024, by omega⟩ : Fin 1024) = ⟨row, hr⟩ :=
      Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt hr)
    rw [hcol_eq, hrow_eq]
    have hro : Payment.rowOrder ⟨row, hr⟩ = Payment.perm (Payment.number.symm ⟨row, hr⟩) := rfl
    rw [← hro, arith_freeMapNK_eq_mask_freeMapNK]
    exact add_comm (t ⟨col, Nat.lt_trans hc (by decide)⟩ (Payment.rowOrder ⟨row, hr⟩))
      (V2.NKWallet.Mask.RealArithNK.freeMapNK x ⟨col, Nat.lt_trans hc (by decide)⟩ (Payment.rowOrder ⟨row, hr⟩))

/-- Concrete V2-PIN-8 Stage-1 + Stage-2 exact reduction for EVERY live attempt `i : Fin 8`
under `V2.Prover9.Joint inst hash (V2.Coupling.block ∘ H)` and `LegacyGeometry`. -/
theorem attempt_to_opening_exact_nk {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : V2.MultiRho3.Hash) (hO : V2.Prover9.Joint inst hash (V2.Coupling.block ∘ H))
    (hless : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hfresh : FreshBTreeSetInsertSpec) (hwrap : ZeroizingSpec)
    (hbox : BoxArray27InitSpec) (hopt : OptionTrySpec)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hclr : VecClearSpec) (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (hdrop : CoreMemDropSpec) (hgeom : LegacyGeometry)
    (pub : PairForestTerminalStatement24) (pub_bytes : alloc.vec.Vec U8)
    (a : V2.ZK3.Campaign.Seeded.Online.Input) (s : Digest) (i : Fin 8)
    (hpub : pub.encode_public_bytes = Result.ok (.Ok pub_bytes))
    (hpub_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn a.bytes.bytes)
    (fp : a.bytes.fingerprints = pinnedFingerprints)
    (hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf a.statement = aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf a.statement = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)
    (happ : a.statement.appendIndex = pub.transition.live_snapshot.next_pair_index.val)
    (hterm : TerminalF5W24SpecNK pub (terminalNK a.statement))
    (tr : Trace24) (hwf : Trace24WF tr)
    (hv : ValidPaymentRowsNK a.statement (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr))))
      (Helper3NK.rustActOfNK a.statement (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr))))))
    (lo hi : f5w24_prover.SharedLoPoints) (hlo : SharedLoPointsInv 1024 lo)
    (hlive12 :
      let t := Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr)))
      let req : V2.ZK3.Campaign.Seeded.Online.Request := ⟨a.bytes, realArithNK e₀ a t (Helper3NK.rustActOfNK a.statement t)⟩
      let W := permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
      let L := logOfNK e₀ (pin8Oracle H) req W
      live12 e₀ W L i) :
    let t := Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr)))
    let actOf := Helper3NK.rustActOfNK a.statement t
    let req : V2.ZK3.Campaign.Seeded.Online.Request := ⟨a.bytes, realArithNK e₀ a t actOf⟩
    let W := permSeed layoutNK e₀ a.bytes (H (List.ofFn a.bytes.bytes)) H s
    let L := logOfNK e₀ (pin8Oracle H) req W
    let raw := fun k => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, k)
    let rawP := replies L i
    let z := challenges rawP
    let pts := pointsNK e₀ z
    let seed := V2.Coupling.block (MultiRho3.attemptSeed H s i)
    ((Trial.model e₀ Trial.Domain.node z).circle = none →
      AspisV2ProverPin8.prove_f5w24_attemptGate inst pub tr lo hi hash seed =
        Result.ok (.Err verifier.Error.Rejected) ∧
      AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt inst pub tr lo hi hash seed =
        Result.ok (.Err verifier.Error.Rejected)) ∧
    ((Trial.model e₀ Trial.Domain.node z).circle ≠ none →
      ∃ (u : HelpersIn) (o : OpeningIn),
        AspisV2ProverPin8.prove_f5w24_attemptGate inst pub tr lo hi hash seed =
          AspisV2ProverPin8.prove_openingGate inst pub hash true lo hi
            u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc
            o.c2 o.a1 o.a2 o.sem o.state o.alpha o.z0 o.z1 o.z2 ∧
        AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt inst pub tr lo hi hash seed =
          AspisV2ProverPin8.f5w24_prover.prove_opening inst pub hash true lo hi
            u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc
            o.c2 o.a1 o.a2 o.sem o.state o.alpha o.z0 o.z1 o.z2 ∧
        u.salt1 = rowBlk H a.bytes s i 7 ∧
        u.salt2 = rowBlk H a.bytes s i 8 ∧
        u.salt3 = rowBlk H a.bytes s i 9 ∧
        TreeCommitted (V2.Coupling.block ∘ H) (c1LeafDigest (V2.Coupling.block ∘ H) u.salt1 (c1Col32 u.coeffs u.dc)) u.c1 ∧
        TreeCommitted (V2.Coupling.block ∘ H) (c2LeafDigest (V2.Coupling.block ∘ H) u.salt2 (c2Col10 o.a1 o.a2)) o.c2 ∧
        (∀ (c : Fin 27) (j : Fin 1024),
          CanonM31 ((u.coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024, CanonF (u.dc.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024, CanonF (o.a1.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024, CanonF (o.a2.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ (c : Fin 27) (j : Fin 1024),
          absM31 ((u.coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt)) =
            V2.ZK3.Campaign.Seeded.Online.Wire.coeffs (V2.NKWallet.Mask.RealArithNK.freeMapNK (X (layoutNK raw)) + t) c j) ∧
        (∀ j : Fin 1024,
          jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ rawP)) (atCol 0 j) =
            absF (o.a1.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024,
          jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ rawP)) (atCol 1 j) =
            absF (o.a2.val[j.val]'(lt1024 _ j.isLt))) ∧
        (∀ j : Fin 1024,
          jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ rawP)) (atCol 2 j) =
            absF (u.dc.val[j.val]'(lt1024 _ j.isLt))) ∧
        o.sem.val.length = 8024 ∧
        ProverRefine2.bytes o.sem.val = octets (root L i 0) ++ Wire.semantic L i ∧
        o.state = V2.Coupling.block (rawP 131) ∧
        (∀ m : Fin 10, CanonF (o.alpha.val[m.val]'(lt10 _ m.isLt))) ∧
        (∀ m : Fin 10, absF (o.alpha.val[m.val]'(lt10 _ m.isLt)) = pts.x m) ∧
        OnCircleF (pts.t 0) o.z0 ∧ OnCircleF (pts.t 1) o.z1 ∧ OnCircleF (pts.t 2) o.z2) := by
  intro t actOf req W L raw rawP z pts seed
  have hok : W.ok i = true := hlive12.1
  have husable : usable e₀ (layoutNK raw) := usableNK_of_ok H a.bytes s i hok
  obtain ⟨u, hbh, hs1, hs2, hs3, henc, hwf_u, hnoised_u, hcells, hdc_eq, hcanon_dp, hpad_z, hc1_comm, htry_eq⟩ :=
    beforeHelpersNK_of_ok inst hash H ⟨hO.digest, hO.fast⟩ a.bytes s i
      hless hrc hfresh hwrap hbox htr htrunc hrev hrev8 hgeom
      pub pub_bytes hpub hpub_bytes fp tr hwf lo hi hlo hok
  obtain ⟨hd_exact, hh1_exact, hh2_exact⟩ :=
    beforeHelpersNK_exact_d_pad inst hash H hO.digest a.bytes s i
      hless hrc hfresh hwrap hgeom
      pub pub_bytes hpub hpub_bytes fp tr hwf lo hi hok u hbh
  have hWe : W.expansion i = layoutNK raw := rfl
  have hnoised_u' : ∀ c r, rawRows u.noised c r =
      (t + V2.NKWallet.Mask.RealArithNK.freeMapNK (X (layoutNK raw))) c (Payment.rowOrder r) := by
    intro c r; rw [hnoised_u c r, hWe]
  have hnoised_comm : ∀ c r, rawRows u.noised c r =
      (V2.NKWallet.Mask.RealArithNK.freeMapNK (X (layoutNK raw)) + t) c (Payment.rowOrder r) := by
    intro c r
    rw [hnoised_u' c r]
    exact add_comm (t c (Payment.rowOrder r))
      (V2.NKWallet.Mask.RealArithNK.freeMapNK (X (layoutNK raw)) c (Payment.rowOrder r))
  have htr_ref : TraceStateRefines u.noised.state (Payment.base (V2.NKWallet.Arith.realTraceNK t (X (layoutNK raw)))) :=
    traceStateRefines_of_noised_nk u.noised hwf_u t (X (layoutNK raw)) hnoised_u'
  have hbase_r : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((u.base.val[l.val]'(lt27 _ l.isLt)).val[j.val]'(lt1024 _ j.isLt)) := by
    intro l j; rw [(hcells l.val l.isLt j).1]; exact hwf_u.2.2 l.val j.val l.isLt j.isLt
  have hbase_c : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((u.coeffs.val[l.val]'(lt27 _ l.isLt)).val[j.val]'(lt1024 _ j.isLt)) := by
    intro l j; rw [(hcells l.val l.isLt j).2]; exact hwf_u.2.2 l.val (Payment.swapDigits j).val l.isLt (Payment.swapDigits j).isLt
  have hd_c : ∀ j : Fin 1024, CanonF (u.dc.val[j.val]'(lt1024 _ j.isLt)) := by
    intro j; rw [hdc_eq j]; exact (hcanon_dp (Payment.swapDigits j).val (Payment.swapDigits j).isLt).1
  have hbase_row : ∀ (c : Fin 27) (r : Fin 1024),
      absM31 ((u.base.val[c.val]'(lt27 _ c.isLt)).val[r.val]'(lt1024 _ r.isLt)) =
        (V2.NKWallet.Mask.RealArithNK.freeMapNK (X (layoutNK raw)) + t) c (Payment.rowOrder r) := by
    intro c r; rw [(hcells c.val c.isLt r).1]; exact hnoised_comm c r
  have hbase_perm : ∀ (c : Fin 27) (j : Fin 1024),
      (u.coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt) =
      (u.base.val[c.val]'(lt27 _ c.isLt)).val[(Payment.swapDigits j).val]'(lt1024 _ (Payment.swapDigits j).isLt) := by
    intro c j; rw [(hcells c.val c.isLt j).2, (hcells c.val c.isLt (Payment.swapDigits j)).1]
  have hpub_b' : ProverRefine2.bytes u.encoded.val = List.ofFn a.bytes.bytes := by
    rw [henc]; exact (congrArg ProverRefine2.bytes (Slice.from_val _ _).symm).trans hpub_bytes
  have hch := commit_helpers_exact_nk inst hash H hO
    hopt htr htrunc hclr hrev hrev8 hdrop
    pub a s i t hv hvar happ hterm W rfl husable L rfl hlive12 lo hi hlo u.salt3 u.c1 u.coeffs u.dc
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
  have hcp_step : AspisV2ProverPin8.prove_f5w24_attemptGate inst pub tr lo hi hash seed =
      AspisV2ProverPin8.commit_helpersGate inst pub hash true lo hi
        u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2 := by
    rw [AspisV2ProverPin8.attemptGateNK_eq_bind_beforeHelpersNK, hbh, bind_ok]
  have hcp_open := hcp_step.trans
    (AspisV2ProverPin8.commitHelpersGateNK_eq_bind_beforeOpeningNK inst pub hash true lo hi
      u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2)
  have hcirc_eq : (Trial.model e₀ Trial.Domain.node z).circle = circles e₀ z.1.1 := rfl
  rw [hcirc_eq]
  constructor
  · intro hnone
    obtain ⟨hbo, hch_err⟩ := hch.1 hnone
    rw [← hs1, ← hs2] at hbo hch_err
    exact ⟨by rw [hcp_open, hbo, bind_ok], by rw [htry_eq, hch_err]⟩
  · intro hne
    obtain ⟨o, hbo, hch_ok, hc2_comm, ha1_c, ha2_c, hj0, hj1, hsem_len, hsem_b, hst, hα_c, hα_pts, hon0, hon1, hon2⟩ :=
      hch.2 hne
    rw [← hs1, ← hs2] at hbo hch_ok
    rw [← hs2] at hc2_comm
    have hcoeff_m : ∀ (c : Fin 27) (j : Fin 1024),
        absM31 ((u.coeffs.val[c.val]'(lt27 _ c.isLt)).val[j.val]'(lt1024 _ j.isLt)) =
          V2.ZK3.Campaign.Seeded.Online.Wire.coeffs (V2.NKWallet.Mask.RealArithNK.freeMapNK (X (layoutNK raw)) + t) c j := by
      intro c j
      rw [hbase_perm c j, hbase_row c (Payment.swapDigits j)]
      have hro : Payment.rowOrder (Payment.swapDigits j) = Payment.number.symm j := by
        apply Payment.number.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        rw [Payment.rowNumber]; exact congrArg Fin.val (Payment.involution j)
      unfold V2.ZK3.Campaign.Seeded.Online.Wire.coeffs
      rw [hro]
    have hj2 : ∀ j : Fin 1024,
        jointVecNK e₀ (layoutNK raw) (actOf (X (layoutNK raw)) (copyCh e₀ rawP)) (atCol 2 j) =
          absF (u.dc.val[j.val]'(lt1024 _ j.isLt)) := fun j =>
      jointVecNK_block2_eq_dc H a.bytes s i husable u.d u.dc hd_exact hdc_eq _ j
    exact ⟨u, o,
      by rw [hcp_open, hbo, bind_ok],
      by rw [htry_eq, hch_ok],
      hs1, hs2, hs3,
      by rw [hs1]; exact hc1_comm,
      hc2_comm, hbase_c, hd_c, ha1_c, ha2_c, hcoeff_m, hj0, hj1, hj2,
      hsem_len, hsem_b, hst, hα_c, hα_pts, hon0, hon1, hon2⟩

#print axioms attempt_to_opening_exact_nk
end V2.NKWallet.Join.ArithStage2NK
