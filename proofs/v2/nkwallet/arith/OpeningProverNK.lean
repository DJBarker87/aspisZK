import nkwallet.arith.CertProverNK
import nkwallet.arith.CheckpointsNK
import nkwallet.arith.HidingRankProverNK
import nkwallet.arith.RankGuardsProverNK

/-!
# V2-PIN-8 Opening Prover Refinement (`OpeningProverNK`)

Refines `AspisV2ProverPin8.f5w24_prover.prove_opening` under the V2-PIN-8 `809`-inactive-row
weights (`PointWeightsProverNK`), hiding-rank guard (`HidingRankProverNK`,
`fourNK (blocksNK (toPoints5 p))`), trace-rank guard (`RankGuardsProverNK`,
`freeColTraceRankNK` / `fullBalancedTraceRankNK`), and `CertProverNK` (`ReplayAtNK`).
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ZK3.Honest.Trial
open V2.ZK3.Concrete (Points)
open V2.NKWallet.Arith.ProverLeaf
open V2Model.NK.Rank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.f5w24_prover AspisV2Prover.f5w24_format AspisV2Prover.f5w24_verify AspisV2Prover.r1_wire
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest
  c1Col32 c2Col10 foldedCol10 certSumcheckTrace dualRawWeightGNK rawWeightFNK combinedWeightFNK inactiveBoolNK

private theorem magic_s2_header_eq_wire_headerBytes_nk :
    ProverRefine2.bytes MAGIC.val ++ [2] ++ List.replicate 7 0 =
      V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes := by
  unfold V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes AspisV2Prover.f5w24_format.MAGIC
  simp [ProverRefine2.bytes, ProverRefine2.byte, List.replicate]
  rfl

private theorem siblings_length_bound_347 (u : Exchange.Strict.Run.Locations) (a : Exchange.Strict.Run.Layers)
    (hu : ∀ j, u j ≤ 2097151) :
    (Exchange.Strict.Run.siblings u a).length ≤ 32 * 347 := by
  have h1 := (V2.ZK3.Campaign.Seeded.Online.Wire.levels u a hu 19).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (V2.ZK3.Campaign.Seeded.Online.Wire.countActive u hu 21)) _))
  have h2 : V2.ZK3.Campaign.Seeded.Online.Wire.allowance 2097151 19 +
      2 * V2.ZK3.Campaign.Seeded.Online.Wire.cap 2097151 21 = 347 := by decide
  rw [h2] at h1; exact h1

private theorem siblings_length_bound_307 (u : Exchange.Strict.Run.Locations) (a : Exchange.Strict.Run.Layers)
    (hu : ∀ j, u j ≤ 524287) :
    (Exchange.Strict.Run.siblings u a).length ≤ 32 * 307 := by
  have h1 := (V2.ZK3.Campaign.Seeded.Online.Wire.levels u a hu 19).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (V2.ZK3.Campaign.Seeded.Online.Wire.countActive u hu 21)) _))
  have h2 : V2.ZK3.Campaign.Seeded.Online.Wire.allowance 524287 19 +
      2 * V2.ZK3.Campaign.Seeded.Online.Wire.cap 524287 21 = 307 := by decide
  rw [h2] at h1; exact h1

private theorem list_eq_fullMerkleRow (O : Bytes → Block) (leaves : ℕ → Block) (base : ℕ)
    (l : List Block) (hlen : l.length = 256)
    (hget : ∀ u (hu : u < 256), l[u]'(by omega) = leaves (base + u)) :
    l = fullMerkleRow O leaves 0 base 256 := by
  apply List.ext_getElem
  · rw [hlen, fullMerkleRow_length]
  · intro u hu1 _
    rw [fullMerkleRow_getElem O leaves 0 base 256 u (by rw [hlen] at hu1; exact hu1)]
    have hz : fullMerkleLayer O leaves 0 (base + u) = leaves (base + u) := by
      unfold fullMerkleLayer; rfl
    rw [hz]
    exact hget u (by rw [hlen] at hu1; exact hu1)

private theorem limbs_of_canonF (q : Quintic) (hq : CanonF q) (k : Fin 5) :
    CanonM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) := by
  unfold CanonF limb at hq
  fin_cases k
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 0 < q.val.length)] using hq.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 1 < q.val.length)] using hq.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 2 < q.val.length)] using hq.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 3 < q.val.length)] using hq.2.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 4 < q.val.length)] using hq.2.2.2.2

/-! ### 8. Headline `AspisV2ProverPin8.f5w24_prover.prove_opening` refinement to `Wire.encode` -/

/-- Replay is required only when the guard and the three path appends succeeded.
The projection records all arguments together, including the otherwise discarded
row 35 draw. No transcript field can be chosen independently of the prefix. -/
def ReplayAtNK {H : Type} (inst : AspisV2Prover.aspis_core.digest.Digest32 H)
    (pub : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hash : H) (run : Result (core.result.Result ReplayIn AspisV2Prover.verifier.Error)) : Prop :=
  match run.match with
  | .ok (core.result.Result.Ok r) =>
    ∃ rel query, VerifierReplaySpecNK inst pub hash (alloc.vec.Vec.deref r.buf)
      r.alpha r.z r.kappa r.rho r.pair r.queries r.state rel query
  | _ => True

theorem ReplayAtNK.at_call {H : Type} {inst : AspisV2Prover.aspis_core.digest.Digest32 H} {pub hash run}
    (h : ReplayAtNK inst pub hash run) {r : ReplayIn}
    (e : run = Result.ok (core.result.Result.Ok r)) :
    ∃ rel query, VerifierReplaySpecNK inst pub hash (alloc.vec.Vec.deref r.buf)
      r.alpha r.z r.kappa r.rho r.pair r.queries r.state rel query := by
  subst run
  simpa only [ReplayAtNK, Result.match.ok] using h

/-- **Headline `AspisV2ProverPin8.f5w24_prover.prove_opening` refinement**: executes OOD evaluation, affine
mixing (`row 30`), inactive sum (`row 31`), folding rounds 0 & 1 (`rows 32, 33`) with
`commit_folded_g`, final message (`row 34`), query scan (`TranscriptF5.queries`), `row 35`,
hiding-rank check (`ranks_joint_g` + `hiding_rank_f5`), trace-rank check (`trace_guard_w24`),
16-byte header + openings (`19,488 B`) + padded Merkle multiproofs (`32,032 B`) + 6-round
certificate (`480 B`) + geometry hints (`420 B`), proving:
1. If `TranscriptF5.queries` fails to collect 21 distinct queries in 8 blocks, `prove_opening`
   returns `Ok (Err AspisV2Prover.verifier.Error.Transcript)` (no scan/allocation panic).
2. Else if `¬ (StrictRank.determinantTest ∧ StrictRank.four (blocks p))` (hiding rank guard
   fails), `prove_opening` returns `Ok (Err AspisV2Prover.verifier.Error.Rejected)`.
3. Else if `¬ (∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p)` (trace rank
   guard fails), `prove_opening` returns `Ok (Err AspisV2Prover.verifier.Error.Rejected)`.
4. Else `prove_opening` returns `Ok (Ok (proof, ranks))` with `proof.length = 65372` and exact
   byte-for-byte equality to `Wire.headerBytes ++ sem_bytes ++ folding_bytes ++ openings ++ pad0 ++ pad1 ++ pad2 ++ cert ++ hints`. -/
theorem prove_opening_nk_refines {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : OraclePair inst hash O)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec) (hclr : VecClearSpec) (hrc : RangeContainsUsizeSpec)
    (hie : ResultIsErrSpec) (hdrop : CoreMemDropSpec)
    (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (pub : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (shared1024 shared256 : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (hsh1024 : SharedLoPointsInv 1024 shared1024)
    (hsh256 : SharedLoPointsInv 256 shared256)
    (c1_salt_seed c2_salt_seed folded_salt_seed : Block)
    (c1_tree c2_tree : AspisV2Prover.f5w24_prover.PrunedArityTree)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs h1_coeffs h2_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)))
    (hd : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)))
    (hh1 : ∀ j : Fin 1024, CanonF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
    (hh2 : ∀ j : Fin 1024, CanonF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
    (hc1_comm : TreeCommitted O (c1LeafDigest O c1_salt_seed (c1Col32 base_coeffs d_coeffs)) c1_tree)
    (hc2_comm : TreeCommitted O (c2LeafDigest O c2_salt_seed (c2Col10 h1_coeffs h2_coeffs)) c2_tree)
    (sem_bytes : alloc.vec.Vec U8) (hsem_len : sem_bytes.val.length = 8024)
    (state3 : Block)
    (alpha : Array Quintic 10#usize)
    (hα_c : ∀ i : Fin 10, CanonF (alpha.val[i.val]'(by rw [alpha.property]; exact i.isLt)))
    (z0 z1 z2 : QuinticCirclePoint)
    (hz0 : CanonF z0.x ∧ CanonF z0.y) (hz1 : CanonF z1.x ∧ CanonF z1.y) (hz2 : CanonF z2.x ∧ CanonF z2.y)
    -- Mathematical points matching the transcript challenges on this attempt
    (ts : Fin 3 → F)
    (hzs_param : (absF z0.x, absF z0.y) = ((1 - ts 0 ^ 2) / (1 + ts 0 ^ 2), 2 * ts 0 / (1 + ts 0 ^ 2)) ∧
      (absF z1.x, absF z1.y) = ((1 - ts 1 ^ 2) / (1 + ts 1 ^ 2), 2 * ts 1 / (1 + ts 1 ^ 2)) ∧
      (absF z2.x, absF z2.y) = ((1 - ts 2 ^ 2) / (1 + ts 2 ^ 2), 2 * ts 2 / (1 + ts 2 ^ 2)))
    -- Verifier front-end replay contract on the assembled 64,472-byte prefix
    (hrep : ReplayAtNK inst pub hash (AspisV2ProverPin8.beforeReplayNK inst pub hash true shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2)) :
    ∃ (res : core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) AspisV2Prover.verifier.Error),
      AspisV2ProverPin8.f5w24_prover.prove_opening inst pub hash true shared1024 shared256
        c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
        c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2 = Result.ok res ∧
      -- Exact folding transcript & verdict characterization:
      ∃ (ood_bytes inactive_b c0_bytes c1_bytes final_bytes : Bytes) (folded_root : Block)
        (gp : Array Decic 30#usize) (kappa : Quintic) (alpha0 alpha1 : Decic)
        (q1 : alloc.vec.Vec Decic) (hq1_l : q1.val.length = 256)
        (u_q : QueryKeys) (v_q : Usize) (last_blk : Fin 8)
        (d_q : Block),
        ood_bytes.length = 1800 ∧ inactive_b.length = 40 ∧ c0_bytes.length = 240 ∧
        c1_bytes.length = 240 ∧ final_bytes.length = 2560 ∧
        QueriesGood u_q v_q ∧
        seenQueries u_q v_q = scanList 64 (queryOutputs O 8 d_q) [] ∧
        -- Branch 1: query scan failed (v_q < 21) -> Err Transcript
        ((v_q.val < 21 ∧ res = core.result.Result.Err AspisV2Prover.verifier.Error.Transcript) ∨
        -- Branch 2: query scan succeeded (v_q = 21)
        (v_q.val = 21 ∧
          ∃ (is : Fin 21 → Line₁),
            (∀ j : Fin 21, (Exchange.line (is j)).val = (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val) ∧
            let p : Points := {
              x := fun i => absF (alpha.val[i.val]'(by rw [alpha.property]; exact i.isLt)),
              t := ts,
              kappa := absF kappa,
              alpha := absG alpha0,
              beta := absG alpha1,
              g := fun k => absG (gp.val[27 + k.val]'(by rw [gp.property]; change 27 + k.val < 30; omega)),
              node := fun j => 2 * (Domain.factored (Exchange.line (is j)).val).1 ^ 2 - 1
            }
            let h_hide := (absF (gp.val[27]'(by rw [gp.property]; decide)).lo * absF (gp.val[28]'(by rw [gp.property]; decide)).hi ≠
                absF (gp.val[27]'(by rw [gp.property]; decide)).hi * absF (gp.val[28]'(by rw [gp.property]; decide)).lo) ∧
              fourNK (V2Model.NK.Rank.blocksNK (toPoints5 p))
            let h_tr := ∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p
            -- Branch 2a: hiding rank guard or trace guard failed -> Err Rejected
            ((¬ (h_hide ∧ h_tr) ∧ res = core.result.Result.Err AspisV2Prover.verifier.Error.Rejected) ∨
            -- Branch 2b: both guards pass -> Ok (proof, ranks) with exact 65,372-byte wire layout!
            (h_hide ∧ h_tr ∧
              ∃ (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize) (cert_b : Bytes),
                res = core.result.Result.Ok (proof, ranks) ∧
                proof.val.length = 65372 ∧ cert_b.length = 480 ∧
                let u_c : Exchange.Strict.Run.Locations := fun j => (Exchange.line (is j)).val
                let u_f : Exchange.Strict.Run.Locations := fun j => (is j).1.val
                let sib0 := Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c1LeafDigest O c1_salt_seed (c1Col32 base_coeffs d_coeffs)) n j))
                let sib1 := Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c2LeafDigest O c2_salt_seed (c2Col10 h1_coeffs h2_coeffs)) n j))
                let sib2 := Exchange.Strict.Run.siblings u_f (fun n j => value (fullMerkleLayer O (foldedLeafDigest O folded_salt_seed (foldedCol10 (alloc.vec.Vec.deref q1) (by simpa [vec_deref_val_w] using hq1_l))) n j))
                let pad0 := sib0 ++ List.replicate (32 * 347 - sib0.length) 0
                let pad1 := sib1 ++ List.replicate (32 * 347 - sib1.length) 0
                let pad2 := sib2 ++ List.replicate (32 * 307 - sib2.length) 0
                let q1f : Fin 256 → G := fun j => absG (q1.val[j.val]'(by rw [hq1_l]; exact j.isLt))
                ProverRefine2.bytes proof.val =
                  V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes ++
                  ProverRefine2.bytes sem_bytes.val ++
                  (ood_bytes ++ inactive_b ++ c0_bytes ++ octets (value folded_root) ++ c1_bytes ++ final_bytes) ++
                  (List.ofFn (fun j : Fin 21 =>
                    openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f
                      c1_salt_seed c2_salt_seed folded_salt_seed
                      (Exchange.line (is j)).val (Exchange.line (is j)).isLt)).flatten ++
                  pad0 ++ pad1 ++ pad2 ++ cert_b ++
                  (List.ofFn (fun j : Fin 21 =>
                    (List.ofFn (fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor (is j) k)⁻¹).val)).flatten)).flatten)))) := by
  have hbr_ok : ∀ {α : Type} (v : α),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := AspisV2Prover.verifier.Error) v) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
  have hbr_err : ∀ {α : Type} (e : AspisV2Prover.verifier.Error),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err (T := α) e) =
        Result.ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := fun _ => rfl
  have hfrom_res : ∀ {α : Type} (e : AspisV2Prover.verifier.Error),
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
        (core.convert.FromSame AspisV2Prover.verifier.Error) (core.result.Result.Err e) =
      Result.ok (core.result.Result.Err e) := fun e => by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  -- Step 1: eval_at_ood at z0, z1, z2 + encode 1800-byte ood_bytes3
  obtain ⟨ep0, hep0_ok, hep0_c, _⟩ := eval_at_ood_refines base_coeffs h1_coeffs h2_coeffs d_coeffs hbase hh1 hh2 hd z0 hz0.1 hz0.2
  obtain ⟨ep1, hep1_ok, hep1_c, _⟩ := eval_at_ood_refines base_coeffs h1_coeffs h2_coeffs d_coeffs hbase hh1 hh2 hd z1 hz1.1 hz1.2
  obtain ⟨ep2, hep2_ok, hep2_c, _⟩ := eval_at_ood_refines base_coeffs h1_coeffs h2_coeffs d_coeffs hbase hh1 hh2 hd z2 hz2.1 hz2.2
  obtain ⟨v0, hv0_ok, hv0_b⟩ := encode_f_slice_refines (Array.to_slice ep0) (by rw [Array.val_to_slice, ep0.property]; decide)
  obtain ⟨v1, hv1_ok, hv1_b⟩ := encode_f_slice_refines (Array.to_slice ep1) (by rw [Array.val_to_slice, ep1.property]; decide)
  obtain ⟨v2, hv2_ok, hv2_b⟩ := encode_f_slice_refines (Array.to_slice ep2) (by rw [Array.val_to_slice, ep2.property]; decide)
  have hv_len_of : ∀ (ep : Array Quintic 30#usize) (v : alloc.vec.Vec U8),
      ProverRefine2.bytes v.val = ((Array.to_slice ep).val.map quinticBytes).flatten → v.val.length = 600 := fun ep v hv => by
    have h1 := congrArg List.length hv
    simp only [ProverRefine2.bytes, List.length_map, Array.val_to_slice] at h1
    rw [h1, List.length_flatten]
    have h20 : ∀ q ∈ ep.val, (quinticBytes q).length = 20 := fun q _ => by unfold quinticBytes; simp [le32]
    have hm : (ep.val.map quinticBytes).map List.length = List.replicate 30 20 := by
      apply List.ext_getElem
      · simp [ep.property]
      · intro i hi1 hi2; simp only [List.getElem_map, List.getElem_replicate]; exact h20 _ (List.getElem_mem _)
    rw [hm, List.sum_replicate]; simp
  have hv0_l := hv_len_of ep0 v0 hv0_b
  have hv1_l := hv_len_of ep1 v1 hv1_b
  have hv2_l := hv_len_of ep2 v2 hv2_b
  let ob0 := alloc.vec.Vec.with_capacity U8 (UScalar.ofNatCore 1800 (usize_lt_pow_big _ (by decide)))
  have hob0_l : ob0.val.length = 0 := by simp [ob0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨ob1, hob1_ext, hob1_v⟩ := vec_extend_u8 ob0 (alloc.vec.Vec.deref v0) (by rw [vec_deref_val_w, hv0_l, hob0_l]; decide)
  obtain ⟨ob2, hob2_ext, hob2_v⟩ := vec_extend_u8 ob1 (alloc.vec.Vec.deref v1) (by rw [vec_deref_val_w, hv1_l, hob1_v, List.length_append, vec_deref_val_w, hv0_l, hob0_l]; decide)
  obtain ⟨ob3, hob3_ext, hob3_v⟩ := vec_extend_u8 ob2 (alloc.vec.Vec.deref v2) (by rw [vec_deref_val_w, hv2_l, hob2_v, List.length_append, hob1_v, List.length_append, vec_deref_val_w, vec_deref_val_w, hv0_l, hv1_l, hob0_l]; decide)
  have hob3_l : ob3.val.length = 1800 := by
    rw [hob3_v, List.length_append, hob2_v, List.length_append, hob1_v, List.length_append,
        vec_deref_val_w, vec_deref_val_w, vec_deref_val_w, hv0_l, hv1_l, hv2_l, hob0_l]
  -- Step 2: TranscriptF5.new + sample_affine_g (row 30) + combine + PointWeightsF5W24.new
  have ht0 := transcript_new_refines inst hash O hO.digest state3
  let t0 : TranscriptF5 H := { state := O (transcriptP3Domain ++ [2] ++ octets (value state3)), hash }
  obtain ⟨gp, hgp_ok, hgp_inv⟩ := transcript_sample_affine_g_refines inst O t0 hO.digest 30#u8
    (alloc.vec.Vec.deref ob3) (by rw [vec_deref_val_w, hob3_l]; decide)
  let t1 : TranscriptF5 H := { t0 with state := O (octets (value (O (transcriptAbsorbKey t0.state 30#u8 (alloc.vec.Vec.deref ob3)))) ++ [2]) }
  have hgp_c : ∀ k : Fin 30, CanonG (gp.val[k.val]'(by rw [gp.property]; exact k.isLt)) := fun k => by
    obtain ⟨z, hz_eq, hz_c, _⟩ := hgp_inv k.val k.isLt
    rw [List.getElem?_eq_getElem (by rw [gp.property]; exact k.isLt)] at hz_eq
    exact Option.some.inj hz_eq ▸ hz_c
  have hgp0 : absG (gp.val[0]'(by rw [gp.property]; decide)) = 1 := by
    obtain ⟨z, hz_eq, _, hz_a⟩ := hgp_inv 0 (by decide)
    rw [List.getElem?_eq_getElem (by rw [gp.property]; decide)] at hz_eq
    have : z = gp.val[0]'(by rw [gp.property]; decide) := Option.some.inj hz_eq.symm
    rw [← this, hz_a]; simp [affineWeight]
  obtain ⟨q, hq_ok, hq_l, hq_c, _⟩ := combine_refines base_coeffs h1_coeffs h2_coeffs d_coeffs hbase hh1 hh2 hd gp hgp_c hgp0
  let z_arr := Array.make 3#usize [z0, z1, z2]
  have hz_arr_c : ∀ k : Fin 3, CanonF (z_arr.val[k.val]'(by rw [z_arr.property]; exact k.isLt)).x ∧
      CanonF (z_arr.val[k.val]'(by rw [z_arr.property]; exact k.isLt)).y := fun k => by
    fin_cases k; exact hz0; exact hz1; exact hz2
  obtain ⟨pw, hpw_ok, hpw_inv⟩ := point_weights_new_refines htr alpha hα_c z_arr hz_arr_c
  let alphaf : Fin 10 → F := fun i => absF (alpha.val[i.val]'(by rw [alpha.property]; exact i.isLt))
  let zsf : Fin 3 → F × F := fun k => (absF (z_arr.val[k.val]'(by rw [z_arr.property]; exact k.isLt)).x,
    absF (z_arr.val[k.val]'(by rw [z_arr.property]; exact k.isLt)).y)
  have hzsf_param : ∀ k : Fin 3, let t := ts k; zsf k = ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)) := fun k => by
    fin_cases k
    · exact hzs_param.1
    · exact hzs_param.2.1
    · exact hzs_param.2.2
  -- Step 3: inactive_sum_g + row 31 -> kappa + materialize + round_poly_gf (c0) + row 32 -> alpha0
  obtain ⟨inact, hinact_ok, hinact_c, _⟩ := inactive_sum_g_nk_refines alphaf zsf pw hpw_inv (alloc.vec.Vec.deref q)
    (by rw [vec_deref_val_w]; exact hq_l) (fun j => by simpa only [vec_deref_val_w] using hq_c j)
  obtain ⟨inact_b, hinact_b_ok, _⟩ := g_to_le_bytes inact
  obtain ⟨kappa, hkap_ok, hkap_c, _⟩ := transcript_scalar_f_refines inst O t1 hO.digest 31#u8
    (Array.to_slice inact_b) (by rw [Array.val_to_slice, inact_b.property]; decide)
  let t2 : TranscriptF5 H := { t1 with state := O (octets (value (O (transcriptAbsorbKey t1.state 31#u8 (Array.to_slice inact_b)))) ++ [2]) }
  obtain ⟨weights, hwt_ok, hwt_l, hwt_c, hwt_v⟩ := point_weights_materialize_nk_refines alphaf zsf pw hpw_inv kappa hkap_c
  obtain ⟨c0, hc0_ok, hc0_c, _⟩ := round_poly_gf_refines (alloc.vec.Vec.deref q) (alloc.vec.Vec.deref weights)
    256 le_rfl (by rw [vec_deref_val_w]; exact hq_l) (by rw [vec_deref_val_w]; exact hwt_l)
    (fun j hj => by simpa only [vec_deref_val_w] using hq_c ⟨j, by rw [vec_deref_val_w, hq_l] at hj; exact hj⟩)
    (fun j hj => by simpa only [vec_deref_val_w] using hwt_c j (by rw [vec_deref_val_w] at hj; exact hj))
  let c0_6 := Array.make 6#usize [
    c0.val[0]'(by rw [c0.property]; decide), c0.val[1]'(by rw [c0.property]; decide),
    c0.val[2]'(by rw [c0.property]; decide), c0.val[3]'(by rw [c0.property]; decide),
    c0.val[5]'(by rw [c0.property]; decide), c0.val[6]'(by rw [c0.property]; decide)]
  have hvg_len : ∀ {n : ℕ} (vals : Slice Decic) (v : alloc.vec.Vec U8),
      vals.val.length = n → ProverRefine2.bytes v.val = (vals.val.map decicBytes).flatten →
      v.val.length = 40 * n := fun {n} vals v hvn hv => by
    have h1 := congrArg List.length hv
    simp only [ProverRefine2.bytes, List.length_map] at h1
    rw [h1, List.length_flatten]
    have h40 : ∀ g ∈ vals.val, (decicBytes g).length = 40 := fun g _ => by
      unfold decicBytes quinticBytes; simp [le32]
    have hm : (vals.val.map decicBytes).map List.length = List.replicate n 40 := by
      apply List.ext_getElem
      · simp [hvn]
      · intro i _ _; simp only [List.getElem_map, List.getElem_replicate]; exact h40 _ (List.getElem_mem _)
    rw [hm, List.sum_replicate]; simp [Nat.mul_comm]
  obtain ⟨c0_b, hc0_b_ok, hc0_b_b⟩ := encode_g_slice_refines (Array.to_slice c0_6) (by rw [Array.val_to_slice, c0_6.property]; decide)
  have hc0_b_len : c0_b.val.length = 240 := hvg_len (n := 6) (Array.to_slice c0_6) c0_b (by simp [Array.val_to_slice, c0_6.property]) hc0_b_b
  obtain ⟨alpha0, ha0_ok, ha0_c, _⟩ := transcript_scalar_g_refines inst O t2 hO.digest 32#u8
    (alloc.vec.Vec.deref c0_b) (by rw [vec_deref_val_w, hc0_b_len]; decide)
  let t3 : TranscriptF5 H := { t2 with state := O (octets (value (O (transcriptAbsorbKey t2.state 32#u8 (alloc.vec.Vec.deref c0_b)))) ++ [2]) }
  -- Step 4: fold_g (q1) + fold_f_to_g_dual (w1) + commit_folded_g + round_poly_gg (c1) + row 33 -> alpha1
  obtain ⟨q1, hq1_ok, hq1_l, hq1_c, _⟩ := fold_g_refines (alloc.vec.Vec.deref q) 256 le_rfl
    (by rw [vec_deref_val_w]; exact hq_l) (fun j hj => by simpa only [vec_deref_val_w] using hq_c ⟨j, by rw [vec_deref_val_w, hq_l] at hj; exact hj⟩)
    alpha0 ha0_c false
  obtain ⟨w1, hw1_ok, hw1_l, hw1_c, _⟩ := fold_f_to_g_dual_refines (alloc.vec.Vec.deref weights) 256 le_rfl
    (by rw [vec_deref_val_w]; exact hwt_l) (fun j hj => by simpa only [vec_deref_val_w] using hwt_c j (by rw [vec_deref_val_w] at hj; exact hj))
    alpha0 ha0_c
  obtain ⟨folded_tree, hft_ok, hft_comm⟩ := commit_folded_g_refines inst hash O hO htr htrunc hrev hrev8
    shared1024 hsh1024 (alloc.vec.Vec.deref q1) (by rw [vec_deref_val_w]; exact hq1_l)
    (fun j => by simpa only [vec_deref_val_w] using hq1_c j.val j.isLt) folded_salt_seed
  let folded_root := fullMerkleLayer O (foldedLeafDigest O folded_salt_seed (foldedCol10 (alloc.vec.Vec.deref q1) (by rw [vec_deref_val_w]; exact hq1_l))) 21 0
  have hfr_ok : AspisV2Prover.f5w24_prover.PrunedArityTree.root folded_tree = Result.ok folded_root :=
    tree_root_refines O _ folded_tree hft_comm
  obtain ⟨c1, hc1_ok, hc1_c, _⟩ := round_poly_gg_refines (alloc.vec.Vec.deref q1) (alloc.vec.Vec.deref w1)
    64 (by decide) (by rw [vec_deref_val_w]; exact hq1_l) (by rw [vec_deref_val_w]; exact hw1_l)
    (fun j hj => by simpa only [vec_deref_val_w] using hq1_c j (by rw [vec_deref_val_w, hq1_l] at hj; exact hj))
    (fun j hj => by simpa only [vec_deref_val_w] using hw1_c j (by rw [vec_deref_val_w, hw1_l] at hj; exact hj))
  let c1_6 := Array.make 6#usize [
    c1.val[0]'(by rw [c1.property]; decide), c1.val[1]'(by rw [c1.property]; decide),
    c1.val[2]'(by rw [c1.property]; decide), c1.val[3]'(by rw [c1.property]; decide),
    c1.val[5]'(by rw [c1.property]; decide), c1.val[6]'(by rw [c1.property]; decide)]
  obtain ⟨c1_b, hc1_b_ok, hc1_b_b⟩ := encode_g_slice_refines (Array.to_slice c1_6) (by rw [Array.val_to_slice, c1_6.property]; decide)
  have hc1_b_len : c1_b.val.length = 240 := hvg_len (n := 6) (Array.to_slice c1_6) c1_b (by simp [Array.val_to_slice, c1_6.property]) hc1_b_b
  let p33_0 := alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 32#usize (alloc.vec.Vec.len c1_b))
  obtain ⟨p33_1, hp33_1_ext, hp33_1_v⟩ := vec_extend_u8 p33_0 (Array.to_slice folded_root)
    (by rw [Array.val_to_slice, folded_root.property]; simp [p33_0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  obtain ⟨p33_2, hp33_2_ext, hp33_2_v⟩ := vec_extend_u8 p33_1 (alloc.vec.Vec.deref c1_b)
    (by rw [hp33_1_v, List.length_append, vec_deref_val_w, Array.val_to_slice, folded_root.property, hc1_b_len]; simp [p33_0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  have hp33_l : p33_2.val.length = 272 := by
    rw [hp33_2_v, List.length_append, hp33_1_v, List.length_append, vec_deref_val_w, Array.val_to_slice, folded_root.property, hc1_b_len]
    simp [p33_0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨alpha1, ha1_ok, ha1_c, _⟩ := transcript_scalar_g_refines inst O t3 hO.digest 33#u8
    (alloc.vec.Vec.deref p33_2) (by rw [vec_deref_val_w, hp33_l]; decide)
  let t4 : TranscriptF5 H := { t3 with state := O (octets (value (O (transcriptAbsorbKey t3.state 33#u8 (alloc.vec.Vec.deref p33_2)))) ++ [2]) }
  -- Step 5: final_message = fold_g q1 alpha1 false + encode (2560 B) + queries (row 34)
  obtain ⟨fm, hfm_ok, hfm_l, hfm_c, _⟩ := fold_g_refines (alloc.vec.Vec.deref q1) 64 (by decide)
    (by rw [vec_deref_val_w]; exact hq1_l) (fun j hj => by simpa only [vec_deref_val_w] using hq1_c j (by rw [vec_deref_val_w, hq1_l] at hj; exact hj))
    alpha1 ha1_c false
  obtain ⟨fm_b, hfm_b_ok, hfm_b_bytes⟩ := encode_g_slice_refines (alloc.vec.Vec.deref fm)
    (by rw [vec_deref_val_w, hfm_l]; decide)
  have hfm_b_len : fm_b.val.length = 2560 := hvg_len (n := 64) (alloc.vec.Vec.deref fm) fm_b (by rw [vec_deref_val_w, hfm_l]) hfm_b_bytes
  obtain ⟨u_q, v_q, last_blk, hq_scan_ok, hq_good, _, _, hq_scan8⟩ :=
    transcript_queries_refines inst O t4 hO.digest 34#u8 (alloc.vec.Vec.deref fm_b)
      (by rw [vec_deref_val_w, hfm_b_len]; decide)
  let d_q := O (transcriptAbsorbKey t4.state 34#u8 (alloc.vec.Vec.deref fm_b))
  let t5 : TranscriptF5 H := { t4 with state := queryAfterBlocks O (last_blk.val + 1) d_q }
  -- Helper: reduce prefix of prove_opening up to `match cf2`
  have hcanonQ : ∀ {q : Quintic}, CanonF q → Pin9ProverHelpers.CanonQ q := fun hq i hi => by
    unfold CanonF CanonM31 limb at hq
    match i, hi with
    | 0, _ => exact hq.1
    | 1, _ => exact hq.2.1
    | 2, _ => exact hq.2.2.1
    | 3, _ => exact hq.2.2.2.1
    | 4, _ => exact hq.2.2.2.2
  have hbase_lt : ∀ col ∈ base_coeffs.val, ∀ m ∈ col.val, m.val < 2147483648 := by
    intro col hcol m hm
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hcol
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hcm := hbase ⟨c, by rw [base_coeffs.property] at hc; exact hc⟩
      ⟨j, by rw [(base_coeffs.val[c]'hc).property] at hj; exact hj⟩
    unfold CanonM31 at hcm; exact Nat.lt_trans hcm (by decide)
  have hgp_cd : ∀ d ∈ gp.val, Pin9ProverHelpers.CanonD d := by
    intro d hd_m
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd_m
    have hg := hgp_c ⟨k, by rw [gp.property] at hk; exact hk⟩
    exact ⟨hcanonQ hg.1, hcanonQ hg.2⟩
  have hh1_cq : ∀ q ∈ h1_coeffs.val, Pin9ProverHelpers.CanonQ q := by
    intro q hqm; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
    exact hcanonQ (hh1 ⟨j, by rw [h1_coeffs.property] at hj; exact hj⟩)
  have hh2_cq : ∀ q ∈ h2_coeffs.val, Pin9ProverHelpers.CanonQ q := by
    intro q hqm; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
    exact hcanonQ (hh2 ⟨j, by rw [h2_coeffs.property] at hj; exact hj⟩)
  have hd_cq : ∀ q ∈ d_coeffs.val, Pin9ProverHelpers.CanonQ q := by
    intro q hqm; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
    exact hcanonQ (hd ⟨j, by rw [d_coeffs.property] at hj; exact hj⟩)
  have hq1_cd : ∀ d ∈ (alloc.vec.Vec.deref q1).val, Pin9ProverHelpers.CanonD d := by
    intro d hdm; rw [vec_deref_val_w] at hdm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdm
    have hg := hq1_c j (by rw [← hq1_l]; exact hj)
    exact ⟨hcanonQ hg.1, hcanonQ hg.2⟩
  have hprefix_to_cf2 : AspisV2ProverPin8.f5w24_prover.prove_opening inst pub hash true shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2 =
      (do
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch (queryResult u_q v_q)
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s25 ← lift (Array.to_slice (Std.Array.empty U8))
          let _ ← TranscriptF5.scalar_f inst t5 35#u8 s25 false
          let s26 := alloc.vec.Vec.deref weights
          let d12 ← Array.index_usize gp 27#usize
          let d13 ← Array.index_usize gp 28#usize
          let d14 ← Array.index_usize gp 29#usize
          let s27 ← lift (Array.to_slice val2)
          let ranks ← AspisV2ProverPin8.f5w24_rank.ranks_joint_g pw s26 (Array.make 3#usize [d12, d13, d14]) (Array.make 2#usize [alpha0, alpha1]) s27
          let b ← AspisV2ProverPin8.f5w24_rank.hiding_rank_f5 ranks d12 d13
          if b then
            let s28 ← lift (Array.to_slice val2)
            let r3 ← AspisV2ProverPin8.f5w24_rank.trace_guard_w24 pw s28 3#usize
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i3 ← AspisV2ProverPin8.f5w24_format.OFF_CERTIFICATE
              let pref := alloc.vec.Vec.with_capacity U8 i3
              let s29 ← lift (Array.to_slice AspisV2ProverPin8.f5w24_format.MAGIC)
              let pref1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref s29
              let i4 ← AspisV2ProverPin8.transport.Variant.tag AspisV2Prover.transport.Variant.S2
              let pref2 ← alloc.vec.Vec.push pref1 i4
              let a := Array.repeat 7#usize 0#u8
              let s30 ← lift (Array.to_slice a)
              let pref3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref2 s30
              let s31 := alloc.vec.Vec.deref sem_bytes
              let pref4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref3 s31
              let s32 := alloc.vec.Vec.deref ob3
              let pref5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref4 s32
              let s33 ← lift (Array.to_slice inact_b)
              let pref6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref5 s33
              let s34 := alloc.vec.Vec.deref c0_b
              let pref7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref6 s34
              let s35 ← lift (Array.to_slice folded_root)
              let pref8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref7 s35
              let s36 := alloc.vec.Vec.deref c1_b
              let pref9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref8 s36
              let s37 := alloc.vec.Vec.deref fm_b
              let pref10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref9 s37
              let s38 := alloc.vec.Vec.deref q1
              let (r4, pref11) ← AspisV2ProverPin8.f5w24_prover.append_openings inst hash pref10 val2 base_coeffs h1_coeffs h2_coeffs d_coeffs s38 c1_salt_seed c2_salt_seed folded_salt_seed
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                AspisV2ProverPin8.f5w24_prover.append_paths inst pub hash true shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed
                  c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs folded_tree q1 val2 ranks pref11
              | core.ops.control_flow.ControlFlow.Break res_err =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ((alloc.vec.Vec U8) × (Array Usize 4#usize)) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err
            | core.ops.control_flow.ControlFlow.Break res_err =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ((alloc.vec.Vec U8) × (Array Usize 4#usize)) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err
          else Result.ok (core.result.Result.Err AspisV2Prover.verifier.Error.Rejected)
        | core.ops.control_flow.ControlFlow.Break res_err =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ((alloc.vec.Vec U8) × (Array Usize 4#usize)) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err) := by
    unfold AspisV2ProverPin8.f5w24_prover.prove_opening
    rw [Pin9ProverHelpers.eval_at_ood_eq_of_base_canon base_coeffs h1_coeffs h2_coeffs d_coeffs z0 hbase_lt, hep0_ok, bind_ok,
        Pin9ProverHelpers.eval_at_ood_eq_of_base_canon base_coeffs h1_coeffs h2_coeffs d_coeffs z1 hbase_lt, hep1_ok, bind_ok,
        Pin9ProverHelpers.eval_at_ood_eq_of_base_canon base_coeffs h1_coeffs h2_coeffs d_coeffs z2 hbase_lt, hep2_ok, bind_ok,
        eq_f5w24_format_OOD_ENDPOINTS_BYTES, fmt_ood_endpoints_bytes, bind_ok,
        bind_lift, eq_f5w24_prover_encode_f_slice, hv0_ok, bind_ok]
    dsimp only [ob0] at hob1_ext
    simp only [hob1_ext, bind_ok, bind_lift, hv1_ok, hob2_ext, hv2_ok, hob3_ext]
    rw [eq_f5w24_verify_TranscriptF5_new, ht0, bind_ok]; dsimp only [t0] at hgp_ok
    rw [eq_f5w24_verify_TranscriptF5_sample_affine_g, hgp_ok, prod_bind_ok,
        Pin9ProverHelpers.combine_eq_of_canon base_coeffs h1_coeffs h2_coeffs d_coeffs gp hbase_lt hgp_cd, hq_ok, bind_ok]
    dsimp only [z_arr] at hpw_ok
    rw [eq_f5w24_weights_PointWeightsF5W24_new, hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hinact_ok, bind_ok, eq_aspis_core_field_decic_Decic_to_le_bytes, hinact_b_ok, bind_ok]
    dsimp only [t1] at hkap_ok
    rw [eq_f5w24_verify_TranscriptF5_scalar_f, hkap_ok, prod_bind_ok, hwt_ok, bind_ok,
        eq_f5w24_prover_round_poly_gf, hc0_ok, bind_ok,
        arr_idx_w c0 0#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 1#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 2#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 3#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 5#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 6#usize (by rw [c0.property]; decide), bind_ok]
    simp only [UScalar.ofNatCore_val_eq]
    dsimp only [c0_6] at hc0_b_ok; rw [eq_f5w24_prover_encode_g_slice, hc0_b_ok, bind_ok]
    dsimp only [t2] at ha0_ok; rw [eq_f5w24_verify_TranscriptF5_scalar_g, ha0_ok, prod_bind_ok]
    rw [eq_f5w24_rank_fold_g, hq1_ok, bind_ok, eq_f5w24_rank_fold_f_to_g_dual, hw1_ok, bind_ok,
        eq_f5w24_prover_commit_folded_g, hft_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [eq_f5w24_prover_PrunedArityTree_root, hfr_ok, bind_ok,
        hdrop, bind_ok, eq_f5w24_prover_round_poly_gg, hc1_ok, bind_ok, hdrop, bind_ok,
        arr_idx_w c1 0#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 1#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 2#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 3#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 5#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 6#usize (by rw [c1.property]; decide), bind_ok]
    simp only [UScalar.ofNatCore_val_eq]
    dsimp only [c1_6] at hc1_b_ok; rw [hc1_b_ok, bind_ok]
    dsimp only [p33_0] at hp33_1_ext
    rw [hp33_1_ext, bind_ok, hp33_2_ext, bind_ok]
    dsimp only [t3] at ha1_ok; rw [ha1_ok, prod_bind_ok]
    rw [hfm_ok, bind_ok, hfm_b_ok, bind_ok]
    dsimp only [t4] at hq_scan_ok; rw [eq_f5w24_verify_TranscriptF5_queries, hq_scan_ok, prod_bind_ok]
    rfl
  -- Case split on query scan success (v_q.val = 21 vs v_q.val < 21)
  by_cases hv21 : v_q.val < 21
  · have hqr : queryResult u_q v_q = core.result.Result.Err AspisV2Prover.verifier.Error.Transcript := by
      unfold queryResult; rw [ite_eq_right (by intro h; have := congrArg UScalar.val h; change v_q.val = 21 at this; omega)]
    refine ⟨core.result.Result.Err AspisV2Prover.verifier.Error.Transcript, ?_,
      ProverRefine2.bytes ob3.val, ProverRefine2.bytes inact_b.val, ProverRefine2.bytes c0_b.val,
      ProverRefine2.bytes c1_b.val, ProverRefine2.bytes fm_b.val, folded_root, gp, kappa, alpha0, alpha1,
      q1, hq1_l, u_q, v_q, last_blk, d_q,
      by simp [ProverRefine2.bytes, hob3_l], by simp [ProverRefine2.bytes, inact_b.property],
      by simp [ProverRefine2.bytes, hc0_b_len], by simp [ProverRefine2.bytes, hc1_b_len],
      by simp [ProverRefine2.bytes, hfm_b_len], hq_good, hq_scan8, Or.inl ⟨hv21, rfl⟩⟩
    rw [hprefix_to_cf2, hqr, hbr_err, bind_ok]; dsimp only; rw [hfrom_res]
  · have hv_eq : v_q.val = 21 := by have := hq_good.1; omega
    have hqr : queryResult u_q v_q = core.result.Result.Ok u_q := by
      unfold queryResult; rw [ite_eq_left (UScalar.val_eq_imp v_q 21#usize hv_eq)]
    have huq_lt : ∀ j : Fin 21, (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val < V2.Sound.N := fun j => by
      have hmem : u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt) ∈ seenQueries u_q v_q := by
        rw [seenQueries, List.mem_iff_getElem]
        refine ⟨j.val, by rw [List.length_take, u_q.property, hv_eq]; exact j.isLt, by simp⟩
      exact hq_good.2.2 _ hmem
    let is : Fin 21 → Line₁ := fun j =>
      let u := (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val
      (⟨u / 4, by have := huq_lt j; change u < 2097152 at this; omega⟩, ⟨u % 4, by omega⟩)
    have his : ∀ j : Fin 21, (Exchange.line (is j)).val = (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val := fun j => by
      rw [exchange_line_val]; dsimp only [is]; omega
    -- Row 35: scalar_f on empty slice
    obtain ⟨rho, hrho_ok, hrho_c, _⟩ := transcript_scalar_f_refines inst O t5 hO.digest 35#u8
      (Array.to_slice (Std.Array.empty U8)) (by simp [Array.val_to_slice, Std.Array.empty])
    let st35 := O (octets (value (O (transcriptAbsorbKey t5.state 35#u8 (Array.to_slice (Std.Array.empty U8))))) ++ [2])
    -- Build Points `p` and run ranks_joint_g + hiding_rank_f5
    let p : Points := {
      x := alphaf, t := ts, kappa := absF kappa, alpha := absG alpha0, beta := absG alpha1,
      g := fun k => absG (gp.val[27 + k.val]'(by rw [gp.property]; change 27 + k.val < 30; omega)),
      node := fun j => 2 * (Domain.factored (Exchange.line (is j)).val).1 ^ 2 - 1
    }
    let g_ext := Array.make 3#usize [
      gp.val[27]'(by rw [gp.property]; decide), gp.val[28]'(by rw [gp.property]; decide),
      gp.val[29]'(by rw [gp.property]; decide)]
    let a_pair := Array.make 2#usize [alpha0, alpha1]
    have hwt_dual : ∀ j : Fin 1024,
        algebraMap F G (absF ((alloc.vec.Vec.deref weights).val[j.val]'(by rw [vec_deref_val_w, hwt_l]; exact j.isLt))) =
          V2Model.NK.Rank.dualWeight_NK (toPoints5 p) j.val := fun j => by
      simpa only [vec_deref_val_w] using (by
        rw [hwt_v j.val (by rw [hwt_l]; exact j.isLt), combinedWeightFNK, map_sum]
        unfold V2Model.NK.Rank.dualWeight_NK
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl (fun k _ => by
          have hpx : alphaf = (toPoints5 p).x := rfl
          have hpk : absF kappa = (toPoints5 p).kappa := rfl
          rw [map_mul, map_pow, hpx, hpk, rawWeightFNK_eq_W_NK (toPoints5 p) zsf hzsf_param k.val j.val k.isLt j.isLt,
              mul_comm, map_mul, map_pow]))
    obtain ⟨ranks, hrk_ok, hr0, hr1, hr2, hr3⟩ :=
      ranks_joint_g_nk_refines hclr hrc hrev p pw zsf hpw_inv hzsf_param (alloc.vec.Vec.deref weights)
        (by rw [vec_deref_val_w]; exact hwt_l) (fun j hj => by simpa only [vec_deref_val_w] using hwt_c j (by rw [vec_deref_val_w] at hj; exact hj))
        hwt_dual g_ext
        (fun k => by fin_cases k; exact hgp_c ⟨27, by decide⟩; exact hgp_c ⟨28, by decide⟩; exact hgp_c ⟨29, by decide⟩)
        (fun k => by fin_cases k <;> rfl)
        a_pair (fun k => by fin_cases k; exact ha0_c; exact ha1_c) rfl rfl
        (Array.to_slice u_q) (by rw [Array.val_to_slice, u_q.property]; rfl)
        (fun qi => by simpa [Array.val_to_slice, V2.Sound.N] using huq_lt qi)
        (fun qi => by simp [Array.val_to_slice, p, his qi])
    have hhide_ok := hiding_rank_f5_nk_refines p ranks hr0 hr1 hr2 hr3
      (gp.val[27]'(by rw [gp.property]; decide)) (gp.val[28]'(by rw [gp.property]; decide))
      (hgp_c ⟨27, by decide⟩) (hgp_c ⟨28, by decide⟩)
    let h_hide := (absF (gp.val[27]'(by rw [gp.property]; decide)).lo * absF (gp.val[28]'(by rw [gp.property]; decide)).hi ≠
        absF (gp.val[27]'(by rw [gp.property]; decide)).hi * absF (gp.val[28]'(by rw [gp.property]; decide)).lo) ∧
      fourNK (V2Model.NK.Rank.blocksNK (toPoints5 p))
    let h_tr := ∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p
    by_cases hh : h_hide
    · -- Hiding rank passed -> run trace_guard_w24
      have htg := trace_guard_w24_nk_refines hrev p zsf hzsf_param pw hpw_inv (Array.to_slice u_q)
        (by rw [Array.val_to_slice, u_q.property]; rfl)
        (fun qi => by simpa [Array.val_to_slice, V2.Sound.N] using huq_lt qi)
        (fun qi => by simp [Array.val_to_slice, p, his qi])
      rcases htg with ⟨htr_ok, cr_o, full_o, htg_ok, _, _⟩ | ⟨⟨c0_bad, hc0_bad⟩, htg_err⟩
      · -- Both guards passed! Assemble header + semantic + folding + openings + paths + cert + hints!
        let pref0 := alloc.vec.Vec.with_capacity U8 (UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide)))
        obtain ⟨pref1, hp1_e, hp1_v⟩ := vec_extend_u8 pref0 (Array.to_slice MAGIC) (by simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, MAGIC])
        obtain ⟨pref2, hp2_p, hp2_v⟩ := vec_push_ok' pref1 2#u8 (by rw [hp1_v]; simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, MAGIC])
        obtain ⟨pref3, hp3_e, hp3_v⟩ := vec_extend_u8 pref2 (Array.to_slice (Array.repeat 7#usize 0#u8)) (by rw [hp2_v, hp1_v]; simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, MAGIC])
        have hp3_l : pref3.val.length = 16 := by rw [hp3_v, hp2_v, hp1_v]; simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, MAGIC]
        obtain ⟨pref4, hp4_e, hp4_v⟩ := vec_extend_u8 pref3 (alloc.vec.Vec.deref sem_bytes) (by rw [vec_deref_val_w, hsem_len, hp3_l]; decide)
        have hp4_l : pref4.val.length = 8040 := by rw [hp4_v, List.length_append, vec_deref_val_w, hsem_len, hp3_l]
        obtain ⟨pref5, hp5_e, hp5_v⟩ := vec_extend_u8 pref4 (alloc.vec.Vec.deref ob3) (by rw [vec_deref_val_w, hob3_l, hp4_l]; decide)
        have hp5_l : pref5.val.length = 9840 := by rw [hp5_v, List.length_append, vec_deref_val_w, hob3_l, hp4_l]
        obtain ⟨pref6, hp6_e, hp6_v⟩ := vec_extend_u8 pref5 (Array.to_slice inact_b) (by rw [Array.val_to_slice, inact_b.property, hp5_l]; decide)
        have hp6_l : pref6.val.length = 9880 := by rw [hp6_v, List.length_append, Array.val_to_slice, inact_b.property, hp5_l]; rfl
        obtain ⟨pref7, hp7_e, hp7_v⟩ := vec_extend_u8 pref6 (alloc.vec.Vec.deref c0_b) (by rw [vec_deref_val_w, hc0_b_len, hp6_l]; decide)
        have hp7_l : pref7.val.length = 10120 := by rw [hp7_v, List.length_append, vec_deref_val_w, hc0_b_len, hp6_l]
        obtain ⟨pref8, hp8_e, hp8_v⟩ := vec_extend_u8 pref7 (Array.to_slice folded_root) (by rw [Array.val_to_slice, folded_root.property, hp7_l]; decide)
        have hp8_l : pref8.val.length = 10152 := by rw [hp8_v, List.length_append, Array.val_to_slice, folded_root.property, hp7_l]; rfl
        obtain ⟨pref9, hp9_e, hp9_v⟩ := vec_extend_u8 pref8 (alloc.vec.Vec.deref c1_b) (by rw [vec_deref_val_w, hc1_b_len, hp8_l]; decide)
        have hp9_l : pref9.val.length = 10392 := by rw [hp9_v, List.length_append, vec_deref_val_w, hc1_b_len, hp8_l]
        obtain ⟨pref10, hp10_e, hp10_v⟩ := vec_extend_u8 pref9 (alloc.vec.Vec.deref fm_b) (by rw [vec_deref_val_w, hfm_b_len, hp9_l]; decide)
        have hp10_l : pref10.val.length = 12952 := by rw [hp10_v, List.length_append, vec_deref_val_w, hfm_b_len, hp9_l]
        obtain ⟨pref11, hap_op_ok, hp11_l, hp11_b⟩ :=
          append_openings_refines inst hash O hO.digest hrev pref10 (by omega) u_q huq_lt
            base_coeffs h1_coeffs h2_coeffs d_coeffs hbase hh1 hh2 hd (alloc.vec.Vec.deref q1)
            (by rw [vec_deref_val_w]; exact hq1_l)
            (fun j => by simpa only [vec_deref_val_w] using hq1_c j.val j.isLt)
            c1_salt_seed c2_salt_seed folded_salt_seed
        have hp11_len : pref11.val.length = 32440 := by omega
        -- Final message slice in pref11[10392..12952) equals fm_b
        have hfm_b_pref11 : ∀ j : Fin 64,
            ProverRefine2.bytes (((pref11.val.drop 10392).take 2560).drop (40 * j.val) |>.take 40) =
              decicBytes (fm.val[j.val]'(by rw [hfm_l]; exact j.isLt)) := fun j => by
          have hbl : ∀ (v : alloc.vec.Vec U8), (ProverRefine2.bytes v.val).length = v.val.length := fun _ => by simp [ProverRefine2.bytes]
          have h1 : ProverRefine2.bytes ((pref11.val.drop 10392).take 2560) = ProverRefine2.bytes fm_b.val := by
            simp only [ProverRefine2.bytes, List.map_take, List.map_drop]
            change ((ProverRefine2.bytes pref11.val).drop 10392).take 2560 = _
            rw [hp11_b, hp10_v, bytes_append, vec_deref_val_w, List.append_assoc]
            rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hbl, hp9_l]), List.nil_append,
                show 10392 - (ProverRefine2.bytes pref9.val).length = 0 by rw [hbl, hp9_l],
                List.drop_zero, List.take_append_of_le_length (by rw [hbl, hfm_b_len]), List.take_of_length_le (by rw [hbl, hfm_b_len])]; rfl
          have h2 : ProverRefine2.bytes (((pref11.val.drop 10392).take 2560).drop (40 * j.val) |>.take 40) =
              ((ProverRefine2.bytes fm_b.val).drop (40 * j.val)).take 40 := by
            rw [← h1]; simp [ProverRefine2.bytes, List.map_take, List.map_drop]
          rw [h2, hfm_b_bytes, vec_deref_val_w]
          have h40 : ∀ k : Fin 64, (decicBytes (fm.val[k.val]'(by rw [hfm_l]; exact k.isLt))).length = 40 := fun _ => decicBytes_len _
          have hfl_slice : ∀ (n : ℕ) (f : Fin n → Bytes) (hf : ∀ k, (f k).length = 40) (k : Fin n),
              (((List.ofFn f).flatten).drop (40 * k.val)).take 40 = f k := by
            intro n; induction n with
            | zero => intro _ _ k; exact Fin.elim0 k
            | succ n ihn =>
              intro f hf k
              rw [List.ofFn_succ, List.flatten_cons]
              cases k using Fin.cases with
              | zero =>
                simp [List.take_append_of_le_length (by rw [hf 0]), List.take_of_length_le (by rw [hf 0])]
              | succ k =>
                rw [Fin.val_succ, show 40 * (k.val + 1) = 40 + 40 * k.val by ring]
                rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hf 0]; omega), List.nil_append,
                    show 40 + 40 * k.val - (f 0).length = 40 * k.val by rw [hf 0]; omega]
                exact ihn (fun i => f i.succ) (fun i => hf i.succ) k
          have hof_eq : List.flatten (List.map decicBytes fm.val) =
              (List.ofFn (fun k : Fin 64 => decicBytes (fm.val[k.val]'(by rw [hfm_l]; exact k.isLt)))).flatten := by
            apply congrArg List.flatten; apply List.ext_getElem
            · simp [hfm_l]
            · intro i hi1 hi2; rw [List.getElem_map, List.getElem_ofFn]
          rw [hof_eq]; exact hfl_slice 64 _ h40 j
        -- Run append_paths step-by-step using distinct_sorted + multiproof + append_slot + build_certificate_and_hints_f5
        -- Read the replay claims after appending the last slot.
        obtain ⟨c_idx, hc_idx_ok, hc_ne, hc_le, hc_pw, hc_lt, hc_mem⟩ := distinct_sorted_refines hsort hdedup u_q false huq_lt
        obtain ⟨f_idx, hf_idx_ok, hf_ne, hf_le, hf_pw, hf_lt, hf_mem⟩ := distinct_sorted_refines hsort hdedup u_q true huq_lt
        let u_c : Exchange.Strict.Run.Locations := fun j => (Exchange.line (is j)).val
        let u_f : Exchange.Strict.Run.Locations := fun j => (is j).1.val
        have huf_eq : ∀ i : Fin 21, (u_q.val[i.val]'(by rw [u_q.property]; exact i.isLt)).val / 4 = u_f i := fun i => by
          rw [← his i, exchange_line_val]; unfold u_f; have := (is i).2.isLt; omega
        have hc_mem_uc : ∀ v : ℕ, v ∈ c_idx.val.map (·.val) ↔ ∃ j : Fin 21, u_c j = v := fun v => by
          rw [hc_mem v]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨fun ⟨i, h⟩ => ⟨i, (his i).trans h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm.trans (his i)⟩⟩
        have hf_mem_uf : ∀ v : ℕ, v ∈ f_idx.val.map (·.val) ↔ ∃ j : Fin 21, u_f j = v := fun v => by
          rw [hf_mem v]; simp only [↓reduceIte]; exact ⟨fun ⟨i, h⟩ => ⟨i, (huf_eq i).symm.trans h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm.trans (huf_eq i).symm⟩⟩
        obtain ⟨mp0, hmp0_ok, hmp0_b⟩ := multiproof_recomputed_refines inst hash
          (AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst) O hO hdedup htrunc
          (c1LeafDigest O c1_salt_seed (c1Col32 base_coeffs d_coeffs)) c1_tree hc1_comm (alloc.vec.Vec.deref c_idx) true
          (hash, true, shared256, base_coeffs, d_coeffs, c1_salt_seed) (by simpa [vec_deref_val_w] using hc_ne)
          (by simpa [vec_deref_val_w] using hc_le) (by simpa [vec_deref_val_w] using hc_pw)
          (fun x hx => by simpa using hc_lt x (by simpa [vec_deref_val_w] using hx))
          (fun sid hsid => by
            obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_c1_leaves_refines inst hash O hO.fast htr hrev hrev8
              shared256 hsh256 base_coeffs d_coeffs hbase (fun j => limbs_of_canonF _ (hd j)) c1_salt_seed sid hsid
            exact ⟨sl, hsl_ok, list_eq_fullMerkleRow O _ (256 * sid.val) sl.val hlen hsl_v⟩)
        obtain ⟨mp1, hmp1_ok, hmp1_b⟩ := multiproof_recomputed_refines inst hash
          (AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst) O hO hdedup htrunc
          (c2LeafDigest O c2_salt_seed (c2Col10 h1_coeffs h2_coeffs)) c2_tree hc2_comm (alloc.vec.Vec.deref c_idx) true
          (hash, true, shared256, h1_coeffs, h2_coeffs, c2_salt_seed) (by simpa [vec_deref_val_w] using hc_ne)
          (by simpa [vec_deref_val_w] using hc_le) (by simpa [vec_deref_val_w] using hc_pw)
          (fun x hx => by simpa using hc_lt x (by simpa [vec_deref_val_w] using hx))
          (fun sid hsid => by
            obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_c2_leaves_refines inst hash O hO.fast htr hrev hrev8
              shared256 hsh256 h1_coeffs h2_coeffs (fun j => limbs_of_canonF _ (hh1 j)) (fun j => limbs_of_canonF _ (hh2 j)) c2_salt_seed sid hsid
            exact ⟨sl, hsl_ok, list_eq_fullMerkleRow O _ (256 * sid.val) sl.val hlen hsl_v⟩)
        obtain ⟨mp2, hmp2_ok, hmp2_b⟩ := multiproof_recomputed_refines inst hash
          (AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst) O hO hdedup htrunc
          (foldedLeafDigest O folded_salt_seed (foldedCol10 (alloc.vec.Vec.deref q1) (by simpa [vec_deref_val_w] using hq1_l))) folded_tree hft_comm
          (alloc.vec.Vec.deref f_idx) true (hash, true, shared1024, q1, folded_salt_seed) (by simpa [vec_deref_val_w] using hf_ne)
          (by simpa [vec_deref_val_w] using hf_le) (by simpa [vec_deref_val_w] using hf_pw)
          (fun x hx => by have := hf_lt x (by simpa [vec_deref_val_w] using hx); simp at this; omega)
          (fun sid hsid => by
            obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_folded_leaves_g_refines inst hash O hO.fast htr hrev hrev8
              shared1024 hsh1024 (alloc.vec.Vec.deref q1) (by simpa [vec_deref_val_w] using hq1_l)
              (fun j => by simpa only [vec_deref_val_w] using hq1_c j.val j.isLt) folded_salt_seed sid hsid
            exact ⟨sl, hsl_ok, list_eq_fullMerkleRow O _ (256 * sid.val) sl.val hlen hsl_v⟩)
        have hmp0_sib : ProverRefine2.bytes mp0.val = Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c1LeafDigest O c1_salt_seed (c1Col32 base_coeffs d_coeffs)) n j)) := by
          rw [hmp0_b, vec_deref_val_w]; exact merkleSiblingsOfList_eq_siblings u_c _ _ hc_mem_uc
        have hmp1_sib : ProverRefine2.bytes mp1.val = Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c2LeafDigest O c2_salt_seed (c2Col10 h1_coeffs h2_coeffs)) n j)) := by
          rw [hmp1_b, vec_deref_val_w]; exact merkleSiblingsOfList_eq_siblings u_c _ _ hc_mem_uc
        have hmp2_sib : ProverRefine2.bytes mp2.val = Exchange.Strict.Run.siblings u_f (fun n j => value (fullMerkleLayer O (foldedLeafDigest O folded_salt_seed (foldedCol10 (alloc.vec.Vec.deref q1) (by simpa [vec_deref_val_w] using hq1_l))) n j)) := by
          rw [hmp2_b, vec_deref_val_w]; exact merkleSiblingsOfList_eq_siblings u_f _ _ hf_mem_uf
        have hmp0_le : mp0.val.length ≤ 32 * 347 := by
          have hbl : (ProverRefine2.bytes mp0.val).length = mp0.val.length := by simp [ProverRefine2.bytes]
          rw [← hbl, hmp0_sib]; exact siblings_length_bound_347 u_c _ (fun j => by have := (Exchange.line (is j)).isLt; change (Exchange.line (is j)).val ≤ 2097151; omega)
        have hmp1_le : mp1.val.length ≤ 32 * 347 := by
          have hbl : (ProverRefine2.bytes mp1.val).length = mp1.val.length := by simp [ProverRefine2.bytes]
          rw [← hbl, hmp1_sib]; exact siblings_length_bound_347 u_c _ (fun j => by have := (Exchange.line (is j)).isLt; change (Exchange.line (is j)).val ≤ 2097151; omega)
        have hmp2_le : mp2.val.length ≤ 32 * 307 := by
          have hbl : (ProverRefine2.bytes mp2.val).length = mp2.val.length := by simp [ProverRefine2.bytes]
          rw [← hbl, hmp2_sib]; exact siblings_length_bound_307 u_f _ (fun j => by have := (is j).1.isLt; change (is j).1.val ≤ 524287; omega)
        obtain ⟨pp1, hps0_ok, hpp1_l, hpp1_b⟩ := append_slot_refines pref11 mp0 347#usize (by decide) (by rw [hp11_len]; decide) hmp0_le
        obtain ⟨pp2, hps1_ok, hpp2_l, hpp2_b⟩ := append_slot_refines pp1 mp1 347#usize (by decide) (by rw [hpp1_l, hp11_len]; decide) hmp1_le
        obtain ⟨pp3, hps2_ok, hpp3_l, hpp3_b⟩ := append_slot_refines pp2 mp2 307#usize (by decide) (by rw [hpp2_l, hpp1_l, hp11_len]; decide) hmp2_le
        have hpp3_len64472 : pp3.val.length = 64472 := by rw [hpp3_l, hpp2_l, hpp1_l, hp11_len]; decide
        have hsl0 : Array.index_usize SLOT_NODES 0#usize = Result.ok 347#usize := by simp [SLOT_NODES, Array.index_usize]
        have hsl1 : Array.index_usize SLOT_NODES 1#usize = Result.ok 347#usize := by simp [SLOT_NODES, Array.index_usize]
        have hsl2 : Array.index_usize SLOT_NODES 2#usize = Result.ok 307#usize := by simp [SLOT_NODES, Array.index_usize]
        have htag2 : AspisV2Prover.transport.Variant.tag AspisV2Prover.transport.Variant.S2 = Result.ok 2#u8 := by simp [AspisV2Prover.transport.Variant.tag]
        have hprojection :
            AspisV2ProverPin8.beforeReplayNK inst pub hash true shared1024 shared256
              c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
              c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2 =
            Result.ok (core.result.Result.Ok ⟨pp3, alpha, z_arr, kappa, rho, a_pair, u_q, st35⟩) := by
          unfold AspisV2ProverPin8.beforeReplayNK
          rw [Pin9ProverHelpers.eval_at_ood_eq_of_base_canon base_coeffs h1_coeffs h2_coeffs d_coeffs z0 hbase_lt, hep0_ok, bind_ok,
              Pin9ProverHelpers.eval_at_ood_eq_of_base_canon base_coeffs h1_coeffs h2_coeffs d_coeffs z1 hbase_lt, hep1_ok, bind_ok,
              Pin9ProverHelpers.eval_at_ood_eq_of_base_canon base_coeffs h1_coeffs h2_coeffs d_coeffs z2 hbase_lt, hep2_ok, bind_ok,
              eq_f5w24_format_OOD_ENDPOINTS_BYTES, fmt_ood_endpoints_bytes, bind_ok,
              bind_lift, eq_f5w24_prover_encode_f_slice, hv0_ok, bind_ok]
          dsimp only [ob0] at hob1_ext
          simp only [hob1_ext, bind_ok, bind_lift, hv1_ok, hob2_ext, hv2_ok, hob3_ext]
          rw [eq_f5w24_verify_TranscriptF5_new, ht0, bind_ok]; dsimp only [t0] at hgp_ok
          rw [eq_f5w24_verify_TranscriptF5_sample_affine_g, hgp_ok, prod_bind_ok,
              Pin9ProverHelpers.combine_eq_of_canon base_coeffs h1_coeffs h2_coeffs d_coeffs gp hbase_lt hgp_cd, hq_ok, bind_ok]
          dsimp only [z_arr] at hpw_ok
          rw [eq_f5w24_weights_PointWeightsF5W24_new, hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hinact_ok, bind_ok, eq_aspis_core_field_decic_Decic_to_le_bytes, hinact_b_ok, bind_ok]
          dsimp only [t1] at hkap_ok
          rw [eq_f5w24_verify_TranscriptF5_scalar_f, hkap_ok, prod_bind_ok, hwt_ok, bind_ok,
              eq_f5w24_prover_round_poly_gf, hc0_ok, bind_ok,
              arr_idx_w c0 0#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 1#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 2#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 3#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 5#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 6#usize (by rw [c0.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [c0_6] at hc0_b_ok; rw [eq_f5w24_prover_encode_g_slice, hc0_b_ok, bind_ok]
          dsimp only [t2] at ha0_ok; rw [eq_f5w24_verify_TranscriptF5_scalar_g, ha0_ok, prod_bind_ok]
          rw [eq_f5w24_rank_fold_g, hq1_ok, bind_ok, eq_f5w24_rank_fold_f_to_g_dual, hw1_ok, bind_ok,
              eq_f5w24_prover_commit_folded_g, hft_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [eq_f5w24_prover_PrunedArityTree_root, hfr_ok, bind_ok,
              hdrop, bind_ok, eq_f5w24_prover_round_poly_gg, hc1_ok, bind_ok, hdrop, bind_ok,
              arr_idx_w c1 0#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 1#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 2#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 3#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 5#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 6#usize (by rw [c1.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [c1_6] at hc1_b_ok; rw [hc1_b_ok, bind_ok]
          dsimp only [p33_0] at hp33_1_ext
          rw [hp33_1_ext, bind_ok, hp33_2_ext, bind_ok]
          dsimp only [t3] at ha1_ok; rw [ha1_ok, prod_bind_ok]
          rw [hfm_ok, bind_ok, hfm_b_ok, bind_ok]
          dsimp only [t4] at hq_scan_ok; rw [eq_f5w24_verify_TranscriptF5_queries, hq_scan_ok, prod_bind_ok]
          rw [hqr, hbr_ok, bind_ok]; dsimp only; rw [hrho_ok, bind_ok,
              arr_idx_w gp 27#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 28#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 29#usize (by rw [gp.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [g_ext, a_pair] at hrk_ok; rw [hrk_ok, bind_ok, hhide_ok, bind_ok]
          rw [decide_eq_true hh, ite_eq_left rfl, htg_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [eq_f5w24_format_OFF_CERTIFICATE, fmt_off_certificate, bind_ok]
          dsimp only [pref0] at hp1_e
          rw [eq_f5w24_format_MAGIC, hp1_e, bind_ok, eq_transport_Variant_tag, htag2, bind_ok, hp2_p, bind_ok, hp3_e, bind_ok,
              hp4_e, bind_ok, hp5_e, bind_ok, hp6_e, bind_ok, hp7_e, bind_ok,
              hp8_e, bind_ok, hp9_e, bind_ok, hp10_e, bind_ok,
              Pin9ProverHelpers.append_openings_eq_of_canon inst hash _ _ base_coeffs h1_coeffs h2_coeffs d_coeffs
                (alloc.vec.Vec.deref q1) c1_salt_seed c2_salt_seed folded_salt_seed hh1_cq hh2_cq hd_cq hq1_cd,
              hap_op_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          unfold AspisV2ProverPin8.beforeCertNK
          rw [eq_f5w24_prover_distinct_sorted, hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
          rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp0_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp1_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp2_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, eq_f5w24_format_SLOT_NODES, eq_f5w24_prover_append_paths_append_slot,
              hsl0, bind_ok, hps0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl1, bind_ok, hps1_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl2, bind_ok, hps2_ok, prod_bind_ok, hbr_ok, bind_ok]
        obtain ⟨rel_cl, qry_cl, hrep_pp3⟩ := hrep.at_call hprojection
        have hfm_pp3 : ∀ j : Fin 64,
            ProverRefine2.bytes ((((alloc.vec.Vec.deref pp3).val.drop 10392).take 2560).drop (40 * j.val) |>.take 40) =
              decicBytes (fm.val[j.val]'(by rw [hfm_l]; exact j.isLt)) := fun j => by
          have hbl : ∀ (v : alloc.vec.Vec U8), (ProverRefine2.bytes v.val).length = v.val.length := fun _ => by simp [ProverRefine2.bytes]
          have h1 : ProverRefine2.bytes ((pp3.val.drop 10392).take 2560) = ProverRefine2.bytes ((pref11.val.drop 10392).take 2560) := by
            simp only [ProverRefine2.bytes, List.map_take, List.map_drop]
            change ((ProverRefine2.bytes pp3.val).drop 10392).take 2560 = ((ProverRefine2.bytes pref11.val).drop 10392).take 2560
            rw [hpp3_b, hpp2_b, hpp1_b, List.append_assoc, List.append_assoc]
            rw [List.drop_append_of_le_length (by rw [hbl, hp11_len]; decide),
                List.take_append_of_le_length (by rw [List.length_drop, hbl, hp11_len]; decide)]
          have h2 : ProverRefine2.bytes ((((alloc.vec.Vec.deref pp3).val.drop 10392).take 2560).drop (40 * j.val) |>.take 40) =
              ProverRefine2.bytes (((pref11.val.drop 10392).take 2560).drop (40 * j.val) |>.take 40) := by
            rw [vec_deref_val_w]
            simp only [ProverRefine2.bytes, List.map_take, List.map_drop] at h1 ⊢
            rw [h1]
          rw [h2]; exact hfm_b_pref11 j
        obtain ⟨proof, hcert_ok, hproof_l, hproof_b⟩ :=
          build_certificate_and_hints_f5_nk_refines inst hash O hO.digest htr hie pub (alloc.vec.Vec.deref pp3)
            (by rw [vec_deref_val_w]; exact hpp3_len64472) p zsf hzsf_param alpha hα_c (fun _ => rfl)
            z_arr hz_arr_c (fun _ => rfl) kappa rho hkap_c hrho_c rfl a_pair
            (fun k => by fin_cases k; exact ha0_c; exact ha1_c) rfl rfl u_q is his st35 rel_cl qry_cl
            (fun j => fm.val[j.val]'(by rw [hfm_l]; exact j.isLt)) (fun j => hfm_c j.val (by omega))
            hfm_pp3 hrep_pp3
        have hcert_len : (certSumcheckTrace O
            (fun j => if hj : j < 64 then absG (fm.val[j]'(by rw [hfm_l]; exact hj)) else 0)
            (fun j => (∑ k : Fin 8, dualRawWeightGNK p.x zsf k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)) +
              algebraMap F G (RO.reduce sampleBasis (value (O (octets (value (O (octets (value st35) ++ [0, (160 + 49).toUInt8] ++ le32 80 ++ (decicBytes rel_cl ++ decicBytes qry_cl)))) ++ [1])))) *
              (∑ i : Fin 21, algebraMap F G (absF rho ^ i.val) * algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (is i)).val) j 6)))
            (O (octets (value (O (octets (value st35) ++ [0, (160 + 49).toUInt8] ++ le32 80 ++ (decicBytes rel_cl ++ decicBytes qry_cl)))) ++ [2]))
            6 le_rfl).2.1.length = 480 := by
          have htr_l : ∀ (f0 u0 : ℕ → G) (st : Block) (k : ℕ) (hk : k ≤ 6), (certSumcheckTrace O f0 u0 st k hk).2.1.length = 80 * k := by
            intro f0 u0 st k; induction k with
            | zero => intro _; rw [certSumcheckTrace_zero]; rfl
            | succ k ih => intro hk; rw [certSumcheckTrace_succ]; dsimp only; rw [List.length_append, ih (by omega)]; simp [le32]; omega
          exact htr_l _ _ _ 6 le_rfl
        refine ⟨core.result.Result.Ok (proof, ranks), ?_,
          ProverRefine2.bytes ob3.val, ProverRefine2.bytes inact_b.val, ProverRefine2.bytes c0_b.val,
          ProverRefine2.bytes c1_b.val, ProverRefine2.bytes fm_b.val, folded_root, gp, kappa, alpha0, alpha1,
          q1, hq1_l, u_q, v_q, last_blk, d_q,
          by simp [ProverRefine2.bytes, hob3_l], by simp [ProverRefine2.bytes, inact_b.property],
          by simp [ProverRefine2.bytes, hc0_b_len], by simp [ProverRefine2.bytes, hc1_b_len],
          by simp [ProverRefine2.bytes, hfm_b_len], hq_good, hq_scan8,
          Or.inr ⟨hv_eq, is, his, Or.inr ⟨hh, htr_ok, proof, ranks, _, rfl, hproof_l, hcert_len, ?_⟩⟩⟩
        · rw [hprefix_to_cf2, hqr, hbr_ok, bind_ok]; dsimp only; rw [bind_lift, hrho_ok, bind_ok,
              arr_idx_w gp 27#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 28#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 29#usize (by rw [gp.property]; decide), bind_ok, bind_lift]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [g_ext, a_pair] at hrk_ok; rw [hrk_ok, bind_ok, hhide_ok, bind_ok]
          rw [decide_eq_true hh, ite_eq_left rfl, bind_lift, htg_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [eq_f5w24_format_OFF_CERTIFICATE, fmt_off_certificate, bind_ok, bind_lift]
          dsimp only [pref0] at hp1_e
          rw [eq_f5w24_format_MAGIC, hp1_e, bind_ok, eq_transport_Variant_tag, htag2, bind_ok, hp2_p, bind_ok, bind_lift, hp3_e, bind_ok,
              hp4_e, bind_ok, hp5_e, bind_ok, bind_lift, hp6_e, bind_ok, hp7_e, bind_ok,
              bind_lift, hp8_e, bind_ok, hp9_e, bind_ok, hp10_e, bind_ok,
              Pin9ProverHelpers.append_openings_eq_of_canon inst hash _ _ base_coeffs h1_coeffs h2_coeffs d_coeffs
                (alloc.vec.Vec.deref q1) c1_salt_seed c2_salt_seed folded_salt_seed hh1_cq hh2_cq hd_cq hq1_cd,
              hap_op_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          unfold AspisV2ProverPin8.f5w24_prover.append_paths
          rw [eq_f5w24_prover_distinct_sorted, hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
          rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp0_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp1_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp2_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, eq_f5w24_format_SLOT_NODES, eq_f5w24_prover_append_paths_append_slot,
              hsl0, bind_ok, hps0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl1, bind_ok, hps1_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl2, bind_ok, hps2_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hcert_ok, bind_ok, hbr_ok, bind_ok]
        · rw [hproof_b]
          simp only [vec_deref_val_w, hpp3_b, hpp2_b, hpp1_b, hp11_b,
            hp10_v, bytes_append, hp9_v, hp8_v, hp7_v, hp6_v, hp5_v, hp4_v, hp3_v, hp2_v, hp1_v]
          have hhdr : ProverRefine2.bytes pref0.val ++ ProverRefine2.bytes (Array.to_slice MAGIC).val ++
              ProverRefine2.bytes [2#u8] ++ ProverRefine2.bytes (Array.to_slice (Array.repeat 7#usize 0#u8)).val =
              V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes := by
            rw [← magic_s2_header_eq_wire_headerBytes_nk]
            simp [pref0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice,
              Array.repeat_val, ProverRefine2.bytes, ProverRefine2.byte]
          have hl0 : mp0.val.length = (ProverRefine2.bytes mp0.val).length := by simp [ProverRefine2.bytes]
          have hl1 : mp1.val.length = (ProverRefine2.bytes mp1.val).length := by simp [ProverRefine2.bytes]
          have hl2 : mp2.val.length = (ProverRefine2.bytes mp2.val).length := by simp [ProverRefine2.bytes]
          rw [hl0, hl1, hl2, hmp0_sib, hmp1_sib, hmp2_sib, hhdr]
          simp only [Array.val_to_slice, octets_value, UScalar.ofNatCore_val_eq, List.append_assoc]
          have hop_eq : (List.ofFn (fun i : Fin 21 =>
                openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs
                  (fun j => absG (q1.val[j.val]'(by rw [hq1_l]; exact j.isLt)))
                  c1_salt_seed c2_salt_seed folded_salt_seed
                  (u_q.val[i.val]'(by rw [u_q.property]; exact i.isLt)).val (huq_lt i))).flatten =
              (List.ofFn (fun j : Fin 21 =>
                openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs
                  (fun k => absG (q1.val[k.val]'(by rw [hq1_l]; exact k.isLt)))
                  c1_salt_seed c2_salt_seed folded_salt_seed
                  (Exchange.line (is j)).val (Exchange.line (is j)).isLt)).flatten := by
            apply congrArg List.flatten; apply congrArg List.ofFn; funext j
            simp only [his j]
          rw [hop_eq]
      · -- Trace guard rejected -> Err Rejected
        have hnot_tr : ¬ h_tr := fun h => by have := h c0_bad; omega
        refine ⟨core.result.Result.Err AspisV2Prover.verifier.Error.Rejected, ?_,
          ProverRefine2.bytes ob3.val, ProverRefine2.bytes inact_b.val, ProverRefine2.bytes c0_b.val,
          ProverRefine2.bytes c1_b.val, ProverRefine2.bytes fm_b.val, folded_root, gp, kappa, alpha0, alpha1,
          q1, hq1_l, u_q, v_q, last_blk, d_q,
          by simp [ProverRefine2.bytes, hob3_l], by simp [ProverRefine2.bytes, inact_b.property],
          by simp [ProverRefine2.bytes, hc0_b_len], by simp [ProverRefine2.bytes, hc1_b_len],
          by simp [ProverRefine2.bytes, hfm_b_len], hq_good, hq_scan8,
          Or.inr ⟨hv_eq, is, his, Or.inl ⟨fun h => hnot_tr h.2, rfl⟩⟩⟩
        rw [hprefix_to_cf2, hqr, hbr_ok, bind_ok]; dsimp only; rw [bind_lift, hrho_ok, bind_ok,
            arr_idx_w gp 27#usize (by rw [gp.property]; decide), bind_ok,
            arr_idx_w gp 28#usize (by rw [gp.property]; decide), bind_ok,
            arr_idx_w gp 29#usize (by rw [gp.property]; decide), bind_ok, bind_lift]
        simp only [UScalar.ofNatCore_val_eq]
        dsimp only [g_ext, a_pair] at hrk_ok; rw [hrk_ok, bind_ok, hhide_ok, bind_ok]
        rw [decide_eq_true hh, ite_eq_left rfl, bind_lift, htg_err, bind_ok, hbr_err, bind_ok]; dsimp only
        rw [hfrom_res]
    · -- Hiding rank rejected -> Err Rejected
      refine ⟨core.result.Result.Err AspisV2Prover.verifier.Error.Rejected, ?_,
        ProverRefine2.bytes ob3.val, ProverRefine2.bytes inact_b.val, ProverRefine2.bytes c0_b.val,
        ProverRefine2.bytes c1_b.val, ProverRefine2.bytes fm_b.val, folded_root, gp, kappa, alpha0, alpha1,
        q1, hq1_l, u_q, v_q, last_blk, d_q,
        by simp [ProverRefine2.bytes, hob3_l], by simp [ProverRefine2.bytes, inact_b.property],
        by simp [ProverRefine2.bytes, hc0_b_len], by simp [ProverRefine2.bytes, hc1_b_len],
        by simp [ProverRefine2.bytes, hfm_b_len], hq_good, hq_scan8,
        Or.inr ⟨hv_eq, is, his, Or.inl ⟨fun h => hh h.1, rfl⟩⟩⟩
      rw [hprefix_to_cf2, hqr, hbr_ok, bind_ok]; dsimp only; rw [bind_lift, hrho_ok, bind_ok,
          arr_idx_w gp 27#usize (by rw [gp.property]; decide), bind_ok,
          arr_idx_w gp 28#usize (by rw [gp.property]; decide), bind_ok,
          arr_idx_w gp 29#usize (by rw [gp.property]; decide), bind_ok, bind_lift]
      simp only [UScalar.ofNatCore_val_eq]
      dsimp only [g_ext, a_pair] at hrk_ok; rw [hrk_ok, bind_ok, hhide_ok, bind_ok]
      rw [decide_eq_false hh, ite_eq_right (by decide : ¬ (false = true))]

#print axioms prove_opening_nk_refines

end V2.NKWallet.Arith
