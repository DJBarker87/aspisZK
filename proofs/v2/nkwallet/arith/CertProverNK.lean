import nkwallet.arith.PointWeightsProverNK
import nkwallet.arith.Pin9ProverHelpers
import WireAssemblyPart1

/-!
# V2-PIN-8 Certificate and Path-Assembly Prover Refinement (`CertProverNK`)

Refines `AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5` (under
`VerifierReplaySpecNK` and `PointWeightsProverNK.point_weights_dual_raw_g_nk_refines`) and
`AspisV2ProverPin8.f5w24_prover.append_paths`.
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

/-- V2-PIN-8 verifier front-end replay specification on the assembled prefix with 900 zero bytes,
calling `AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof`. -/
structure VerifierReplaySpecNK {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H)
    (pub : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hash : H) (prefix_with_nodes : Slice U8)
    (alpha_pt : Array Quintic 10#usize)
    (z_pts : Array QuinticCirclePoint 3#usize) (kappa rho : Quintic)
    (alpha_g : Array Decic 2#usize) (queries : Array U32 21#usize)
    (state_after35 : Block) (rel_claim query_claim : Decic) : Prop where
  from_proof_ok : ∀ (buf2 : alloc.vec.Vec U8),
    buf2.val = prefix_with_nodes.val ++ List.replicate 900 0#u8 →
    ∃ (val : AspisV2Prover.f5w24_verify.PreparedF5W24) (g1 : Array Decic 30#usize),
      AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof inst pub (alloc.vec.Vec.deref buf2) hash
        (Array.repeat 30#usize Decic.ZERO) = Result.ok (core.result.Result.Ok val, g1) ∧
      val.queries = queries ∧ val.rho = rho ∧ val.alpha = alpha_g ∧
      val.point_alpha = alpha_pt ∧ val.z = z_pts ∧ val.kappa = kappa ∧
      val.state = state_after35 ∧ CanonG val.claim ∧
      ∀ (hints : alloc.vec.Vec U8),
        AspisV2Prover.f5w24_one_tx.compute_geometry_hints_f5 queries = Result.ok (core.result.Result.Ok hints) →
        ∃ (geo : AspisV2Prover.f5w24_one_tx.QueryGeometryF5) (proj : AspisV2Prover.f5w24_one_tx.ProjectedF5)
          (merged : Array Decic 4#usize) (lhs1 rhs1 : Decic) (w : Array Quintic 21#usize)
          (openings : Slice U8) (r0_sl r1_sl : Slice U8) (c_mid : Decic),
          AspisV2Prover.f5w24_one_tx.checked_geometry_f5 queries (alloc.vec.Vec.deref hints) = Result.ok (core.result.Result.Ok geo) ∧
          (∃ hlz : geo.line_z.val.length = 21,
            (∀ i : Fin 21, CanonM31 (geo.line_z.val[i.val]'(by rw [hlz]; exact i.isLt))) ∧
            (∀ i : Fin 21,
              absM31 (geo.line_z.val[i.val]'(by rw [hlz]; exact i.isLt)) =
                replayLineZ (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val)) ∧
          AspisV2Prover.f5w24_weights.powers_f 21#usize rho = Result.ok w ∧
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2
            { start := UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide)),
              «end» := UScalar.ofNatCore 32440 (usize_lt_pow_big _ (by decide)) } = Result.ok openings ∧
          Pin9ProverScan.FoldedLeavesCanon openings ∧
          AspisV2Prover.f5w24_one_tx.projected_f5 w geo = Result.ok (core.result.Result.Ok proj) ∧
          AspisV2Prover.f5w24_one_tx.joint_base_g openings g1 proj.circle = Result.ok (core.result.Result.Ok merged) ∧
          AspisV2Prover.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w (alloc.vec.Vec.deref proj.line)
            alpha_g merged = Result.ok (lhs1, rhs1, query_claim) ∧
          core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs1 rhs1 = Result.ok false ∧
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2
            { start := UScalar.ofNatCore 9880 (usize_lt_pow_big _ (by decide)),
              «end» := UScalar.ofNatCore 10120 (usize_lt_pow_big _ (by decide)) } = Result.ok r0_sl ∧
          AspisV2Prover.f5w24_one_tx.finish_relation_round_g r0_sl (alpha_g.val[0]'(by rw [alpha_g.property]; decide)) val.claim =
            Result.ok (core.result.Result.Ok c_mid) ∧
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2
            { start := UScalar.ofNatCore 10152 (usize_lt_pow_big _ (by decide)),
              «end» := UScalar.ofNatCore 10392 (usize_lt_pow_big _ (by decide)) } = Result.ok r1_sl ∧
          AspisV2Prover.f5w24_one_tx.finish_relation_round_g r1_sl (alpha_g.val[1]'(by rw [alpha_g.property]; decide)) c_mid =
            Result.ok (core.result.Result.Ok rel_claim)

theorem build_certificate_and_hints_f5_nk_refines {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (htr : TryReserveExactSpec) (hie : ResultIsErrSpec)
    (pub : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (prefix_with_nodes : Slice U8) (hp_len : prefix_with_nodes.val.length = 64472)
    (p : Points) (zs : Fin 3 → F × F)
    (_hzs : ∀ q : Fin 3, let t := p.t q; zs q = ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)))
    (alpha_pt : Array Quintic 10#usize)
    (hα_c : ∀ i : Fin 10, CanonF (alpha_pt.val[i.val]'(by rw [alpha_pt.property]; exact i.isLt)))
    (hα_v : ∀ i : Fin 10, absF (alpha_pt.val[i.val]'(by rw [alpha_pt.property]; exact i.isLt)) = p.x i)
    (z_pts : Array QuinticCirclePoint 3#usize)
    (hz_c : ∀ q : Fin 3, CanonF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).x ∧
      CanonF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).y)
    (hz_v : ∀ q : Fin 3, (absF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).x,
      absF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).y) = zs q)
    (kappa rho : Quintic) (hkap_c : CanonF kappa) (hrho_c : CanonF rho)
    (hkap_v : absF kappa = p.kappa)
    (alpha_g : Array Decic 2#usize)
    (hag_c : ∀ k : Fin 2, CanonG (alpha_g.val[k.val]'(by rw [alpha_g.property]; exact k.isLt)))
    (ha0_v : absG (alpha_g.val[0]'(by rw [alpha_g.property]; decide)) = p.alpha)
    (ha1_v : absG (alpha_g.val[1]'(by rw [alpha_g.property]; decide)) = p.beta)
    (queries : Array U32 21#usize) (is : Fin 21 → Line₁)
    (his : ∀ j : Fin 21, (Exchange.line (is j)).val = (queries.val[j.val]'(by rw [queries.property]; exact j.isLt)).val)
    (state_after35 : Block) (rel_claim query_claim : Decic)
    (final_msg_vals : Fin 64 → Decic) (hfm_c : ∀ j : Fin 64, CanonG (final_msg_vals j))
    (hfm_b : ∀ j : Fin 64,
      ProverRefine2.bytes (((prefix_with_nodes.val.drop 10392).take 2560).drop (40 * j.val) |>.take 40) =
        decicBytes (final_msg_vals j))
    (hrep : VerifierReplaySpecNK inst pub hash prefix_with_nodes alpha_pt z_pts kappa rho alpha_g queries
      state_after35 rel_claim query_claim) :
    let claims_key : Bytes := octets (value state_after35) ++ [0, (160 + 49).toUInt8] ++ le32 80 ++
      (decicBytes rel_claim ++ decicBytes query_claim)
    let d_cl := O claims_key
    let lambda : F := RO.reduce sampleBasis (value (O (octets (value d_cl) ++ [1])))
    let st_cl := O (octets (value d_cl) ++ [2])
    let f0 : ℕ → G := fun j => if hj : j < 64 then absG (final_msg_vals ⟨j, hj⟩) else 0
    let rel0 : ℕ → G := fun j =>
      ∑ k : Fin 8, dualRawWeightGNK p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)
    let qry0 : ℕ → G := fun j =>
      ∑ i : Fin 21, algebraMap F G (absF rho ^ i.val) *
        algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (is i)).val) j 6)
    let u0 : ℕ → G := fun j => rel0 j + algebraMap F G lambda * qry0 j
    ∃ out : alloc.vec.Vec U8,
      AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5 inst pub prefix_with_nodes hash =
        Result.ok (core.result.Result.Ok out) ∧
      out.val.length = 65372 ∧
      ProverRefine2.bytes out.val =
        ProverRefine2.bytes prefix_with_nodes.val ++
        (certSumcheckTrace O f0 u0 st_cl 6 le_rfl).2.1 ++
        (List.ofFn (fun j : Fin 21 =>
          (List.ofFn (fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor (is j) k)⁻¹).val)).flatten)).flatten := by
  dsimp only
  let claims_key : Bytes := octets (value state_after35) ++ [0, (160 + 49).toUInt8] ++ le32 80 ++
    (decicBytes rel_claim ++ decicBytes query_claim)
  let d_cl := O claims_key
  let lambda : F := RO.reduce sampleBasis (value (O (octets (value d_cl) ++ [1])))
  let st_cl := O (octets (value d_cl) ++ [2])
  let f0 : ℕ → G := fun j => if hj : j < 64 then absG (final_msg_vals ⟨j, hj⟩) else 0
  let rel0 : ℕ → G := fun j =>
    ∑ k : Fin 8, dualRawWeightGNK p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)
  let qry0 : ℕ → G := fun j =>
    ∑ i : Fin 21, algebraMap F G (absF rho ^ i.val) *
      algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (is i)).val) j 6)
  let u0 : ℕ → G := fun j => rel0 j + algebraMap F G lambda * qry0 j
  let pb := UScalar.ofNatCore 65372 (usize_lt_pow_big _ (by decide))
  let buf0 := alloc.vec.Vec.with_capacity U8 pb
  obtain ⟨buf1, hext_b1, hb1_v⟩ := vec_extend_u8 buf0 prefix_with_nodes (by simp [buf0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hp_len])
  have hb1_l : buf1.val.length = 64472 := by rw [hb1_v]; simp [buf0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hp_len]
  have hpb_v : pb.val = 65372 := rfl
  obtain ⟨buf2, hres_b2, hb2_v⟩ := vec_resize_u8_ok buf1 pb 0#u8 (by rw [hb1_l, hpb_v]; decide) (by rw [hpb_v]; decide)
  have hb2_eq : buf2.val = prefix_with_nodes.val ++ List.replicate 900 0#u8 := by
    rw [hb2_v, hb1_l, hpb_v, hb1_v]; simp [buf0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  have hb2_len : buf2.val.length = 65372 := by rw [hb2_eq, List.length_append, List.length_replicate, hp_len]
  obtain ⟨val, g1, hfp_ok, hvq, hvr, hva, hvpa, hvz, hvk, hvs, _, hgeo_all⟩ := hrep.from_proof_ok buf2 hb2_eq
  obtain ⟨hints, hhints_ok, hhints_l, hhints_b⟩ := compute_geometry_hints_f5_refines hie queries is his
  obtain ⟨geo, proj, merged, lhs1, rhs1, w21, openings, r0_sl, r1_sl, c_mid,
    hgeo_ok, ⟨hgeo_lz_l, hgeo_lz_c, hgeo_lz_v⟩, hw21_ok, hop_ok, hop_fc, hproj_ok, hjb_ok, hls_ok,
    hne_ok, hr0_ok, hfr0_ok, hr1_ok, hfr1_ok⟩ := hgeo_all hints hhints_ok
  -- Also characterize w21 via powers_f_refines
  obtain ⟨w21', hw21'_ok, hw21'_c, hw21'_v⟩ := powers_f_refines 21#usize (by decide) (by decide) rho hrho_c
  have hw21_eq : w21 = w21' := by
    have hsp : Aeneas.Std.WP.spec (Result.ok w21) (fun x => x = w21) := (Aeneas.Std.WP.spec_ok w21).mpr rfl
    rw [hw21_ok.symm.trans hw21'_ok] at hsp
    exact ((Aeneas.Std.WP.spec_ok w21').mp hsp).symm
  subst hw21_eq
  -- PointWeightsF5W24.new + powers_f 8 kappa
  obtain ⟨pw, hpw_ok, hpw_inv⟩ := point_weights_new_refines htr alpha_pt hα_c z_pts hz_c
  obtain ⟨kp, hkp_ok, hkp_c, hkp_v⟩ := powers_f_refines 8#usize (by decide) (by decide) kappa hkap_c
  -- Slice final_msg = buf2[10392..12952)
  obtain ⟨fm_sl, hfm_sl_ok, hfm_sl_v⟩ := vec_index_range_u8_ok buf2
    (UScalar.ofNatCore 10392 (usize_lt_pow_big _ (by decide)))
    (UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide))) (by decide) (by rw [hb2_len]; decide)
  have hfm_sl_eq : fm_sl.val = (prefix_with_nodes.val.drop 10392).take 2560 := by
    rw [hfm_sl_v, hb2_eq]
    change ((prefix_with_nodes.val ++ List.replicate 900 0#u8).drop 10392).take (12952 - 10392) = _
    rw [List.drop_append_of_le_length (by rw [hp_len]; decide), List.take_append_of_le_length (by rw [List.length_drop, hp_len]; decide)]
  have hfm_sl_l : fm_sl.val.length = 2560 := by rw [hfm_sl_eq, List.length_take, List.length_drop, hp_len]; decide
  -- Loop 0: read 64 Decics from final_msg
  have hloop0 : ∃ f1 : alloc.vec.Vec Decic,
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0 { start := 0#usize, «end» := 64#usize } fm_sl
        (alloc.vec.Vec.with_capacity Decic 64#usize) = Result.ok f1 ∧
      ∃ hf1l : f1.val.length = 64,
      (∀ j (hj : j < f1.val.length), CanonG (f1.val[j]'hj)) ∧
      ∀ j (hj : j < 64), absG (f1.val[j]'(by rw [hf1l]; exact hj)) = f0 j := by
    have hrec : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 64) (acc : alloc.vec.Vec Decic)
        (hal : acc.val.length = j.val) (hac : ∀ k (hk : k < acc.val.length), CanonG (acc.val[k]'hk))
        (hav : ∀ k (hk : k < j.val), absG (acc.val[k]'(by rw [hal]; exact hk)) = f0 k),
        ∃ out : alloc.vec.Vec Decic,
          AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0 { start := j, «end» := 64#usize } fm_sl acc = Result.ok out ∧
          ∃ hol : out.val.length = 64, (∀ k (hk : k < out.val.length), CanonG (out.val[k]'hk)) ∧
          ∀ k (hk : k < 64), absG (out.val[k]'(by rw [hol]; exact hk)) = f0 k := by
      intro rem; induction rem with
      | zero =>
        intro j hj acc hal hac hav
        have hje : j = 64#usize := UScalar.val_eq_imp _ _ (by change j.val = 64; omega)
        subst hje; refine ⟨acc, ?_, ⟨hal, hac, hav⟩⟩
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0; rw [loop]; dsimp only
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0.body
        rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro j hj acc hal hac hav
        have hjlt : j.val < 64 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt_w j 64#usize hjlt (by decide)
        have hfg := field_g_refines fm_sl j (final_msg_vals ⟨j.val, hjlt⟩) (by omega) (by omega)
          (by rw [hfm_sl_eq]; exact hfm_b ⟨j.val, hjlt⟩)
        obtain ⟨acc1, hp1, ha1_v⟩ := vec_push_ok' acc (final_msg_vals ⟨j.val, hjlt⟩) (by omega)
        have ha1_l : acc1.val.length = j1.val := by rw [ha1_v, List.length_append, hal]; rfl
        obtain ⟨out, hrest, ⟨hol, hoc, hoa⟩⟩ := ih j1 (by change j.val + 1 + rem = 64; omega) acc1 ha1_l
          (fun k hk => by
            by_cases hkj : k < j.val
            · have : acc1.val[k]'hk = acc.val[k]'(by omega) := by simp [ha1_v, List.getElem_append_left (by omega : k < acc.val.length)]
              rw [this]; exact hac k _
            · have hke : k = j.val := by rw [ha1_v, List.length_append, List.length_singleton, hal] at hk; omega
              subst hke
              have hacc_eq : acc1.val[j.val]'hk = final_msg_vals ⟨j.val, hjlt⟩ := by
                simp [ha1_v, List.getElem_append_right (by omega : acc.val.length ≤ j.val), hal]
              rw [hacc_eq]; exact hfm_c ⟨j.val, hjlt⟩)
          (fun k hk => by
            by_cases hkj : k < j.val
            · have hacc_eq : acc1.val[k]'(by rw [ha1_l]; exact hk) = acc.val[k]'(by rw [hal]; exact hkj) := by
                simp [ha1_v, List.getElem_append_left (by omega : k < acc.val.length)]
              rw [hacc_eq]; exact hav k hkj
            · have hke : k = j.val := by change k < j.val + 1 at hk; omega
              subst hke
              have hacc_eq : acc1.val[j.val]'(by rw [ha1_l]; exact hk) = final_msg_vals ⟨j.val, hjlt⟩ := by
                simp [ha1_v, List.getElem_append_right (by omega : acc.val.length ≤ j.val), hal]
              rw [hacc_eq]; simp [f0, hjlt])
        refine ⟨out, ?_, ⟨hol, hoc, hoa⟩⟩
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0; rw [loop]; dsimp only
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hfg, bind_ok, hp1, bind_ok, bind_ok]; exact hrest
    exact hrec 64 0#usize (by decide) _ (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
      (fun _ h => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at h) (fun _ h => by simp at h)
  obtain ⟨f1, hf1_ok, ⟨hf1_l, hf1_c, hf1_v⟩⟩ := hloop0
  -- Loop 1: relation1[j] = ∑ k < 8, dual_raw_g pw k j alpha_g * kp[k] = rel0 j
  have hpw_inv' : PointWeightsInv p.x zs pw := by
    have hα_eq : (fun i : Fin 10 => absF (alpha_pt.val[i.val]'(by rw [alpha_pt.property]; exact i.isLt))) = p.x := funext hα_v
    have hz_eq : (fun q : Fin 3 => (absF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).x,
      absF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).y)) = zs := funext hz_v
    exact hα_eq ▸ hz_eq ▸ hpw_inv
  have hloop1 : ∃ rel1 : alloc.vec.Vec Decic,
      AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1 { start := 0#usize, «end» := 64#usize } alpha_g pw kp
        (alloc.vec.Vec.with_capacity Decic 64#usize) = Result.ok rel1 ∧
      ∃ hl : rel1.val.length = 64, (∀ j (hj : j < rel1.val.length), CanonG (rel1.val[j]'hj)) ∧
      ∀ j (hj : j < 64), absG (rel1.val[j]'(by rw [hl]; exact hj)) = rel0 j := by
    have hinner : ∀ (j : Usize) (hj : j.val < 64),
        ∃ acc : Decic,
          AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0 { start := 0#usize, «end» := 8#usize }
            alpha_g pw kp j Decic.ZERO = Result.ok acc ∧
          CanonG acc ∧ absG acc = rel0 j.val := by
      intro j hj
      have hrec : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = 8) (acc : Decic) (ha : CanonG acc),
          ∃ out : Decic,
            AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0 { start := k, «end» := 8#usize }
              alpha_g pw kp j acc = Result.ok out ∧
            CanonG out ∧ absG out = absG acc + ∑ d : Fin rem,
              dualRawWeightGNK p.x zs (k.val + d.val) j.val p.alpha p.beta * algebraMap F G (p.kappa ^ (k.val + d.val)) := by
        intro rem; induction rem with
        | zero =>
          intro k hk acc ha
          have hke : k = 8#usize := UScalar.val_eq_imp _ _ (by change k.val = 8; omega)
          subst hke; refine ⟨acc, ?_, ha, by simp⟩
          unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0; rw [loop]; dsimp only
          unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0.body
          rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
        | succ rem ih =>
          intro k hk acc ha
          have hklt : k.val < 8 := by omega
          let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_big _ (by omega))
          have hnext := usize_range_next_lt_w k 8#usize hklt (by decide)
          obtain ⟨d, hd_ok, cd, ad⟩ := point_weights_dual_raw_g_nk_refines p.x zs pw hpw_inv' k j hklt hj alpha_g (hag_c ⟨0, by decide⟩) (hag_c ⟨1, by decide⟩)
          have hgk := arr_idx_w kp k (by rw [kp.property]; exact hklt)
          obtain ⟨d1, hd1_ok, cd1, ad1⟩ := g_mul_f d (kp.val[k.val]'(by rw [kp.property]; exact hklt)) cd (hkp_c ⟨k.val, hklt⟩)
          obtain ⟨acc1, ha1_ok, ca1, aa1⟩ := g_add acc d1 ha cd1
          obtain ⟨out, hrest, cout, aout⟩ := ih k1 (by change k.val + 1 + rem = 8; omega) acc1 ca1
          refine ⟨out, ?_, cout, ?_⟩
          · have hbody : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0.body alpha_g pw kp j { start := k, «end» := 8#usize } acc =
                Result.ok (ControlFlow.cont ({ start := k1, «end» := 8#usize }, acc1)) := by
              unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0.body
              rw [hnext, prod_bind_ok]; dsimp only
              rw [hd_ok, bind_ok, hgk, bind_ok, eq_aspis_core_field_decic_Decic_mul_f, hd1_ok, bind_ok, eq_aspis_core_field_decic_Decic_add, ha1_ok, bind_ok]
            unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0; rw [loop]; dsimp only
            rw [hbody, bind_ok]
            exact hrest
          · rw [aout, aa1, ad1, ad, ha0_v, ha1_v, hkp_v ⟨k.val, hklt⟩, hkap_v, Fin.sum_univ_succ (n := rem)]
            have hrest_s : ∑ d : Fin rem, dualRawWeightGNK p.x zs (k1.val + d.val) j.val p.alpha p.beta * algebraMap F G (p.kappa ^ (k1.val + d.val)) =
                ∑ d : Fin rem, dualRawWeightGNK p.x zs (k.val + d.succ.val) j.val p.alpha p.beta * algebraMap F G (p.kappa ^ (k.val + d.succ.val)) := by
              apply Finset.sum_congr rfl; intro d _
              have : k1.val + d.val = k.val + d.succ.val := by change k.val + 1 + d.val = k.val + (d.val + 1); omega
              rw [this]
            rw [hrest_s]; simp only [Fin.val_zero, Nat.add_zero]; ring
      obtain ⟨out, hok, cout, aout⟩ := hrec 8 0#usize (by decide) Decic.ZERO g_zero_canon
      refine ⟨out, hok, cout, ?_⟩
      rw [aout, g_zero_abs, zero_add]; apply Finset.sum_congr rfl; intro d _; simp
    have hrec : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 64) (acc : alloc.vec.Vec Decic)
        (hal : acc.val.length = j.val) (hac : ∀ k (hk : k < acc.val.length), CanonG (acc.val[k]'hk))
        (hav : ∀ k (hk : k < j.val), absG (acc.val[k]'(by rw [hal]; exact hk)) = rel0 k),
        ∃ out : alloc.vec.Vec Decic,
          AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1 { start := j, «end» := 64#usize } alpha_g pw kp acc = Result.ok out ∧
          ∃ hol : out.val.length = 64, (∀ k (hk : k < out.val.length), CanonG (out.val[k]'hk)) ∧
          ∀ k (hk : k < 64), absG (out.val[k]'(by rw [hol]; exact hk)) = rel0 k := by
      intro rem; induction rem with
      | zero =>
        intro j hj acc hal hac hav
        have hje : j = 64#usize := UScalar.val_eq_imp _ _ (by change j.val = 64; omega)
        subst hje; refine ⟨acc, ?_, ⟨hal, hac, hav⟩⟩
        unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1; rw [loop]; dsimp only
        unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1.body
        rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro j hj acc hal hac hav
        have hjlt : j.val < 64 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt_w j 64#usize hjlt (by decide)
        obtain ⟨v, hv_ok, cv, av⟩ := hinner j hjlt
        obtain ⟨acc1, hp1, ha1_v⟩ := vec_push_ok' acc v (by omega)
        have ha1_l : acc1.val.length = j1.val := by rw [ha1_v, List.length_append, hal]; rfl
        obtain ⟨out, hrest, ⟨hol, hoc, hoa⟩⟩ := ih j1 (by change j.val + 1 + rem = 64; omega) acc1 ha1_l
          (fun k hk => by
            by_cases hkj : k < j.val
            · have : acc1.val[k]'hk = acc.val[k]'(by omega) := by simp [ha1_v, List.getElem_append_left (by omega : k < acc.val.length)]
              rw [this]; exact hac k _
            · have hke : k = j.val := by rw [ha1_v, List.length_append, List.length_singleton, hal] at hk; omega
              subst hke
              have : acc1.val[j.val]'hk = v := by simp [ha1_v, List.getElem_append_right (by omega : acc.val.length ≤ j.val), hal]
              rw [this]; exact cv)
          (fun k hk => by
            by_cases hkj : k < j.val
            · have : acc1.val[k]'(by rw [ha1_l]; exact hk) = acc.val[k]'(by rw [hal]; exact hkj) := by simp [ha1_v, List.getElem_append_left (by omega : k < acc.val.length)]
              rw [this]; exact hav k hkj
            · have hke : k = j.val := by change k < j.val + 1 at hk; omega
              subst hke
              have : acc1.val[j.val]'(by rw [ha1_l]; exact hk) = v := by simp [ha1_v, List.getElem_append_right (by omega : acc.val.length ≤ j.val), hal]
              rw [this]; exact av)
        refine ⟨out, ?_, ⟨hol, hoc, hoa⟩⟩
        have hbody : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1.body alpha_g pw kp { start := j, «end» := 64#usize } acc =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 64#usize }, acc1)) := by
          unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [eq_aspis_core_field_decic_Decic_ZERO, hv_ok, bind_ok, hp1, bind_ok]
        unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
    exact hrec 64 0#usize (by decide) _ (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
      (fun _ h => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at h) (fun _ h => by simp at h)
  obtain ⟨rel1, hrel1_ok, ⟨hrel1_l, hrel1_c, hrel1_v⟩⟩ := hloop1
  -- Loop 2: query1[j] = ∑ i < 21, rho^i * line(2*z_i^2 - 1, j, 6)
  have hfe_q_ex : ∃ qry_init : alloc.vec.Vec Quintic,
      alloc.vec.from_elem Quintic.Insts.CoreCloneClone Quintic.ZERO 64#usize = Result.ok qry_init ∧
      qry_init.val = List.replicate 64 Quintic.ZERO := by
    have hsp := alloc.vec.from_elem_spec Quintic.Insts.CoreCloneClone Quintic.ZERO 64#usize rfl
    cases hres : alloc.vec.from_elem Quintic.Insts.CoreCloneClone Quintic.ZERO 64#usize with
    | ret v =>
      rw [hres] at hsp
      exact ⟨v, rfl, ((Aeneas.Std.WP.spec_ok v).mp hsp).1⟩
    | vis e k =>
      rw [hres] at hsp
      exact ((Aeneas.Std.WP.spec_vis e k).mp hsp).elim
    | div =>
      rw [hres] at hsp
      exact ((Aeneas.Std.WP.spec_div).mp hsp).elim
  obtain ⟨qry_init, hfe_q, hqi_v⟩ := hfe_q_ex
  have hloop2 : ∃ qry1 : alloc.vec.Vec Quintic,
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2 { start := 0#usize, «end» := QUERIES } geo w21 qry_init =
        Result.ok qry1 ∧
      ∃ hql : qry1.val.length = 64, (∀ j (hj : j < qry1.val.length), CanonF (qry1.val[j]'hj)) ∧
      ∀ j (hj : j < 64), algebraMap F G (absF (qry1.val[j]'(by rw [hql]; exact hj))) = qry0 j := by
    -- Basis builder loop2_loop0: builds 64-element Concrete.line basis for node
    have hbas : ∀ (node0 : M31) (hn0 : CanonM31 node0),
        ∃ bas : Array M31 64#usize,
          AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0 { start := 0#i32, «end» := 6#i32 } node0
            (Array.repeat 64#usize M31.ONE) 1#usize = Result.ok bas ∧
          ∀ j : Fin 64, CanonM31 (bas.val[j.val]'(by rw [bas.property]; exact j.isLt)) ∧
            absM31 (bas.val[j.val]'(by rw [bas.property]; exact j.isLt)) =
              V2.ZK3.Concrete.line (absM31 node0) j.val 6 := by
      intro node0 hn0
      have hi32_lt : ∀ (b : I32) (hb : 0 ≤ b.val) (hbl : b.val < 6),
          core.iter.range.IteratorRange.next core.iter.range.StepI32 { start := b, «end» := 6#i32 } =
            Result.ok (some b, { start := IScalar.ofIntCore (ty := .I32) (b.val + 1) (by change -2147483648 ≤ b.val + 1 ∧ b.val + 1 < 2147483648; omega), «end» := 6#i32 }) := by
        intro b hb hbl
        have hlt : core.cmp.PartialOrdI32.lt b 6#i32 = Result.ok true := by
          change Result.ok (decide (b.val < 6)) = Result.ok true; simp [hbl]
        have hf_le : b.val + (1#usize).val ≤ IScalar.max .I32 := by
          simp only [IScalar.max]; change b.val + 1 ≤ 2147483647; omega
        simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
                   core.clone.impls.CloneI32.clone, core.iter.range.IScalarStep.forward_checked,
                   ite_true, hlt, dite_eq_left hf_le, bind_ok]
        rfl
      have hi32_eq : core.iter.range.IteratorRange.next core.iter.range.StepI32 { start := 6#i32, «end» := 6#i32 } =
          Result.ok (none, { start := 6#i32, «end» := 6#i32 }) := by
        have hge : core.cmp.PartialOrdI32.lt 6#i32 6#i32 = Result.ok false := rfl
        simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep, hge, bind_ok]; rfl
      have hpow32_of : ∀ k < 6, 2 ^ k ≤ 32 := fun k hk => by interval_cases k <;> decide
      have hpow64_of : ∀ k ≤ 6, 2 ^ k ≤ 64 := fun k hk => by interval_cases k <;> decide
      have hinner_b : ∀ (node : M31) (hnc : CanonM31 node) (k : ℕ) (hk : k < 6) (n : Usize) (hn : n.val = 2 ^ k)
          (rem : ℕ) (j : Usize) (_ : j.val + rem = 2 ^ k) (bas : Array M31 64#usize)
          (hbas_prev : ∀ idx (hidx : idx < 2 ^ k), CanonM31 (bas.val[idx]'(by rw [bas.property]; have := hpow32_of k hk; change idx < 64; omega)))
          (hbas_done : ∀ idx (hidx : idx < j.val), CanonM31 (bas.val[2 ^ k + idx]'(by rw [bas.property]; have := hpow32_of k hk; change 2 ^ k + idx < 64; omega)) ∧
            absM31 (bas.val[2 ^ k + idx]'(by rw [bas.property]; have := hpow32_of k hk; change 2 ^ k + idx < 64; omega)) =
              absM31 (bas.val[idx]'(by rw [bas.property]; have := hpow32_of k hk; change idx < 64; omega)) * absM31 node),
          ∃ bas1 : Array M31 64#usize,
            AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0 { start := j, «end» := n } node bas n = Result.ok bas1 ∧
            (∀ idx (hidx : idx < 2 ^ k), bas1.val[idx]'(by rw [bas1.property]; have := hpow32_of k hk; change idx < 64; omega) =
              bas.val[idx]'(by rw [bas.property]; have := hpow32_of k hk; change idx < 64; omega)) ∧
            (∀ idx (hidx : idx < 2 ^ k),
              CanonM31 (bas1.val[2 ^ k + idx]'(by rw [bas1.property]; have := hpow32_of k hk; change 2 ^ k + idx < 64; omega)) ∧
              absM31 (bas1.val[2 ^ k + idx]'(by rw [bas1.property]; have := hpow32_of k hk; change 2 ^ k + idx < 64; omega)) =
                absM31 (bas.val[idx]'(by rw [bas.property]; have := hpow32_of k hk; change idx < 64; omega)) * absM31 node) := by
        intro node hnc k hk n hn rem; induction rem with
        | zero =>
          intro j hj bas _ hbd
          have hje : j = n := UScalar.val_eq_imp _ _ (by omega)
          subst hje; refine ⟨bas, ?_, fun _ _ => rfl, fun idx hidx => hbd idx (by omega)⟩
          unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0; rw [loop]; dsimp only
          unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body
          rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
        | succ rem ih =>
          intro j hj bas hbp hbd
          have hpow32 : 2 ^ k ≤ 32 := hpow32_of k hk
          have hbl64 : bas.val.length = 64 := by simp [bas.property]
          have hjlt : j.val < n.val := by omega
          let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
          have hnext := usize_range_next_lt_w j n hjlt (by omega)
          have hgj := arr_idx_w bas j (by rw [hbl64]; omega)
          obtain ⟨m1, hm1_ok, cm1, am1⟩ := m31_mul_refines (bas.val[j.val]'(by rw [hbl64]; omega)) node (hbp j.val (by omega)) hnc
          let idx_u := Usize.wrapping_add n j
          have hidx_v : idx_u.val = 2 ^ k + j.val := by rw [usize_add_wrap_eq n j (by omega), hn]
          obtain ⟨bas_m, hup_ok, hbm_v⟩ := arr_upd_w bas idx_u m1 (by rw [hbl64]; omega)
          have hbml64 : bas_m.val.length = 64 := by simp [bas_m.property]
          have hbm_lo : ∀ idx (hidx : idx < 2 ^ k), bas_m.val[idx]'(by rw [hbml64]; omega) = bas.val[idx]'(by rw [hbl64]; omega) := fun idx hidx => by
            simp only [hbm_v, hidx_v]; exact List.getElem_set_ne (by omega) _
          obtain ⟨bas1, hrest, hlo1, hhi1⟩ := ih j1 (by change j.val + 1 + rem = 2 ^ k; omega) bas_m
            (fun idx hidx => by rw [hbm_lo idx hidx]; exact hbp idx hidx)
            (fun idx hidx => by
              by_cases hlt : idx < j.val
              · have : bas_m.val[2 ^ k + idx]'(by rw [hbml64]; omega) = bas.val[2 ^ k + idx]'(by rw [hbl64]; omega) := by
                  simp only [hbm_v, hidx_v]; exact List.getElem_set_ne (by omega) _
                rw [this, hbm_lo idx (by omega)]; exact hbd idx hlt
              · have heq : idx = j.val := by change idx < j.val + 1 at hidx; omega
                subst heq
                have : bas_m.val[2 ^ k + j.val]'(by rw [hbml64]; omega) = m1 := by
                  simp [hbm_v, hidx_v]
                rw [this, hbm_lo j.val (by omega)]; exact ⟨cm1, am1⟩)
          refine ⟨bas1, ?_, fun idx hidx => (hlo1 idx hidx).trans (hbm_lo idx hidx), fun idx hidx => by
            obtain ⟨hc, ha⟩ := hhi1 idx hidx; rw [hbm_lo idx hidx] at ha; exact ⟨hc, ha⟩⟩
          unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0; rw [loop]; dsimp only
          unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgj, bind_ok, hm1_ok, bind_ok, bind_lift]; dsimp only [idx_u] at hup_ok
          rw [hup_ok, bind_ok, bind_ok]; exact hrest
      have houter_b : ∀ (rem : ℕ) (k : ℕ) (hk_eq : k + rem = 6) (b_i : I32) (_ : b_i.val = k)
          (node : M31) (hnc : CanonM31 node) (hna : absM31 node = (fun y : M => 2 * y ^ 2 - 1)^[k] (absM31 node0))
          (n : Usize) (hn : n.val = 2 ^ k) (bas : Array M31 64#usize)
          (hbas_inv : ∀ idx (hidx : idx < 2 ^ k),
            CanonM31 (bas.val[idx]'(by rw [bas.property]; have := hpow64_of k (by omega); change idx < 64; omega)) ∧
            absM31 (bas.val[idx]'(by rw [bas.property]; have := hpow64_of k (by omega); change idx < 64; omega)) =
              V2.ZK3.Concrete.line (absM31 node0) idx k),
          ∃ bas_o : Array M31 64#usize,
            AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0 { start := b_i, «end» := 6#i32 } node bas n = Result.ok bas_o ∧
            ∀ j : Fin 64, CanonM31 (bas_o.val[j.val]'(by rw [bas_o.property]; exact j.isLt)) ∧
              absM31 (bas_o.val[j.val]'(by rw [bas_o.property]; exact j.isLt)) = V2.ZK3.Concrete.line (absM31 node0) j.val 6 := by
        intro rem; induction rem with
        | zero =>
          intro k hk b_i hb_i node _ _ n _ bas hbas_inv
          have hk6 : k = 6 := by omega
          subst hk6
          have hbe : b_i = 6#i32 := IScalar.val_eq_imp _ _ (by change b_i.val = 6; omega)
          subst hbe
          refine ⟨bas, ?_, fun j => hbas_inv j.val j.isLt⟩
          unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0; rw [loop]; dsimp only
          unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body
          rw [hi32_eq, prod_bind_ok, bind_ok]
        | succ rem ih =>
          intro k hk b_i hb_i node hnc hna n hn bas hbas_inv
          have hklt : k < 6 := by omega
          let b1 : I32 := IScalar.ofIntCore (ty := .I32) (b_i.val + 1) (by change -2147483648 ≤ b_i.val + 1 ∧ b_i.val + 1 < 2147483648; omega)
          have hnext := hi32_lt b_i (by omega) (by omega)
          obtain ⟨bas1, hbas1_ok, hlo1, hhi1⟩ :=
            hinner_b node hnc k hklt n hn (2 ^ k) 0#usize (by simp) bas
              (fun idx hidx => (hbas_inv idx hidx).1) (fun _ h => by simp at h)
          obtain ⟨m, hm_ok, cm, am⟩ := m31_mul_refines node node hnc hnc
          obtain ⟨m1, hm1_ok, cm1, am1⟩ := m31_double_refines m cm
          obtain ⟨node1, hnode1_ok, cnode1, anode1⟩ := m31_sub_refines m1 M31.ONE cm1 (by rw [M31.ONE]; unfold CanonM31; decide)
          let n1 := Usize.wrapping_mul n 2#usize
          have hn1 : n1.val = 2 ^ (k + 1) := by
            have hpow32 : 2 ^ k ≤ 32 := hpow32_of k hklt
            rw [usize_mul_wrap_eq n 2#usize (by rw [hn]; change 2 ^ k * 2 ≤ _; omega), hn, pow_succ]; rfl
          have hnode1_a : absM31 node1 = (fun y : M => 2 * y ^ 2 - 1)^[k + 1] (absM31 node0) := by
            rw [anode1, am1, am, show absM31 M31.ONE = 1 by rw [M31.ONE]; rfl, hna, Function.iterate_succ_apply']
            ring
          have hbas1_inv : ∀ idx (hidx : idx < 2 ^ (k + 1)),
              CanonM31 (bas1.val[idx]'(by rw [bas1.property]; have := hpow64_of (k + 1) (by omega); change idx < 64; omega)) ∧
              absM31 (bas1.val[idx]'(by rw [bas1.property]; have := hpow64_of (k + 1) (by omega); change idx < 64; omega)) =
                V2.ZK3.Concrete.line (absM31 node0) idx (k + 1) := fun idx hidx => by
            have hline_succ : ∀ (x : M) (u m : ℕ),
                V2.ZK3.Concrete.line x u (m + 1) =
                  V2.ZK3.Concrete.line x (u % 2 ^ m) m * if u.testBit m then (fun y : M => 2 * y ^ 2 - 1)^[m] x else 1 := by
              intro x u m
              unfold V2.ZK3.Concrete.line
              rw [Finset.prod_range_succ]
              refine congrArg₂ (· * ·) ?_ rfl
              apply Finset.prod_congr rfl; intro i hi
              have him : i < m := Finset.mem_range.mp hi
              rw [Nat.testBit_mod_two_pow, decide_eq_true him, Bool.true_and]
            by_cases hlo : idx < 2 ^ k
            · have h1 := hlo1 idx hlo
              obtain ⟨hc, ha⟩ := hbas_inv idx hlo
              refine ⟨h1 ▸ hc, ?_⟩
              rw [h1, ha, hline_succ, Nat.mod_eq_of_lt hlo, Nat.testBit_lt_two_pow hlo]; simp
            · have hhi : idx - 2 ^ k < 2 ^ k := by rw [pow_succ] at hidx; omega
              have hidx_eq : 2 ^ k + (idx - 2 ^ k) = idx := by omega
              obtain ⟨hc, ha⟩ := hhi1 (idx - 2 ^ k) hhi
              obtain ⟨_, ha0⟩ := hbas_inv (idx - 2 ^ k) hhi
              refine ⟨by simpa only [hidx_eq] using hc, ?_⟩
              have ha' : absM31 (bas1.val[idx]'(by rw [bas1.property]; have := hpow64_of (k + 1) (by omega); change idx < 64; omega)) =
                  V2.ZK3.Concrete.line (absM31 node0) (idx - 2 ^ k) k * (fun y : M => 2 * y ^ 2 - 1)^[k] (absM31 node0) := by
                rw [← ha0, ← hna]; simpa only [hidx_eq] using ha
              rw [ha', hline_succ]
              have hmod : idx % 2 ^ k = idx - 2 ^ k := by
                have h1 : idx = (idx - 2 ^ k) + 2 ^ k * 1 := by omega
                conv_lhs => rw [h1]
                rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhi]
              have htb : idx.testBit k = true := by
                rw [← hidx_eq, show 2 ^ k + (idx - 2 ^ k) = 2 ^ k * 1 + (idx - 2 ^ k) by ring,
                    Nat.testBit_two_pow_mul_add 1 hhi]; simp
              rw [hmod, htb]; simp
          obtain ⟨bas_o, hrest, ho⟩ := ih (k + 1) (by omega) b1 (by simp [b1, hb_i])
            node1 cnode1 hnode1_a n1 hn1 bas1 hbas1_inv
          refine ⟨bas_o, ?_, ho⟩
          unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0; rw [loop]; dsimp only
          unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hbas1_ok, bind_ok, hm_ok, bind_ok, hm1_ok, bind_ok, hnode1_ok, bind_ok, bind_lift, bind_ok]
          exact hrest
      exact houter_b 6 0 (by decide) 0#i32 rfl node0 hn0 rfl 1#usize rfl (Array.repeat 64#usize M31.ONE)
        (fun idx hidx => by
          have h0 : idx = 0 := by omega
          subst h0
          have h1 : (Array.repeat 64#usize M31.ONE).val[0]'(by simp) = M31.ONE := by simp [Array.repeat_val]
          rw [h1]; exact ⟨by rw [M31.ONE]; unfold CanonM31; decide, by rw [M31.ONE]; simp [V2.ZK3.Concrete.line]; rfl⟩)
    -- Loop2 outer over i = 0..20
    have hrec_q : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 21) (qcur : alloc.vec.Vec Quintic)
        (hql : qcur.val.length = 64) (hqc : ∀ j (hj : j < qcur.val.length), CanonF (qcur.val[j]'hj))
        (hqv : ∀ j (hj : j < 64), algebraMap F G (absF (qcur.val[j]'(by rw [hql]; exact hj))) =
          ∑ k ∈ Finset.range i.val, if hk : k < 21 then
            algebraMap F G (absF rho ^ k) *
              algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (is ⟨k, hk⟩)).val) j 6)
          else 0),
        ∃ qout : alloc.vec.Vec Quintic,
          AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2 { start := i, «end» := QUERIES } geo w21 qcur = Result.ok qout ∧
          ∃ hqol : qout.val.length = 64, (∀ j (hj : j < qout.val.length), CanonF (qout.val[j]'hj)) ∧
          ∀ j (hj : j < 64), algebraMap F G (absF (qout.val[j]'(by rw [hqol]; exact hj))) = qry0 j := by
      intro rem; induction rem with
      | zero =>
        intro i hi qcur hql hqc hqv
        have hie : i = QUERIES := UScalar.val_eq_imp _ _ (by rw [QUERIES]; change i.val = 21; omega)
        subst hie
        refine ⟨qcur, ?_, ⟨hql, hqc, fun j hj => by
          rw [hqv j hj, QUERIES]; unfold qry0; rw [show (21#usize).val = 21 from rfl, ← Fin.sum_univ_eq_sum_range]
          apply Finset.sum_congr rfl; intro k _; rw [dite_eq_left k.isLt]⟩⟩
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2; rw [loop]; dsimp only
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2.body
        rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro i hi qcur hql hqc hqv
        have hilt : i.val < 21 := by omega
        let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt_w i QUERIES (by rw [QUERIES]; exact hilt) (by rw [QUERIES]; decide)
        have hgz := vec_index_ok' geo.line_z i (by omega)
        let z := geo.line_z.val[i.val]'(by omega)
        have hzc : CanonM31 z := hgeo_lz_c ⟨i.val, hilt⟩
        obtain ⟨m, hm_ok, cm, am⟩ := m31_mul_refines z z hzc hzc
        obtain ⟨m1, hm1_ok, cm1, am1⟩ := m31_double_refines m cm
        obtain ⟨node, hnode_ok, cnode, anode⟩ := m31_sub_refines m1 M31.ONE cm1 (by rw [M31.ONE]; unfold CanonM31; decide)
        have hnode_eq : absM31 node = replayNode (Exchange.line (is ⟨i.val, hilt⟩)).val := by
          rw [anode, am1, am, show absM31 M31.ONE = 1 by rw [M31.ONE]; rfl, hgeo_lz_v ⟨i.val, hilt⟩, ← his ⟨i.val, hilt⟩, replayNode]
          ring
        obtain ⟨bas, hbas_ok, hbas_spec⟩ := hbas node cnode
        -- Inner loop2_loop1 over j = 0..63
        have hadd_q : ∀ (rj : ℕ) (j : Usize) (_ : j.val + rj = 64) (qc : alloc.vec.Vec Quintic)
            (hqlc : qc.val.length = 64) (hqcc : ∀ k (hk : k < qc.val.length), CanonF (qc.val[k]'hk))
            (hqvc : ∀ k (hk : k < 64), absF (qc.val[k]'(by rw [hqlc]; exact hk)) =
              absF (qcur.val[k]'(by rw [hql]; exact hk)) + if k < j.val then absF rho ^ i.val * algebraMap M F (absM31 (bas.val[k]'(by rw [bas.property]; exact hk))) else 0),
            ∃ q1 : alloc.vec.Vec Quintic,
              AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1 { start := j, «end» := 64#usize } w21 qc i bas = Result.ok q1 ∧
              ∃ hq1l : q1.val.length = 64, (∀ k (hk : k < q1.val.length), CanonF (q1.val[k]'hk)) ∧
              ∀ k (hk : k < 64), absF (q1.val[k]'(by rw [hq1l]; exact hk)) =
                absF (qcur.val[k]'(by rw [hql]; exact hk)) + absF rho ^ i.val * algebraMap M F (absM31 (bas.val[k]'(by rw [bas.property]; exact hk))) := by
          intro rj; induction rj with
          | zero =>
            intro j hj qc hqlc hqcc hqvc
            have hje : j = 64#usize := UScalar.val_eq_imp _ _ (by change j.val = 64; omega)
            subst hje; refine ⟨qc, ?_, ⟨hqlc, hqcc, fun k hk => by simpa [hk] using hqvc k hk⟩⟩
            unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1; rw [loop]; dsimp only
            unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body
            rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
          | succ rj ihj =>
            intro j hj qc hqlc hqcc hqvc
            have hjlt : j.val < 64 := by omega
            let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
            have hnextj := usize_range_next_lt_w j 64#usize hjlt (by decide)
            have hgq := vec_index_ok' qc j (by omega)
            have hgw := arr_idx_w w21 i (by rw [w21.property]; exact hilt)
            have hgb := arr_idx_w bas j (by rw [bas.property]; exact hjlt)
            obtain ⟨q2, hq2, cq2, aq2⟩ := f_mul_m31 (w21.val[i.val]'(by rw [w21.property]; exact hilt))
              (bas.val[j.val]'(by rw [bas.property]; exact hjlt)) (hw21'_c ⟨i.val, hilt⟩) (hbas_spec ⟨j.val, hjlt⟩).1
            obtain ⟨q3, hq3, cq3, aq3⟩ := f_add (qc.val[j.val]'(by omega)) q2 (hqcc j.val (by omega)) cq2
            obtain ⟨back, hmut, hbv⟩ := vec_index_mut_ok' qc j (by omega)
            let qc1 := back q3
            have hqc1_v : qc1.val = qc.val.set j.val q3 := hbv q3
            have hqc1_l : qc1.val.length = 64 := by rw [hqc1_v, List.length_set, hqlc]
            obtain ⟨q1, hrestj, ⟨hq1l, hq1c, hq1v⟩⟩ := ihj j1 (by change j.val + 1 + rj = 64; omega) qc1 hqc1_l
              (fun k hk => by
                by_cases hkj : k = j.val
                · subst hkj; simp [hqc1_v, cq3]
                · have : qc1.val[k]'hk = qc.val[k]'(by omega) := by simp only [hqc1_v]; exact List.getElem_set_ne (Ne.symm hkj) _
                  rw [this]; exact hqcc k _)
              (fun k hk => by
                by_cases hkj : k = j.val
                · subst hkj
                  have : qc1.val[j.val]'(by rw [hqc1_l]; exact hk) = q3 := by simp [hqc1_v]
                  rw [this, aq3, aq2, hw21'_v ⟨i.val, hilt⟩, hqvc j.val hk, ite_eq_right (Nat.lt_irrefl j.val), add_zero,
                      ite_eq_left (by change j.val < j.val + 1; omega)]
                · have : qc1.val[k]'(by omega) = qc.val[k]'(by omega) := by simp only [hqc1_v]; exact List.getElem_set_ne (Ne.symm hkj) _
                  rw [this, hqvc k hk]
                  have hiff : (k < j1.val) ↔ (k < j.val) := by change k < j.val + 1 ↔ k < j.val; omega
                  simp only [hiff])
            refine ⟨q1, ?_, ⟨hq1l, hq1c, hq1v⟩⟩
            unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1; rw [loop]; dsimp only
            unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body
            rw [hnextj, prod_bind_ok]; dsimp only
            rw [hgq, bind_ok, hgw, bind_ok, hgb, bind_ok, hq2, bind_ok, hq3, bind_ok, hmut, prod_bind_ok, bind_ok]
            dsimp only
            unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1 at hrestj
            simpa only [AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body, hgw] using hrestj
        obtain ⟨qcur1, hqcur1_ok, ⟨hqcur1_l, hqcur1_c, hqcur1_v⟩⟩ :=
          hadd_q 64 0#usize (by decide) qcur hql hqc (fun k hk => by simp)
        obtain ⟨qout, hrest, ⟨hqol, hqoc, hqov⟩⟩ := ih i1 (by change i.val + 1 + rem = 21; omega) qcur1 hqcur1_l hqcur1_c
          (fun j hj => by
            rw [hqcur1_v j hj, map_add, map_mul, hqv j hj]
            rw [show i1.val = i.val + 1 from rfl, Finset.sum_range_succ, dite_eq_left hilt]
            rw [(hbas_spec ⟨j, hj⟩).2, hnode_eq, ← IsScalarTower.algebraMap_apply M F G])
        refine ⟨qout, ?_, ⟨hqol, hqoc, hqov⟩⟩
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2; rw [loop]; dsimp only
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgz, bind_ok, hm_ok, bind_ok, hm1_ok, bind_ok, hnode_ok, bind_ok, hbas_ok, bind_ok, hqcur1_ok, bind_ok, bind_ok]
        exact hrest
    exact hrec_q 21 0#usize (by decide) qry_init (by rw [hqi_v, List.length_replicate])
      (fun j hj => by simp only [hqi_v, List.getElem_replicate, quintic_zero_canon])
      (fun j hj => by simp only [hqi_v, List.getElem_replicate, quintic_zero_abs, map_zero]; simp)
  obtain ⟨qry1, hqry1_ok, ⟨hqry1_l, hqry1_c, hqry1_v⟩⟩ := hloop2
  -- Resume transcript + absorb ROW_CLAIMS (49) + draw lambda
  obtain ⟨cl_arr, hcl_ok, hcl_b⟩ := claims_bytes_g_refines rel_claim query_claim
  obtain ⟨lam_q, hlam_ok, hlam_c, hlam_a⟩ :=
    transcript_scalar_f_refines inst O { state := state_after35, hash } hO AspisV2Prover.f5w24_one_tx.ROW_CLAIMS
      (Array.to_slice cl_arr) (by rw [Array.val_to_slice, cl_arr.property]; decide)
  have hcl_key : transcriptAbsorbKey state_after35 AspisV2Prover.f5w24_one_tx.ROW_CLAIMS (Array.to_slice cl_arr) = claims_key := by
    unfold transcriptAbsorbKey transcriptFrame claims_key
    rw [Array.val_to_slice, cl_arr.property, hcl_b, AspisV2Prover.f5w24_one_tx.ROW_CLAIMS]
    simp only [UScalar.ofNatCore_val_eq, List.append_assoc]
  have hlam_eq : absF lam_q = lambda := by rw [hlam_a, hcl_key]
  have hst_cl_eq : O (octets (value (O (transcriptAbsorbKey state_after35 AspisV2Prover.f5w24_one_tx.ROW_CLAIMS (Array.to_slice cl_arr)))) ++ [2]) = st_cl := by
    rw [hcl_key]
  -- Loop 3: u1[j] = rel1[j] + lam_q * qry1[j] = u0 j
  have hloop3 : ∃ u1 : alloc.vec.Vec Decic,
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3 { start := 0#usize, «end» := 64#usize } rel1 qry1 lam_q
        (alloc.vec.Vec.with_capacity Decic 64#usize) = Result.ok u1 ∧
      ∃ hu1l : u1.val.length = 64, (∀ j (hj : j < u1.val.length), CanonG (u1.val[j]'hj)) ∧
      ∀ j (hj : j < 64), absG (u1.val[j]'(by rw [hu1l]; exact hj)) = u0 j := by
    have hrec : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 64) (acc : alloc.vec.Vec Decic)
        (hal : acc.val.length = j.val) (hac : ∀ k (hk : k < acc.val.length), CanonG (acc.val[k]'hk))
        (hav : ∀ k (hk : k < j.val), absG (acc.val[k]'(by rw [hal]; exact hk)) = u0 k),
        ∃ out : alloc.vec.Vec Decic,
          AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3 { start := j, «end» := 64#usize } rel1 qry1 lam_q acc = Result.ok out ∧
          ∃ hol : out.val.length = 64, (∀ k (hk : k < out.val.length), CanonG (out.val[k]'hk)) ∧
          ∀ k (hk : k < 64), absG (out.val[k]'(by rw [hol]; exact hk)) = u0 k := by
      intro rem; induction rem with
      | zero =>
        intro j hj acc hal hac hav
        have hje : j = 64#usize := UScalar.val_eq_imp _ _ (by change j.val = 64; omega)
        subst hje; refine ⟨acc, ?_, ⟨hal, hac, hav⟩⟩
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3; rw [loop]; dsimp only
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3.body
        rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro j hj acc hal hac hav
        have hjlt : j.val < 64 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt_w j 64#usize hjlt (by decide)
        have hgr := vec_index_ok' rel1 j (by omega)
        have hgq := vec_index_ok' qry1 j (by omega)
        obtain ⟨q1, hq1, cq1, aq1⟩ := f_mul lam_q (qry1.val[j.val]'(by omega)) hlam_c (hqry1_c j.val (by omega))
        obtain ⟨d1, hd1, cd1, ad1⟩ := g_add_f (rel1.val[j.val]'(by omega)) q1 (hrel1_c j.val (by omega)) cq1
        obtain ⟨acc1, hp1, ha1_v⟩ := vec_push_ok' acc d1 (by omega)
        have ha1_l : acc1.val.length = j1.val := by rw [ha1_v, List.length_append, hal]; rfl
        obtain ⟨out, hrest, ⟨hol, hoc, hoa⟩⟩ := ih j1 (by change j.val + 1 + rem = 64; omega) acc1 ha1_l
          (fun k hk => by
            by_cases hkj : k < j.val
            · have : acc1.val[k]'hk = acc.val[k]'(by omega) := by simp [ha1_v, List.getElem_append_left (by omega : k < acc.val.length)]
              rw [this]; exact hac k _
            · have hke : k = j.val := by rw [ha1_v, List.length_append, List.length_singleton, hal] at hk; omega
              subst hke
              have : acc1.val[j.val]'hk = d1 := by simp [ha1_v, List.getElem_append_right (by omega : acc.val.length ≤ j.val), hal]
              rw [this]; exact cd1)
          (fun k hk => by
            by_cases hkj : k < j.val
            · have : acc1.val[k]'(by rw [ha1_l]; exact hk) = acc.val[k]'(by rw [hal]; exact hkj) := by simp [ha1_v, List.getElem_append_left (by omega : k < acc.val.length)]
              rw [this]; exact hav k hkj
            · have hke : k = j.val := by change k < j.val + 1 at hk; omega
              subst hke
              have : acc1.val[j.val]'(by rw [ha1_l]; exact hk) = d1 := by simp [ha1_v, List.getElem_append_right (by omega : acc.val.length ≤ j.val), hal]
              rw [this, ad1, aq1, map_mul, hrel1_v j.val hjlt, hlam_eq, hqry1_v j.val hjlt])
        refine ⟨out, ?_, ⟨hol, hoc, hoa⟩⟩
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3; rw [loop]; dsimp only
        unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgr, bind_ok, hgq, bind_ok, hq1, bind_ok, hd1, bind_ok, hp1, bind_ok, bind_ok]; exact hrest
    exact hrec 64 0#usize (by decide) _ (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
      (fun _ h => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at h) (fun _ h => by simp at h)
  obtain ⟨u1, hu1_ok, ⟨hu1_l, hu1_c, hu1_v⟩⟩ := hloop3
  -- Loop 4: 6-round certificate sumcheck
  obtain ⟨cert1, hcert1_ok, hcert1_l, hcert1_b⟩ :=
    cert_loop4_refines inst hash O hO f1 u1 hf1_l hu1_l hf1_c hu1_c f0 u0 hf1_v hu1_v st_cl
  -- Splice cert1 at [64472..64952) and hints at [64952..65372)
  obtain ⟨s6, back_c, hs6_ok, hs6_l, hbc_v⟩ := vec_index_mut_range_u8_ok buf2
    (UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide)))
    (UScalar.ofNatCore 64952 (usize_lt_pow_big _ (by decide))) (by decide) (by rw [hb2_len]; decide)
  have hcp_c := slice_copy_u8_ok s6 (alloc.vec.Vec.deref cert1) (by rw [hs6_l, vec_deref_val_w, hcert1_l]; decide)
  let buf3 := back_c (alloc.vec.Vec.deref cert1)
  have hb3_v : buf3.val = prefix_with_nodes.val ++ cert1.val ++ List.replicate 420 0#u8 := by
    rw [hbc_v _ (by rw [vec_deref_val_w, hcert1_l]; decide), vec_deref_val_w, hb2_eq]
    have h1 : (prefix_with_nodes.val ++ List.replicate 900 0#u8).take 64472 = prefix_with_nodes.val := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h2 : (prefix_with_nodes.val ++ List.replicate 900 0#u8).drop 64952 = List.replicate 420 0#u8 := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hp_len]; decide), List.nil_append,
          show 64952 - prefix_with_nodes.val.length = 480 by rw [hp_len], List.drop_replicate]
    simpa only [UScalar.ofNatCore_val_eq] using congrArg₂ (· ++ ·) (congrArg (· ++ cert1.val) h1) h2
  have hb3_l : buf3.val.length = 65372 := by rw [hb3_v, List.length_append, List.length_append, List.length_replicate, hp_len, hcert1_l]
  obtain ⟨s9, back_h, hs9_ok, hs9_l, hbh_v⟩ := vec_index_mut_range_from_u8_ok buf3
    (UScalar.ofNatCore 64952 (usize_lt_pow_big _ (by decide))) (by rw [hb3_l]; decide)
  have hcp_h := slice_copy_u8_ok s9 (alloc.vec.Vec.deref hints) (by rw [hs9_l, hb3_l, vec_deref_val_w, hhints_l]; decide)
  let buf4 := back_h (alloc.vec.Vec.deref hints)
  have hb4_v : buf4.val = prefix_with_nodes.val ++ cert1.val ++ hints.val := by
    rw [hbh_v _ (by rw [vec_deref_val_w, hhints_l, hb3_l]; decide), vec_deref_val_w, hb3_v]
    have h1 : (prefix_with_nodes.val ++ cert1.val ++ List.replicate 420 0#u8).take 64952 =
        prefix_with_nodes.val ++ cert1.val := by
      rw [List.take_append_of_le_length (by rw [List.length_append, hp_len, hcert1_l]),
          List.take_of_length_le (by rw [List.length_append, hp_len, hcert1_l])]
    simpa only [UScalar.ofNatCore_val_eq] using congrArg (· ++ hints.val) h1
  refine ⟨buf4, ?_, by rw [hb4_v, List.length_append, List.length_append, hp_len, hcert1_l, hhints_l], ?_⟩
  · have hbr_ok : ∀ {α : Type} (v : α),
        core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := AspisV2Prover.verifier.Error) v) =
          Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
    have hne_len : (Slice.len prefix_with_nodes != UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide))) = false := by
      simp; apply UScalar.val_eq_imp; exact hp_len
    unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5
    rw [eq_f5w24_format_OFF_CERTIFICATE, fmt_off_certificate, bind_ok, hne_len]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eq_f5w24_format_PROOF_BYTES, fmt_proof_bytes, bind_ok]
    dsimp only [buf0, pb] at hext_b1 hres_b2
    rw [hext_b1, bind_ok, hres_b2, bind_ok, eq_aspis_core_field_decic_Decic_ZERO, hfp_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hvq, eq_f5w24_one_tx_compute_geometry_hints_f5, hhints_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [eq_f5w24_one_tx_checked_geometry_f5, hgeo_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hvr, eq_f5w24_weights_powers_f, hw21_ok, bind_ok, eq_f5w24_format_OFF_OPENINGS, fmt_off_openings, bind_ok,
        eq_f5w24_format_OFF_NODES, fmt_off_nodes, bind_ok, hop_ok, bind_ok]
    have hgeo_inv_c : Pin9ProverScan.InversesCanon geo :=
      Pin9ProverScan.checked_geometry_f5_inverses_canon _ _ geo hgeo_ok
    have hw21_cq : ∀ q ∈ w21.val, Pin9ProverHelpers.CanonQ q := by
      intro q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hf := hw21'_c ⟨k, by rw [← w21.property]; exact hk⟩
      intro j hj; unfold CanonF limb at hf
      match j, hj with
      | 0, _ => exact hf.1
      | 1, _ => exact hf.2.1
      | 2, _ => exact hf.2.2.1
      | 3, _ => exact hf.2.2.2.1
      | 4, _ => exact hf.2.2.2.2
    rw [Pin9ProverScan.projected_f5_eq_of_inverses_canon w21 geo hgeo_inv_c, hproj_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [eq_f5w24_one_tx_joint_base_g, hjb_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hva, Pin9ProverHelpers.line_sums_and_cubic_g_eq_of_canon openings queries geo w21
      (alloc.vec.Vec.deref proj.line) alpha_g merged hop_fc hgeo_inv_c, hls_ok, prod_bind_ok]
    have hq_tail : ∀ (x y : Decic), x = rhs1 → y = query_claim →
        (let (rhs1, rhs2) := (x, y)
         do let b ← core.cmp.PartialEq.ne.trait_default AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic lhs1 rhs1
            if b = true then Result.ok (core.result.Result.Err AspisV2Prover.verifier.Error.Query)
            else do
              let i5 ← AspisV2ProverPin8.f5w24_format.OFF_ROUND0; let i6 ← AspisV2ProverPin8.f5w24_format.OFF_FOLDED_ROOT
              let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i5, «end» := i6 }
              let d ← alpha_g.index_usize 0#usize
              let r5 ← AspisV2ProverPin8.f5w24_one_tx.finish_relation_round_g s3 d val.claim
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 => do
                let i7 ← AspisV2ProverPin8.f5w24_format.OFF_ROUND1; let i8 ← AspisV2ProverPin8.f5w24_format.OFF_FINAL
                let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i7, «end» := i8 }
                let d1 ← alpha_g.index_usize 1#usize
                let r6 ← AspisV2ProverPin8.f5w24_one_tx.finish_relation_round_g s4 d1 val5
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val6 => do
                  let r7 ← AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new val.point_alpha val.z
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val7 => do
                    let kp ← AspisV2Prover.f5w24_weights.powers_f 8#usize val.kappa
                    let final_msg ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i8, «end» := UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide)) }
                    let f1_ ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop0 { start := 0#usize, «end» := 64#usize } final_msg (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let relation1 ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1 { start := 0#usize, «end» := 64#usize } alpha_g val7 kp (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let query ← alloc.vec.from_elem AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ZERO 64#usize
                    let query1 ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2 { start := 0#usize, «end» := AspisV2ProverPin8.f5w24_format.QUERIES } geo w21 query
                    let t ← AspisV2ProverPin8.f5w24_verify.TranscriptF5.resume inst hash val.state
                    let a ← AspisV2ProverPin8.f5w24_one_tx.claims_bytes_g val6 rhs2
                    let s5 ← lift a.to_slice
                    let (lambda, t1) ← AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_f inst t AspisV2ProverPin8.f5w24_one_tx.ROW_CLAIMS s5 false
                    let u1_ ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop3 { start := 0#usize, «end» := 64#usize } relation1 query1 lambda (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let i9 ← lift (U32.wrapping_shl 1#u32 30#u32)
                    let i10 ← AspisV2ProverPin8.f5w24_format.CERTIFICATE_BYTES
                    let cert1_ ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4 inst { start := 0#usize, «end» := 6#usize } f1_ t1 u1_ i9 (alloc.vec.Vec.with_capacity U8 i10)
                    let i11 ← AspisV2ProverPin8.f5w24_format.OFF_GEOMETRY
                    let (s6_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide)), «end» := i11 }
                    let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6_ cert1_.deref
                    let (s9_, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (index_mut_back s8) { start := i11 }
                    let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9_ hints.deref
                    Result.ok (core.result.Result.Ok (index_mut_back1 s11))
                  | core.ops.control_flow.ControlFlow.Break res_err =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err
                | core.ops.control_flow.ControlFlow.Break res_err =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err
              | core.ops.control_flow.ControlFlow.Break res_err =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err) =
        Result.ok (core.result.Result.Ok buf4) := by
      rintro x y rfl rfl
      dsimp only
      rw [eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic, hne_ok, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eq_f5w24_format_OFF_ROUND0, fmt_off_round0, bind_ok, eq_f5w24_format_OFF_FOLDED_ROOT, fmt_off_folded_root, bind_ok, hr0_ok, bind_ok,
          arr_idx_w alpha_g 0#usize (by rw [alpha_g.property]; decide), bind_ok]
      simp only [UScalar.ofNatCore_val_eq]
      rw [eq_f5w24_one_tx_finish_relation_round_g, hfr0_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [eq_f5w24_format_OFF_ROUND1, fmt_off_round1, bind_ok, eq_f5w24_format_OFF_FINAL, fmt_off_final, bind_ok, hr1_ok, bind_ok,
          arr_idx_w alpha_g 1#usize (by rw [alpha_g.property]; decide), bind_ok]
      simp only [UScalar.ofNatCore_val_eq]
      rw [hfr1_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [hvpa, hvz, eq_f5w24_weights_PointWeightsF5W24_new, hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [hvk, hkp_ok, bind_ok, hfm_sl_ok, bind_ok,
          eq_f5w24_one_tx_build_certificate_and_hints_f5_loop0, hf1_ok, bind_ok, hrel1_ok, bind_ok,
          eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone, eq_aspis_core_field_quintic_Quintic_ZERO, hfe_q, bind_ok,
          eq_f5w24_format_QUERIES,
          Pin9ProverHelpers.build_certificate_and_hints_f5_loop2_eq_of_canon _ geo w21 _ hw21_cq, hqry1_ok, bind_ok,
          hvs, eq_f5w24_verify_TranscriptF5_resume, AspisV2Prover.f5w24_verify.TranscriptF5.resume, bind_ok,
          eq_f5w24_one_tx_claims_bytes_g, hcl_ok, bind_ok, bind_lift,
          eq_f5w24_verify_TranscriptF5_scalar_f, eq_f5w24_one_tx_ROW_CLAIMS, hlam_ok, prod_bind_ok, hst_cl_eq,
          eq_f5w24_one_tx_build_certificate_and_hints_f5_loop3, hu1_ok, bind_ok, bind_lift,
          eq_f5w24_format_CERTIFICATE_BYTES, fmt_certificate_bytes, bind_ok,
          Pin9ProverHelpers.build_certificate_and_hints_f5_loop4_eq_of_inv_lt inst _ _ _ _ _ _ (by decide), hcert1_ok, bind_ok,
          eq_f5w24_format_OFF_GEOMETRY, fmt_off_geometry, bind_ok, hs6_ok, prod_bind_ok, hcp_c, bind_ok]
      dsimp only [buf3] at hs9_ok
      rw [hs9_ok, prod_bind_ok, hcp_h, bind_ok]
    exact hq_tail rhs1 query_claim rfl rfl
  · rw [hb4_v, bytes_append, bytes_append, hcert1_b, hhints_b]

/-! ### 7. `AspisV2ProverPin8.f5w24_prover.append_paths` refinement -/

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

/-- **Headline `append_paths` refinement**: computes all three deduplicated Merkle multiproofs
(C1, C2, folded), pads them into the exact `(347, 347, 307)` 32-byte slots (discharging every
`Err Merkle` branch via `MultiproofRefine.multiproof_recomputed_refines` and
`Priv.P12.Capacity.levels`), and invokes `build_certificate_and_hints_f5` to produce the
exact 65,372-byte wire proof. -/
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

theorem append_paths_nk_refines {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : OraclePair inst hash O)
    (htr : TryReserveExactSpec) (hie : ResultIsErrSpec) (hdrop : CoreMemDropSpec) (htrunc : VecTruncateSpec)
    (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (pub : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (shared1024 shared256 : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (hsh1024 : SharedLoPointsInv 1024 shared1024)
    (hsh256 : SharedLoPointsInv 256 shared256)
    (c1_salt_seed c2_salt_seed folded_salt_seed : Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs h1_coeffs h2_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)))
    (hd : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)))
    (hh1 : ∀ j : Fin 1024, CanonF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
    (hh2 : ∀ j : Fin 1024, CanonF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
    (c1_tree c2_tree folded_tree : AspisV2Prover.f5w24_prover.PrunedArityTree)
    (q1 : alloc.vec.Vec Decic) (hq1_len : q1.val.length = 256)
    (hq1_c : ∀ j : Fin 256, CanonG (q1.val[j.val]'(by rw [hq1_len]; exact j.isLt)))
    (hc1_comm : TreeCommitted O (c1LeafDigest O c1_salt_seed (c1Col32 base_coeffs d_coeffs)) c1_tree)
    (hc2_comm : TreeCommitted O (c2LeafDigest O c2_salt_seed (c2Col10 h1_coeffs h2_coeffs)) c2_tree)
    (hf_comm : TreeCommitted O (foldedLeafDigest O folded_salt_seed (foldedCol10 (alloc.vec.Vec.deref q1) (by simpa [vec_deref_val_w] using hq1_len))) folded_tree)
    (queries : Array U32 21#usize) (is : Fin 21 → Line₁)
    (his : ∀ j : Fin 21, (Exchange.line (is j)).val = (queries.val[j.val]'(by rw [queries.property]; exact j.isLt)).val)
    (ranks : Array Usize 4#usize)
    (pref : alloc.vec.Vec U8) (hpref_len : pref.val.length = 32440)
    -- Data for build_certificate_and_hints_f5
    (p : Points) (zs : Fin 3 → F × F)
    (hzs : ∀ q : Fin 3, let t := p.t q; zs q = ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)))
    (alpha_pt : Array Quintic 10#usize)
    (hα_c : ∀ i : Fin 10, CanonF (alpha_pt.val[i.val]'(by rw [alpha_pt.property]; exact i.isLt)))
    (hα_v : ∀ i : Fin 10, absF (alpha_pt.val[i.val]'(by rw [alpha_pt.property]; exact i.isLt)) = p.x i)
    (z_pts : Array QuinticCirclePoint 3#usize)
    (hz_c : ∀ q : Fin 3, CanonF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).x ∧
      CanonF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).y)
    (hz_v : ∀ q : Fin 3, (absF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).x,
      absF (z_pts.val[q.val]'(by rw [z_pts.property]; exact q.isLt)).y) = zs q)
    (kappa rho : Quintic) (hkap_c : CanonF kappa) (hrho_c : CanonF rho) (hkap_v : absF kappa = p.kappa)
    (alpha_g : Array Decic 2#usize)
    (hag_c : ∀ k : Fin 2, CanonG (alpha_g.val[k.val]'(by rw [alpha_g.property]; exact k.isLt)))
    (ha0_v : absG (alpha_g.val[0]'(by rw [alpha_g.property]; decide)) = p.alpha)
    (ha1_v : absG (alpha_g.val[1]'(by rw [alpha_g.property]; decide)) = p.beta)
    (state_after35 : Block) (rel_claim query_claim : Decic)
    (final_msg_vals : Fin 64 → Decic) (hfm_c : ∀ j : Fin 64, CanonG (final_msg_vals j))
    (hfm_b : ∀ j : Fin 64,
      ProverRefine2.bytes (((pref.val.drop 10392).take 2560).drop (40 * j.val) |>.take 40) =
        decicBytes (final_msg_vals j))
    (hrep : ∀ (pref3 : alloc.vec.Vec U8),
      pref3.val.length = 64472 → pref3.val.take 32440 = pref.val →
      VerifierReplaySpecNK inst pub hash (alloc.vec.Vec.deref pref3) alpha_pt z_pts kappa rho alpha_g queries
        state_after35 rel_claim query_claim) :
    let u_c : Exchange.Strict.Run.Locations := fun j => (Exchange.line (is j)).val
    let u_f : Exchange.Strict.Run.Locations := fun j => (is j).1.val
    let sib0 := Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c1LeafDigest O c1_salt_seed (c1Col32 base_coeffs d_coeffs)) n j))
    let sib1 := Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c2LeafDigest O c2_salt_seed (c2Col10 h1_coeffs h2_coeffs)) n j))
    let sib2 := Exchange.Strict.Run.siblings u_f (fun n j => value (fullMerkleLayer O (foldedLeafDigest O folded_salt_seed (foldedCol10 (alloc.vec.Vec.deref q1) (by simpa [vec_deref_val_w] using hq1_len))) n j))
    let pad0 := sib0 ++ List.replicate (32 * 347 - sib0.length) 0
    let pad1 := sib1 ++ List.replicate (32 * 347 - sib1.length) 0
    let pad2 := sib2 ++ List.replicate (32 * 307 - sib2.length) 0
    let claims_key : Bytes := octets (value state_after35) ++ [0, (160 + 49).toUInt8] ++ le32 80 ++
      (decicBytes rel_claim ++ decicBytes query_claim)
    let d_cl := O claims_key
    let lambda : F := RO.reduce sampleBasis (value (O (octets (value d_cl) ++ [1])))
    let st_cl := O (octets (value d_cl) ++ [2])
    let f0 : ℕ → G := fun j => if hj : j < 64 then absG (final_msg_vals ⟨j, hj⟩) else 0
    let rel0 : ℕ → G := fun j =>
      ∑ k : Fin 8, dualRawWeightGNK p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)
    let qry0 : ℕ → G := fun j =>
      ∑ i : Fin 21, algebraMap F G (absF rho ^ i.val) *
        algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (is i)).val) j 6)
    let u0 : ℕ → G := fun j => rel0 j + algebraMap F G lambda * qry0 j
    ∃ proof : alloc.vec.Vec U8,
      AspisV2ProverPin8.f5w24_prover.append_paths inst pub hash true shared1024 shared256
        c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
        c2_tree h1_coeffs h2_coeffs folded_tree q1 queries ranks pref =
        Result.ok (core.result.Result.Ok (proof, ranks)) ∧
      proof.val.length = 65372 ∧
      ProverRefine2.bytes proof.val =
        ProverRefine2.bytes pref.val ++ pad0 ++ pad1 ++ pad2 ++
        (certSumcheckTrace O f0 u0 st_cl 6 le_rfl).2.1 ++
        (List.ofFn (fun j : Fin 21 =>
          (List.ofFn (fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor (is j) k)⁻¹).val)).flatten)).flatten := by
  dsimp only
  have hq_lt : ∀ i : Fin 21, (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val < 2097152 := fun i => by
    rw [← his i]; exact (Exchange.line (is i)).isLt
  obtain ⟨c_idx, hc_idx_ok, hc_ne, hc_le, hc_pw, hc_lt, hc_mem⟩ :=
    distinct_sorted_refines hsort hdedup queries false hq_lt
  obtain ⟨f_idx, hf_idx_ok, hf_ne, hf_le, hf_pw, hf_lt, hf_mem⟩ :=
    distinct_sorted_refines hsort hdedup queries true hq_lt
  let u_c : Exchange.Strict.Run.Locations := fun j => (Exchange.line (is j)).val
  let u_f : Exchange.Strict.Run.Locations := fun j => (is j).1.val
  have huf_eq : ∀ i : Fin 21, (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val / 4 = u_f i := fun i => by
    rw [← his i]; unfold u_f
    rw [show (Exchange.line (is i)).val = 4 * (is i).1.val + (is i).2.val from by
      simp [Exchange.line, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]]
    have := (is i).2.isLt; omega
  have hc_mem_uc : ∀ v : ℕ, v ∈ c_idx.val.map (·.val) ↔ ∃ j : Fin 21, u_c j = v := fun v => by
    rw [hc_mem v]; simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨i, h⟩; exact ⟨i, (his i).trans h.symm⟩
    · rintro ⟨i, h⟩; exact ⟨i, h.symm.trans (his i)⟩
  have hf_mem_uf : ∀ v : ℕ, v ∈ f_idx.val.map (·.val) ↔ ∃ j : Fin 21, u_f j = v := fun v => by
    rw [hf_mem v]; simp only [↓reduceIte]
    constructor
    · rintro ⟨i, h⟩; exact ⟨i, (huf_eq i).symm.trans h.symm⟩
    · rintro ⟨i, h⟩; exact ⟨i, h.symm.trans (huf_eq i).symm⟩
  -- Multiproof 0 (C1)
  obtain ⟨mp0, hmp0_ok, hmp0_b⟩ :=
    multiproof_recomputed_refines inst hash
      (AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst)
      O hO hdedup htrunc (c1LeafDigest O c1_salt_seed (c1Col32 base_coeffs d_coeffs)) c1_tree hc1_comm
      (alloc.vec.Vec.deref c_idx) true (hash, true, shared256, base_coeffs, d_coeffs, c1_salt_seed)
      (by simpa [vec_deref_val_w] using hc_ne) (by simpa [vec_deref_val_w] using hc_le)
      (by simpa [vec_deref_val_w] using hc_pw)
      (fun x hx => by simpa using hc_lt x (by simpa [vec_deref_val_w] using hx))
      (fun sid hsid => by
        obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_c1_leaves_refines inst hash O hO.fast htr hrev hrev8
          shared256 hsh256 base_coeffs d_coeffs hbase (fun j => limbs_of_canonF _ (hd j)) c1_salt_seed sid hsid
        exact ⟨sl, hsl_ok, list_eq_fullMerkleRow O _ (256 * sid.val) sl.val hlen hsl_v⟩)
  have hmp0_sib : ProverRefine2.bytes mp0.val =
      Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c1LeafDigest O c1_salt_seed (c1Col32 base_coeffs d_coeffs)) n j)) := by
    rw [hmp0_b, vec_deref_val_w]
    rw [merkleSiblingsOfList_eq_siblings u_c (c_idx.val.map (·.val)) _ hc_mem_uc]
  have hmp0_le : mp0.val.length ≤ 32 * 347 := by
    have hbl : (ProverRefine2.bytes mp0.val).length = mp0.val.length := by simp [ProverRefine2.bytes]
    rw [← hbl, hmp0_sib]
    exact siblings_length_bound_347 u_c _ (fun j => by have := (Exchange.line (is j)).isLt; change (Exchange.line (is j)).val ≤ 2097151; omega)
  -- Multiproof 1 (C2)
  obtain ⟨mp1, hmp1_ok, hmp1_b⟩ :=
    multiproof_recomputed_refines inst hash
      (AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst)
      O hO hdedup htrunc (c2LeafDigest O c2_salt_seed (c2Col10 h1_coeffs h2_coeffs)) c2_tree hc2_comm
      (alloc.vec.Vec.deref c_idx) true (hash, true, shared256, h1_coeffs, h2_coeffs, c2_salt_seed)
      (by simpa [vec_deref_val_w] using hc_ne) (by simpa [vec_deref_val_w] using hc_le)
      (by simpa [vec_deref_val_w] using hc_pw)
      (fun x hx => by simpa using hc_lt x (by simpa [vec_deref_val_w] using hx))
      (fun sid hsid => by
        obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_c2_leaves_refines inst hash O hO.fast htr hrev hrev8
          shared256 hsh256 h1_coeffs h2_coeffs (fun j => limbs_of_canonF _ (hh1 j)) (fun j => limbs_of_canonF _ (hh2 j)) c2_salt_seed sid hsid
        exact ⟨sl, hsl_ok, list_eq_fullMerkleRow O _ (256 * sid.val) sl.val hlen hsl_v⟩)
  have hmp1_sib : ProverRefine2.bytes mp1.val =
      Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c2LeafDigest O c2_salt_seed (c2Col10 h1_coeffs h2_coeffs)) n j)) := by
    rw [hmp1_b, vec_deref_val_w]
    rw [merkleSiblingsOfList_eq_siblings u_c (c_idx.val.map (·.val)) _ hc_mem_uc]
  have hmp1_le : mp1.val.length ≤ 32 * 347 := by
    have hbl : (ProverRefine2.bytes mp1.val).length = mp1.val.length := by simp [ProverRefine2.bytes]
    rw [← hbl, hmp1_sib]
    exact siblings_length_bound_347 u_c _ (fun j => by have := (Exchange.line (is j)).isLt; change (Exchange.line (is j)).val ≤ 2097151; omega)
  -- Multiproof 2 (Folded)
  obtain ⟨mp2, hmp2_ok, hmp2_b⟩ :=
    multiproof_recomputed_refines inst hash
      (AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst)
      O hO hdedup htrunc (foldedLeafDigest O folded_salt_seed (foldedCol10 (alloc.vec.Vec.deref q1) (by simpa [vec_deref_val_w] using hq1_len))) folded_tree hf_comm
      (alloc.vec.Vec.deref f_idx) true (hash, true, shared1024, q1, folded_salt_seed)
      (by simpa [vec_deref_val_w] using hf_ne) (by simpa [vec_deref_val_w] using hf_le)
      (by simpa [vec_deref_val_w] using hf_pw)
      (fun x hx => by have := hf_lt x (by simpa [vec_deref_val_w] using hx); simp at this; omega)
      (fun sid hsid => by
        obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_folded_leaves_g_refines inst hash O hO.fast htr hrev hrev8
          shared1024 hsh1024 (alloc.vec.Vec.deref q1) (by simpa [vec_deref_val_w] using hq1_len)
          (fun j => by simpa only [vec_deref_val_w] using hq1_c j) folded_salt_seed sid hsid
        exact ⟨sl, hsl_ok, list_eq_fullMerkleRow O _ (256 * sid.val) sl.val hlen hsl_v⟩)
  have hmp2_sib : ProverRefine2.bytes mp2.val =
      Exchange.Strict.Run.siblings u_f (fun n j => value (fullMerkleLayer O (foldedLeafDigest O folded_salt_seed (foldedCol10 (alloc.vec.Vec.deref q1) (by simpa [vec_deref_val_w] using hq1_len))) n j)) := by
    rw [hmp2_b, vec_deref_val_w]
    rw [merkleSiblingsOfList_eq_siblings u_f (f_idx.val.map (·.val)) _ hf_mem_uf]
  have hmp2_le : mp2.val.length ≤ 32 * 307 := by
    have hbl : (ProverRefine2.bytes mp2.val).length = mp2.val.length := by simp [ProverRefine2.bytes]
    rw [← hbl, hmp2_sib]
    exact siblings_length_bound_307 u_f _ (fun j => by have := (is j).1.isLt; change (is j).1.val ≤ 524287; omega)
  -- Append 3 padded slots (347, 347, 307)
  obtain ⟨pref1, hs0_ok, hp1_l, hp1_b⟩ := append_slot_refines pref mp0 347#usize (by decide) (by rw [hpref_len]; decide) hmp0_le
  obtain ⟨pref2, hs1_ok, hp2_l, hp2_b⟩ := append_slot_refines pref1 mp1 347#usize (by decide) (by rw [hp1_l, hpref_len]; decide) hmp1_le
  obtain ⟨pref3, hs2_ok, hp3_l, hp3_b⟩ := append_slot_refines pref2 mp2 307#usize (by decide) (by rw [hp2_l, hp1_l, hpref_len]; decide) hmp2_le
  have hp3_len64472 : pref3.val.length = 64472 := by rw [hp3_l, hp2_l, hp1_l, hpref_len]; decide
  have hp3_take : pref3.val.take 32440 = pref.val := by
    have hbl : ∀ (v : alloc.vec.Vec U8), (ProverRefine2.bytes v.val).length = v.val.length := fun _ => by simp [ProverRefine2.bytes]
    have hbytes_inj : Function.Injective ProverRefine2.bytes := by
      intro l1 l2 h
      have hmap : l1.map (fun b : U8 => b.val.toUInt8) = l2.map (fun b : U8 => b.val.toUInt8) := h
      apply List.ext_getElem
      · have := congrArg List.length hmap; simpa using this
      · intro i hi1 hi2
        have hg := congrArg (fun l => l[i]?) hmap
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.map_some, Option.some.injEq] at hg
        apply UScalar.val_eq_imp
        have h1 := congrArg UInt8.toNat hg
        simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at h1
        have hb1 : l1[i].val < 256 := l1[i].bv.isLt
        have hb2 : l2[i].val < 256 := l2[i].bv.isLt
        rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at h1; exact h1
    apply hbytes_inj
    have hmap_take : ProverRefine2.bytes (pref3.val.take 32440) = (ProverRefine2.bytes pref3.val).take 32440 := by
      simp [ProverRefine2.bytes, List.map_take]
    rw [hmap_take, hp3_b, hp2_b, hp1_b, List.append_assoc, List.append_assoc]
    rw [List.take_append_of_le_length (by rw [hbl, hpref_len]), List.take_of_length_le (by rw [hbl, hpref_len])]
  -- Build certificate & geometry hints
  have hfm_b3 : ∀ j : Fin 64,
      ProverRefine2.bytes ((((alloc.vec.Vec.deref pref3).val.drop 10392).take 2560).drop (40 * j.val) |>.take 40) =
        decicBytes (final_msg_vals j) := fun j => by
    rw [vec_deref_val_w]
    have hslice_eq : (pref3.val.drop 10392).take 2560 = (pref.val.drop 10392).take 2560 := by
      have h1 : pref3.val.take 32440 = pref.val := hp3_take
      rw [← h1, List.drop_take, List.take_take]; simp
    rw [hslice_eq]; exact hfm_b j
  obtain ⟨proof, hcert_ok, hproof_l, hproof_b⟩ :=
    build_certificate_and_hints_f5_nk_refines inst hash O hO.digest htr hie pub (alloc.vec.Vec.deref pref3)
      (by rw [vec_deref_val_w]; exact hp3_len64472) p zs hzs alpha_pt hα_c hα_v z_pts hz_c hz_v
      kappa rho hkap_c hrho_c hkap_v alpha_g hag_c ha0_v ha1_v queries is his state_after35
      rel_claim query_claim final_msg_vals hfm_c hfm_b3 (hrep pref3 hp3_len64472 hp3_take)
  refine ⟨proof, ?_, hproof_l, ?_⟩
  · have hbr_ok : ∀ {α : Type} (v : α),
        core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := AspisV2Prover.verifier.Error) v) =
          Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
    
    have hsl0 : Array.index_usize SLOT_NODES 0#usize = Result.ok 347#usize := by simp [SLOT_NODES, Array.index_usize]
    have hsl1 : Array.index_usize SLOT_NODES 1#usize = Result.ok 347#usize := by simp [SLOT_NODES, Array.index_usize]
    have hsl2 : Array.index_usize SLOT_NODES 2#usize = Result.ok 307#usize := by simp [SLOT_NODES, Array.index_usize]
    unfold AspisV2ProverPin8.f5w24_prover.append_paths
    rw [eq_f5w24_prover_distinct_sorted, hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
    rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
        eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
        hmp0_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
        eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
        hmp1_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
        eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
        hmp2_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [eq_f5w24_format_SLOT_NODES, eq_f5w24_prover_append_paths_append_slot,
        hsl0, bind_ok, hs0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hsl1, bind_ok, hs1_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hsl2, bind_ok, hs2_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hcert_ok, bind_ok, hbr_ok, bind_ok]
  · rw [hproof_b]; simp only [vec_deref_val_w, hp3_b, hp2_b, hp1_b]
    have hl0 : mp0.val.length = (ProverRefine2.bytes mp0.val).length := by simp [ProverRefine2.bytes]
    have hl1 : mp1.val.length = (ProverRefine2.bytes mp1.val).length := by simp [ProverRefine2.bytes]
    have hl2 : mp2.val.length = (ProverRefine2.bytes mp2.val).length := by simp [ProverRefine2.bytes]
    rw [hl0, hl1, hl2, hmp0_sib, hmp1_sib, hmp2_sib]
    simp only [show (347#usize).val = 347 from rfl, show (307#usize).val = 307 from rfl, List.append_assoc]
    refine congrArg (ProverRefine2.bytes pref.val ++ ·)
      (congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (_ ++ ·)
        (congrArg (_ ++ ·) (congrArg (· ++ _) ?_)))))))
    have hck : (octets (value state_after35) ++ [0, (160 + 49).toUInt8] ++ le32 80 ++ (decicBytes rel_claim ++ decicBytes query_claim)) =
        (octets (value state_after35) ++ ([0, (160 + 49).toUInt8] ++ (le32 80 ++ (decicBytes rel_claim ++ decicBytes query_claim)))) := by
      simp only [List.append_assoc]
    exact congrArg (fun k => (certSumcheckTrace O
      (fun j => if hj : j < 64 then absG (final_msg_vals ⟨j, hj⟩) else 0)
      (fun j => (∑ k : Fin 8, dualRawWeightGNK p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)) +
        algebraMap F G (RO.reduce sampleBasis (value (O (octets (value (O k)) ++ [1])))) *
        (∑ i : Fin 21, algebraMap F G (absF rho ^ i.val) *
          algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (is i)).val) j 6)))
      (O (octets (value (O k)) ++ [2])) 6 le_rfl).2.1) hck

#print axioms build_certificate_and_hints_f5_nk_refines
#print axioms append_paths_nk_refines

end V2.NKWallet.Arith
