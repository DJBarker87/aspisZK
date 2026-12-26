import Checkpoints6
import WireAssemblyPart1

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ZK3.Honest.Trial
open V2.ZK3.Concrete (Points)
open V2.ZK3.StrictRank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open f5w24_prover f5w24_format f5w24_verify r1_wire
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest
  c1Col32 c2Col10 foldedCol10 certSumcheckTrace

/-- **Headline `build_certificate_and_hints_f5` refinement**: chains all 5 sub-stages
(`compute_geometry_hints_f5`, `c1.open_all_sorted`, `c2.open_all_sorted`,
`folded.open_all_sorted`, and `fold_opening_bytes_f5` / `r1_wire.encode_wire_f5`)
into the exact 7,280-byte certificate-and-hints block. -/
theorem build_certificate_and_hints_f5_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (htr : TryReserveExactSpec) (hie : ResultIsErrSpec)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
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
    (hrep : VerifierReplaySpec inst pub hash prefix_with_nodes alpha_pt z_pts kappa rho alpha_g queries
      state_after35 rel_claim query_claim) :
    let claims_key : Bytes := octets (value state_after35) ++ [0, (160 + 49).toUInt8] ++ le32 80 ++
      (decicBytes rel_claim ++ decicBytes query_claim)
    let d_cl := O claims_key
    let lambda : F := RO.reduce sampleBasis (value (O (octets (value d_cl) ++ [1])))
    let st_cl := O (octets (value d_cl) ++ [2])
    let f0 : ℕ → G := fun j => if hj : j < 64 then absG (final_msg_vals ⟨j, hj⟩) else 0
    let rel0 : ℕ → G := fun j =>
      ∑ k : Fin 8, dualRawWeightG p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)
    let qry0 : ℕ → G := fun j =>
      ∑ i : Fin 21, algebraMap F G (absF rho ^ i.val) *
        algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (is i)).val) j 6)
    let u0 : ℕ → G := fun j => rel0 j + algebraMap F G lambda * qry0 j
    ∃ out : alloc.vec.Vec U8,
      f5w24_one_tx.build_certificate_and_hints_f5 inst pub prefix_with_nodes hash =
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
    ∑ k : Fin 8, dualRawWeightG p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)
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
    hgeo_ok, ⟨hgeo_lz_l, hgeo_lz_c, hgeo_lz_v⟩, hw21_ok, hop_ok, hproj_ok, hjb_ok, hls_ok,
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
      f5w24_one_tx.build_certificate_and_hints_f5_loop0 { start := 0#usize, «end» := 64#usize } fm_sl
        (alloc.vec.Vec.with_capacity Decic 64#usize) = Result.ok f1 ∧
      ∃ hf1l : f1.val.length = 64,
      (∀ j (hj : j < f1.val.length), CanonG (f1.val[j]'hj)) ∧
      ∀ j (hj : j < 64), absG (f1.val[j]'(by rw [hf1l]; exact hj)) = f0 j := by
    have hrec : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 64) (acc : alloc.vec.Vec Decic)
        (hal : acc.val.length = j.val) (hac : ∀ k (hk : k < acc.val.length), CanonG (acc.val[k]'hk))
        (hav : ∀ k (hk : k < j.val), absG (acc.val[k]'(by rw [hal]; exact hk)) = f0 k),
        ∃ out : alloc.vec.Vec Decic,
          f5w24_one_tx.build_certificate_and_hints_f5_loop0 { start := j, «end» := 64#usize } fm_sl acc = Result.ok out ∧
          ∃ hol : out.val.length = 64, (∀ k (hk : k < out.val.length), CanonG (out.val[k]'hk)) ∧
          ∀ k (hk : k < 64), absG (out.val[k]'(by rw [hol]; exact hk)) = f0 k := by
      intro rem; induction rem with
      | zero =>
        intro j hj acc hal hac hav
        have hje : j = 64#usize := UScalar.val_eq_imp _ _ (by change j.val = 64; omega)
        subst hje; refine ⟨acc, ?_, ⟨hal, hac, hav⟩⟩
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop0; rw [loop]; dsimp only
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop0.body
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
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop0; rw [loop]; dsimp only
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop0.body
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
      f5w24_one_tx.build_certificate_and_hints_f5_loop1 { start := 0#usize, «end» := 64#usize } alpha_g pw kp
        (alloc.vec.Vec.with_capacity Decic 64#usize) = Result.ok rel1 ∧
      ∃ hl : rel1.val.length = 64, (∀ j (hj : j < rel1.val.length), CanonG (rel1.val[j]'hj)) ∧
      ∀ j (hj : j < 64), absG (rel1.val[j]'(by rw [hl]; exact hj)) = rel0 j := by
    have hinner : ∀ (j : Usize) (hj : j.val < 64),
        ∃ acc : Decic,
          f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0 { start := 0#usize, «end» := 8#usize }
            alpha_g pw kp j Decic.ZERO = Result.ok acc ∧
          CanonG acc ∧ absG acc = rel0 j.val := by
      intro j hj
      have hrec : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = 8) (acc : Decic) (ha : CanonG acc),
          ∃ out : Decic,
            f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0 { start := k, «end» := 8#usize }
              alpha_g pw kp j acc = Result.ok out ∧
            CanonG out ∧ absG out = absG acc + ∑ d : Fin rem,
              dualRawWeightG p.x zs (k.val + d.val) j.val p.alpha p.beta * algebraMap F G (p.kappa ^ (k.val + d.val)) := by
        intro rem; induction rem with
        | zero =>
          intro k hk acc ha
          have hke : k = 8#usize := UScalar.val_eq_imp _ _ (by change k.val = 8; omega)
          subst hke; refine ⟨acc, ?_, ha, by simp⟩
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0; rw [loop]; dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0.body
          rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
        | succ rem ih =>
          intro k hk acc ha
          have hklt : k.val < 8 := by omega
          let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_big _ (by omega))
          have hnext := usize_range_next_lt_w k 8#usize hklt (by decide)
          obtain ⟨d, hd_ok, cd, ad⟩ := point_weights_dual_raw_g_refines p.x zs pw hpw_inv' k j hklt hj alpha_g (hag_c ⟨0, by decide⟩) (hag_c ⟨1, by decide⟩)
          have hgk := arr_idx_w kp k (by rw [kp.property]; exact hklt)
          obtain ⟨d1, hd1_ok, cd1, ad1⟩ := g_mul_f d (kp.val[k.val]'(by rw [kp.property]; exact hklt)) cd (hkp_c ⟨k.val, hklt⟩)
          obtain ⟨acc1, ha1_ok, ca1, aa1⟩ := g_add acc d1 ha cd1
          obtain ⟨out, hrest, cout, aout⟩ := ih k1 (by change k.val + 1 + rem = 8; omega) acc1 ca1
          refine ⟨out, ?_, cout, ?_⟩
          · unfold f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0; rw [loop]; dsimp only
            unfold f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only; rw [hd_ok, bind_ok, hgk, bind_ok, hd1_ok, bind_ok, ha1_ok, bind_ok, bind_ok]
            exact hrest
          · rw [aout, aa1, ad1, ad, ha0_v, ha1_v, hkp_v ⟨k.val, hklt⟩, hkap_v, Fin.sum_univ_succ (n := rem)]
            have hrest_s : ∑ d : Fin rem, dualRawWeightG p.x zs (k1.val + d.val) j.val p.alpha p.beta * algebraMap F G (p.kappa ^ (k1.val + d.val)) =
                ∑ d : Fin rem, dualRawWeightG p.x zs (k.val + d.succ.val) j.val p.alpha p.beta * algebraMap F G (p.kappa ^ (k.val + d.succ.val)) := by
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
          f5w24_one_tx.build_certificate_and_hints_f5_loop1 { start := j, «end» := 64#usize } alpha_g pw kp acc = Result.ok out ∧
          ∃ hol : out.val.length = 64, (∀ k (hk : k < out.val.length), CanonG (out.val[k]'hk)) ∧
          ∀ k (hk : k < 64), absG (out.val[k]'(by rw [hol]; exact hk)) = rel0 k := by
      intro rem; induction rem with
      | zero =>
        intro j hj acc hal hac hav
        have hje : j = 64#usize := UScalar.val_eq_imp _ _ (by change j.val = 64; omega)
        subst hje; refine ⟨acc, ?_, ⟨hal, hac, hav⟩⟩
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop1; rw [loop]; dsimp only
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop1.body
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
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop1; rw [loop]; dsimp only
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop1.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hv_ok, bind_ok, hp1, bind_ok, bind_ok]; exact hrest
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
      f5w24_one_tx.build_certificate_and_hints_f5_loop2 { start := 0#usize, «end» := QUERIES } geo w21 qry_init =
        Result.ok qry1 ∧
      ∃ hql : qry1.val.length = 64, (∀ j (hj : j < qry1.val.length), CanonF (qry1.val[j]'hj)) ∧
      ∀ j (hj : j < 64), algebraMap F G (absF (qry1.val[j]'(by rw [hql]; exact hj))) = qry0 j := by
    -- Basis builder loop2_loop0: builds 64-element Concrete.line basis for node
    have hbas : ∀ (node0 : M31) (hn0 : CanonM31 node0),
        ∃ bas : Array M31 64#usize,
          f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0 { start := 0#i32, «end» := 6#i32 } node0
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
            f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0 { start := j, «end» := n } node bas n = Result.ok bas1 ∧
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
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0; rw [loop]; dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body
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
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0; rw [loop]; dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body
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
            f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0 { start := b_i, «end» := 6#i32 } node bas n = Result.ok bas_o ∧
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
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0; rw [loop]; dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body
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
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0; rw [loop]; dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body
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
          f5w24_one_tx.build_certificate_and_hints_f5_loop2 { start := i, «end» := QUERIES } geo w21 qcur = Result.ok qout ∧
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
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2; rw [loop]; dsimp only
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2.body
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
              f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1 { start := j, «end» := 64#usize } w21 qc i bas = Result.ok q1 ∧
              ∃ hq1l : q1.val.length = 64, (∀ k (hk : k < q1.val.length), CanonF (q1.val[k]'hk)) ∧
              ∀ k (hk : k < 64), absF (q1.val[k]'(by rw [hq1l]; exact hk)) =
                absF (qcur.val[k]'(by rw [hql]; exact hk)) + absF rho ^ i.val * algebraMap M F (absM31 (bas.val[k]'(by rw [bas.property]; exact hk))) := by
          intro rj; induction rj with
          | zero =>
            intro j hj qc hqlc hqcc hqvc
            have hje : j = 64#usize := UScalar.val_eq_imp _ _ (by change j.val = 64; omega)
            subst hje; refine ⟨qc, ?_, ⟨hqlc, hqcc, fun k hk => by simpa [hk] using hqvc k hk⟩⟩
            unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1; rw [loop]; dsimp only
            unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body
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
            unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1; rw [loop]; dsimp only
            unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body
            rw [hnextj, prod_bind_ok]; dsimp only
            rw [hgq, bind_ok, hgw, bind_ok, hgb, bind_ok, hq2, bind_ok, hq3, bind_ok, hmut, prod_bind_ok, bind_ok]
            dsimp only
            unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1 at hrestj
            simpa only [f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body, hgw] using hrestj
        obtain ⟨qcur1, hqcur1_ok, ⟨hqcur1_l, hqcur1_c, hqcur1_v⟩⟩ :=
          hadd_q 64 0#usize (by decide) qcur hql hqc (fun k hk => by simp)
        obtain ⟨qout, hrest, ⟨hqol, hqoc, hqov⟩⟩ := ih i1 (by change i.val + 1 + rem = 21; omega) qcur1 hqcur1_l hqcur1_c
          (fun j hj => by
            rw [hqcur1_v j hj, map_add, map_mul, hqv j hj]
            rw [show i1.val = i.val + 1 from rfl, Finset.sum_range_succ, dite_eq_left hilt]
            rw [(hbas_spec ⟨j, hj⟩).2, hnode_eq, ← IsScalarTower.algebraMap_apply M F G])
        refine ⟨qout, ?_, ⟨hqol, hqoc, hqov⟩⟩
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2; rw [loop]; dsimp only
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop2.body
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
    transcript_scalar_f_refines inst O { state := state_after35, hash } hO f5w24_one_tx.ROW_CLAIMS
      (Array.to_slice cl_arr) (by rw [Array.val_to_slice, cl_arr.property]; decide)
  have hcl_key : transcriptAbsorbKey state_after35 f5w24_one_tx.ROW_CLAIMS (Array.to_slice cl_arr) = claims_key := by
    unfold transcriptAbsorbKey transcriptFrame claims_key
    rw [Array.val_to_slice, cl_arr.property, hcl_b, f5w24_one_tx.ROW_CLAIMS]
    simp only [UScalar.ofNatCore_val_eq, List.append_assoc]
  have hlam_eq : absF lam_q = lambda := by rw [hlam_a, hcl_key]
  have hst_cl_eq : O (octets (value (O (transcriptAbsorbKey state_after35 f5w24_one_tx.ROW_CLAIMS (Array.to_slice cl_arr)))) ++ [2]) = st_cl := by
    rw [hcl_key]
  -- Loop 3: u1[j] = rel1[j] + lam_q * qry1[j] = u0 j
  have hloop3 : ∃ u1 : alloc.vec.Vec Decic,
      f5w24_one_tx.build_certificate_and_hints_f5_loop3 { start := 0#usize, «end» := 64#usize } rel1 qry1 lam_q
        (alloc.vec.Vec.with_capacity Decic 64#usize) = Result.ok u1 ∧
      ∃ hu1l : u1.val.length = 64, (∀ j (hj : j < u1.val.length), CanonG (u1.val[j]'hj)) ∧
      ∀ j (hj : j < 64), absG (u1.val[j]'(by rw [hu1l]; exact hj)) = u0 j := by
    have hrec : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 64) (acc : alloc.vec.Vec Decic)
        (hal : acc.val.length = j.val) (hac : ∀ k (hk : k < acc.val.length), CanonG (acc.val[k]'hk))
        (hav : ∀ k (hk : k < j.val), absG (acc.val[k]'(by rw [hal]; exact hk)) = u0 k),
        ∃ out : alloc.vec.Vec Decic,
          f5w24_one_tx.build_certificate_and_hints_f5_loop3 { start := j, «end» := 64#usize } rel1 qry1 lam_q acc = Result.ok out ∧
          ∃ hol : out.val.length = 64, (∀ k (hk : k < out.val.length), CanonG (out.val[k]'hk)) ∧
          ∀ k (hk : k < 64), absG (out.val[k]'(by rw [hol]; exact hk)) = u0 k := by
      intro rem; induction rem with
      | zero =>
        intro j hj acc hal hac hav
        have hje : j = 64#usize := UScalar.val_eq_imp _ _ (by change j.val = 64; omega)
        subst hje; refine ⟨acc, ?_, ⟨hal, hac, hav⟩⟩
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop3; rw [loop]; dsimp only
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop3.body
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
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop3; rw [loop]; dsimp only
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop3.body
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
        core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) v) =
          Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
    have hne_len : (Slice.len prefix_with_nodes != UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide))) = false := by
      simp; apply UScalar.val_eq_imp; exact hp_len
    unfold f5w24_one_tx.build_certificate_and_hints_f5
    rw [fmt_off_certificate, bind_ok, hne_len]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [fmt_proof_bytes, bind_ok]
    dsimp only [buf0, pb] at hext_b1 hres_b2
    rw [hext_b1, bind_ok, hres_b2, bind_ok, hfp_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hvq, hhints_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hgeo_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hvr, hw21_ok, bind_ok, fmt_off_openings, bind_ok, fmt_off_nodes, bind_ok, hop_ok, bind_ok]
    rw [hproj_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hjb_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hva, hls_ok, prod_bind_ok]
    have hq_tail : ∀ (x y : Decic), x = rhs1 → y = query_claim →
        (let (rhs1, rhs2) := (x, y)
         do let b ← core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs1 rhs1
            if b = true then Result.ok (core.result.Result.Err verifier.Error.Query)
            else do
              let i5 ← OFF_ROUND0; let i6 ← OFF_FOLDED_ROOT
              let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i5, «end» := i6 }
              let d ← alpha_g.index_usize 0#usize
              let r5 ← f5w24_one_tx.finish_relation_round_g s3 d val.claim
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 => do
                let i7 ← OFF_ROUND1; let i8 ← OFF_FINAL
                let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i7, «end» := i8 }
                let d1 ← alpha_g.index_usize 1#usize
                let r6 ← f5w24_one_tx.finish_relation_round_g s4 d1 val5
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val6 => do
                  let r7 ← f5w24_weights.PointWeightsF5W24.new val.point_alpha val.z
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val7 => do
                    let kp ← f5w24_weights.powers_f 8#usize val.kappa
                    let final_msg ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i8, «end» := UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide)) }
                    let f1_ ← f5w24_one_tx.build_certificate_and_hints_f5_loop0 { start := 0#usize, «end» := 64#usize } final_msg (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let relation1 ← f5w24_one_tx.build_certificate_and_hints_f5_loop1 { start := 0#usize, «end» := 64#usize } alpha_g val7 kp (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let query ← alloc.vec.from_elem Quintic.Insts.CoreCloneClone Quintic.ZERO 64#usize
                    let query1 ← f5w24_one_tx.build_certificate_and_hints_f5_loop2 { start := 0#usize, «end» := QUERIES } geo w21 query
                    let t ← f5w24_verify.TranscriptF5.resume inst hash val.state
                    let a ← f5w24_one_tx.claims_bytes_g val6 rhs2
                    let s5 ← lift a.to_slice
                    let (lambda, t1) ← TranscriptF5.scalar_f inst t f5w24_one_tx.ROW_CLAIMS s5 false
                    let u1_ ← f5w24_one_tx.build_certificate_and_hints_f5_loop3 { start := 0#usize, «end» := 64#usize } relation1 query1 lambda (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let i9 ← lift (U32.wrapping_shl 1#u32 30#u32)
                    let i10 ← CERTIFICATE_BYTES
                    let cert1_ ← f5w24_one_tx.build_certificate_and_hints_f5_loop4 inst { start := 0#usize, «end» := 6#usize } f1_ t1 u1_ i9 (alloc.vec.Vec.with_capacity U8 i10)
                    let i11 ← OFF_GEOMETRY
                    let (s6_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide)), «end» := i11 }
                    let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6_ cert1_.deref
                    let (s9_, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (index_mut_back s8) { start := i11 }
                    let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9_ hints.deref
                    Result.ok (core.result.Result.Ok (index_mut_back1 s11))
                  | core.ops.control_flow.ControlFlow.Break res_err =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) res_err
                | core.ops.control_flow.ControlFlow.Break res_err =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) res_err
              | core.ops.control_flow.ControlFlow.Break res_err =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) res_err) =
        Result.ok (core.result.Result.Ok buf4) := by
      rintro x y rfl rfl
      dsimp only
      rw [hne_ok, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [fmt_off_round0, bind_ok, fmt_off_folded_root, bind_ok, hr0_ok, bind_ok,
          arr_idx_w alpha_g 0#usize (by rw [alpha_g.property]; decide), bind_ok]
      simp only [UScalar.ofNatCore_val_eq]
      rw [hfr0_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [fmt_off_round1, bind_ok, fmt_off_final, bind_ok, hr1_ok, bind_ok,
          arr_idx_w alpha_g 1#usize (by rw [alpha_g.property]; decide), bind_ok]
      simp only [UScalar.ofNatCore_val_eq]
      rw [hfr1_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [hvpa, hvz, hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [hvk, hkp_ok, bind_ok, hfm_sl_ok, bind_ok,
          hf1_ok, bind_ok, hrel1_ok, bind_ok, hfe_q, bind_ok, hqry1_ok, bind_ok,
          hvs, f5w24_verify.TranscriptF5.resume, bind_ok, hcl_ok, bind_ok, bind_lift,
          hlam_ok, prod_bind_ok, hst_cl_eq, hu1_ok, bind_ok, bind_lift,
          fmt_certificate_bytes, bind_ok, hcert1_ok, bind_ok,
          fmt_off_geometry, bind_ok, hs6_ok, prod_bind_ok, hcp_c, bind_ok]
      dsimp only [buf3] at hs9_ok
      rw [hs9_ok, prod_bind_ok, hcp_h, bind_ok]
    exact hq_tail rhs1 query_claim rfl rfl
  · rw [hb4_v, bytes_append, bytes_append, hcert1_b, hhints_b]

/-! ### 7. `f5w24_prover.append_paths` refinement -/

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

theorem append_paths_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O)
    (htr : TryReserveExactSpec) (hie : ResultIsErrSpec) (hdrop : CoreMemDropSpec) (htrunc : VecTruncateSpec)
    (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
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
    (c1_tree c2_tree folded_tree : f5w24_prover.PrunedArityTree)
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
      VerifierReplaySpec inst pub hash (alloc.vec.Vec.deref pref3) alpha_pt z_pts kappa rho alpha_g queries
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
      ∑ k : Fin 8, dualRawWeightG p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)
    let qry0 : ℕ → G := fun j =>
      ∑ i : Fin 21, algebraMap F G (absF rho ^ i.val) *
        algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (is i)).val) j 6)
    let u0 : ℕ → G := fun j => rel0 j + algebraMap F G lambda * qry0 j
    ∃ proof : alloc.vec.Vec U8,
      f5w24_prover.append_paths inst pub hash true shared1024 shared256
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
      (f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst)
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
      (f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst)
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
      (f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst)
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
    build_certificate_and_hints_f5_refines inst hash O hO.digest htr hie pub (alloc.vec.Vec.deref pref3)
      (by rw [vec_deref_val_w]; exact hp3_len64472) p zs hzs alpha_pt hα_c hα_v z_pts hz_c hz_v
      kappa rho hkap_c hrho_c hkap_v alpha_g hag_c ha0_v ha1_v queries is his state_after35
      rel_claim query_claim final_msg_vals hfm_c hfm_b3 (hrep pref3 hp3_len64472 hp3_take)
  refine ⟨proof, ?_, hproof_l, ?_⟩
  · have hbr_ok : ∀ {α : Type} (v : α),
        core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) v) =
          Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
    
    have hsl0 : Array.index_usize SLOT_NODES 0#usize = Result.ok 347#usize := by simp [SLOT_NODES, Array.index_usize]
    have hsl1 : Array.index_usize SLOT_NODES 1#usize = Result.ok 347#usize := by simp [SLOT_NODES, Array.index_usize]
    have hsl2 : Array.index_usize SLOT_NODES 2#usize = Result.ok 307#usize := by simp [SLOT_NODES, Array.index_usize]
    unfold f5w24_prover.append_paths
    rw [hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
    rw [hmp0_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [hmp1_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [hmp2_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [hsl0, bind_ok, hs0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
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
      (fun j => (∑ k : Fin 8, dualRawWeightG p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)) +
        algebraMap F G (RO.reduce sampleBasis (value (O (octets (value (O k)) ++ [1])))) *
        (∑ i : Fin 21, algebraMap F G (absF rho ^ i.val) *
          algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (is i)).val) j 6)))
      (O (octets (value (O k)) ++ [2])) 6 le_rfl).2.1) hck

/-! ### 8. Headline `f5w24_prover.prove_opening` refinement to `Wire.encode` -/

/-- Exact 16-byte wire header matching `V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes` (`Priv/P12/Wire.lean:63`). -/
theorem magic_s2_header_eq_wire_headerBytes :
    ProverRefine2.bytes MAGIC.val ++ [2] ++ List.replicate 7 0 =
      V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes := by
  unfold V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes f5w24_format.MAGIC
  simp [ProverRefine2.bytes, ProverRefine2.byte, List.replicate]
  rfl

/-- Replay is required only when the guard and the three path appends succeeded.
The projection records all arguments together, including the otherwise discarded
row 35 draw. No transcript field can be chosen independently of the prefix. -/
def ReplayAt {H : Type} (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hash : H) (run : Result (core.result.Result ReplayIn verifier.Error)) : Prop :=
  match run.match with
  | .ok (core.result.Result.Ok r) =>
    ∃ rel query, VerifierReplaySpec inst pub hash (alloc.vec.Vec.deref r.buf)
      r.alpha r.z r.kappa r.rho r.pair r.queries r.state rel query
  | _ => True

theorem ReplayAt.at_call {H : Type} {inst : aspis_core.digest.Digest32 H} {pub hash run}
    (h : ReplayAt inst pub hash run) {r : ReplayIn}
    (e : run = Result.ok (core.result.Result.Ok r)) :
    ∃ rel query, VerifierReplaySpec inst pub hash (alloc.vec.Vec.deref r.buf)
      r.alpha r.z r.kappa r.rho r.pair r.queries r.state rel query := by
  subst run
  simpa only [ReplayAt, Result.match.ok] using h

/-- **Headline `f5w24_prover.prove_opening` refinement**: executes OOD evaluation, affine
mixing (`row 30`), inactive sum (`row 31`), folding rounds 0 & 1 (`rows 32, 33`) with
`commit_folded_g`, final message (`row 34`), query scan (`TranscriptF5.queries`), `row 35`,
hiding-rank check (`ranks_joint_g` + `hiding_rank_f5`), trace-rank check (`trace_guard_w24`),
16-byte header + openings (`19,488 B`) + padded Merkle multiproofs (`32,032 B`) + 6-round
certificate (`480 B`) + geometry hints (`420 B`), proving:
1. If `TranscriptF5.queries` fails to collect 21 distinct queries in 8 blocks, `prove_opening`
   returns `Ok (Err verifier.Error.Transcript)` (no scan/allocation panic).
2. Else if `¬ (StrictRank.determinantTest ∧ StrictRank.four (blocks p))` (hiding rank guard
   fails), `prove_opening` returns `Ok (Err verifier.Error.Rejected)`.
3. Else if `¬ (∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p)` (trace rank
   guard fails), `prove_opening` returns `Ok (Err verifier.Error.Rejected)`.
4. Else `prove_opening` returns `Ok (Ok (proof, ranks))` with `proof.length = 65372` and exact
   byte-for-byte equality to `Wire.headerBytes ++ sem_bytes ++ folding_bytes ++ openings ++ pad0 ++ pad1 ++ pad2 ++ cert ++ hints`. -/
theorem prove_opening_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec) (hclr : VecClearSpec) (hrc : RangeContainsUsizeSpec)
    (hie : ResultIsErrSpec) (hdrop : CoreMemDropSpec)
    (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hsh1024 : SharedLoPointsInv 1024 shared1024)
    (hsh256 : SharedLoPointsInv 256 shared256)
    (c1_salt_seed c2_salt_seed folded_salt_seed : Block)
    (c1_tree c2_tree : f5w24_prover.PrunedArityTree)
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
    (hrep : ReplayAt inst pub hash (beforeReplay inst pub hash true shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2)) :
    ∃ (res : core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) verifier.Error),
      f5w24_prover.prove_opening inst pub hash true shared1024 shared256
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
        ((v_q.val < 21 ∧ res = core.result.Result.Err verifier.Error.Transcript) ∨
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
              V2.ZK3.StrictRank.four (V2.ZK3.Concrete.blocks p)
            let h_tr := ∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p
            -- Branch 2a: hiding rank guard or trace guard failed -> Err Rejected
            ((¬ (h_hide ∧ h_tr) ∧ res = core.result.Result.Err verifier.Error.Rejected) ∨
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
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) v) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
  have hbr_err : ∀ {α : Type} (e : verifier.Error),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err (T := α) e) =
        Result.ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := fun _ => rfl
  have hfrom_res : ∀ {α : Type} (e : verifier.Error),
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
        (core.convert.FromSame verifier.Error) (core.result.Result.Err e) =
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
  obtain ⟨inact, hinact_ok, hinact_c, _⟩ := inactive_sum_g_refines alphaf zsf pw hpw_inv (alloc.vec.Vec.deref q)
    (by rw [vec_deref_val_w]; exact hq_l) (fun j => by simpa only [vec_deref_val_w] using hq_c j)
  obtain ⟨inact_b, hinact_b_ok, _⟩ := g_to_le_bytes inact
  obtain ⟨kappa, hkap_ok, hkap_c, _⟩ := transcript_scalar_f_refines inst O t1 hO.digest 31#u8
    (Array.to_slice inact_b) (by rw [Array.val_to_slice, inact_b.property]; decide)
  let t2 : TranscriptF5 H := { t1 with state := O (octets (value (O (transcriptAbsorbKey t1.state 31#u8 (Array.to_slice inact_b)))) ++ [2]) }
  obtain ⟨weights, hwt_ok, hwt_l, hwt_c, hwt_v⟩ := point_weights_materialize_refines alphaf zsf pw hpw_inv kappa hkap_c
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
  have hfr_ok : f5w24_prover.PrunedArityTree.root folded_tree = Result.ok folded_root :=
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
  have hprefix_to_cf2 : f5w24_prover.prove_opening inst pub hash true shared1024 shared256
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
          let ranks ← f5w24_rank.ranks_joint_g pw s26 (Array.make 3#usize [d12, d13, d14]) (Array.make 2#usize [alpha0, alpha1]) s27
          let b ← f5w24_rank.hiding_rank_f5 ranks d12 d13
          if b then
            let s28 ← lift (Array.to_slice val2)
            let r3 ← f5w24_rank.trace_guard_w24 pw s28 3#usize
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i3 ← OFF_CERTIFICATE
              let pref := alloc.vec.Vec.with_capacity U8 i3
              let s29 ← lift (Array.to_slice MAGIC)
              let pref1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref s29
              let i4 ← transport.Variant.tag transport.Variant.S2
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
              let (r4, pref11) ← f5w24_prover.append_openings inst hash pref10 val2 base_coeffs h1_coeffs h2_coeffs d_coeffs s38 c1_salt_seed c2_salt_seed folded_salt_seed
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                f5w24_prover.append_paths inst pub hash true shared1024 shared256 c1_salt_seed c2_salt_seed folded_salt_seed
                  c1_tree base_coeffs d_coeffs c2_tree h1_coeffs h2_coeffs folded_tree q1 val2 ranks pref11
              | core.ops.control_flow.ControlFlow.Break res_err =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ((alloc.vec.Vec U8) × (Array Usize 4#usize)) (core.convert.FromSame verifier.Error) res_err
            | core.ops.control_flow.ControlFlow.Break res_err =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ((alloc.vec.Vec U8) × (Array Usize 4#usize)) (core.convert.FromSame verifier.Error) res_err
          else Result.ok (core.result.Result.Err verifier.Error.Rejected)
        | core.ops.control_flow.ControlFlow.Break res_err =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ((alloc.vec.Vec U8) × (Array Usize 4#usize)) (core.convert.FromSame verifier.Error) res_err) := by
    unfold f5w24_prover.prove_opening
    rw [hep0_ok, bind_ok, hep1_ok, bind_ok, hep2_ok, bind_ok, fmt_ood_endpoints_bytes, bind_ok,
        bind_lift, hv0_ok, bind_ok]
    dsimp only [ob0] at hob1_ext
    simp only [hob1_ext, bind_ok, bind_lift, hv1_ok, hob2_ext, hv2_ok, hob3_ext]
    rw [ht0, bind_ok]; dsimp only [t0] at hgp_ok
    rw [hgp_ok, prod_bind_ok, hq_ok, bind_ok]
    dsimp only [z_arr] at hpw_ok
    rw [hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hinact_ok, bind_ok, hinact_b_ok, bind_ok]
    dsimp only [t1] at hkap_ok
    rw [hkap_ok, prod_bind_ok, hwt_ok, bind_ok, hc0_ok, bind_ok,
        arr_idx_w c0 0#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 1#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 2#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 3#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 5#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 6#usize (by rw [c0.property]; decide), bind_ok]
    simp only [UScalar.ofNatCore_val_eq]
    dsimp only [c0_6] at hc0_b_ok; rw [hc0_b_ok, bind_ok]
    dsimp only [t2] at ha0_ok; rw [ha0_ok, prod_bind_ok]
    rw [hq1_ok, bind_ok, hw1_ok, bind_ok, hft_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hfr_ok, bind_ok,
        hdrop, bind_ok, hc1_ok, bind_ok, hdrop, bind_ok,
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
    dsimp only [t4] at hq_scan_ok; rw [hq_scan_ok, prod_bind_ok]
    rfl
  -- Case split on query scan success (v_q.val = 21 vs v_q.val < 21)
  by_cases hv21 : v_q.val < 21
  · have hqr : queryResult u_q v_q = core.result.Result.Err verifier.Error.Transcript := by
      unfold queryResult; rw [ite_eq_right (by intro h; have := congrArg UScalar.val h; change v_q.val = 21 at this; omega)]
    refine ⟨core.result.Result.Err verifier.Error.Transcript, ?_,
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
          V2.ZK3.Concrete.dualWeight p j.val := fun j => by
      simpa only [vec_deref_val_w] using (by
        rw [hwt_v j, combinedWeightF, map_sum]
        unfold V2.ZK3.Concrete.dualWeight
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl (fun k _ => by
          rw [map_mul, map_pow, rawWeightF_eq_concrete_W p zsf hzsf_param k.val j.val k.isLt j.isLt,
              mul_comm, map_mul, map_pow]))
    obtain ⟨ranks, hrk_ok, hr0, hr1, hr2, hr3⟩ :=
      ranks_joint_g_refines hclr hrc hrev p pw zsf hpw_inv hzsf_param (alloc.vec.Vec.deref weights)
        (by rw [vec_deref_val_w]; exact hwt_l) (fun j hj => by simpa only [vec_deref_val_w] using hwt_c j (by rw [vec_deref_val_w] at hj; exact hj))
        hwt_dual g_ext
        (fun k => by fin_cases k; exact hgp_c ⟨27, by decide⟩; exact hgp_c ⟨28, by decide⟩; exact hgp_c ⟨29, by decide⟩)
        (fun k => by fin_cases k <;> rfl)
        a_pair (fun k => by fin_cases k; exact ha0_c; exact ha1_c) rfl rfl
        (Array.to_slice u_q) (by rw [Array.val_to_slice, u_q.property]; rfl)
        (fun qi => by simpa [Array.val_to_slice, V2.Sound.N] using huq_lt qi)
        (fun qi => by simp [Array.val_to_slice, p, his qi])
    have hhide_ok := hiding_rank_f5_refines p ranks hr0 hr1 hr2 hr3
      (gp.val[27]'(by rw [gp.property]; decide)) (gp.val[28]'(by rw [gp.property]; decide))
      (hgp_c ⟨27, by decide⟩) (hgp_c ⟨28, by decide⟩)
    let h_hide := (absF (gp.val[27]'(by rw [gp.property]; decide)).lo * absF (gp.val[28]'(by rw [gp.property]; decide)).hi ≠
        absF (gp.val[27]'(by rw [gp.property]; decide)).hi * absF (gp.val[28]'(by rw [gp.property]; decide)).lo) ∧
      V2.ZK3.StrictRank.four (V2.ZK3.Concrete.blocks p)
    let h_tr := ∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p
    by_cases hh : h_hide
    · -- Hiding rank passed -> run trace_guard_w24
      have htg := trace_guard_w24_refines hrev p zsf hzsf_param pw hpw_inv (Array.to_slice u_q)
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
          (f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst) O hO hdedup htrunc
          (c1LeafDigest O c1_salt_seed (c1Col32 base_coeffs d_coeffs)) c1_tree hc1_comm (alloc.vec.Vec.deref c_idx) true
          (hash, true, shared256, base_coeffs, d_coeffs, c1_salt_seed) (by simpa [vec_deref_val_w] using hc_ne)
          (by simpa [vec_deref_val_w] using hc_le) (by simpa [vec_deref_val_w] using hc_pw)
          (fun x hx => by simpa using hc_lt x (by simpa [vec_deref_val_w] using hx))
          (fun sid hsid => by
            obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_c1_leaves_refines inst hash O hO.fast htr hrev hrev8
              shared256 hsh256 base_coeffs d_coeffs hbase (fun j => limbs_of_canonF _ (hd j)) c1_salt_seed sid hsid
            exact ⟨sl, hsl_ok, list_eq_fullMerkleRow O _ (256 * sid.val) sl.val hlen hsl_v⟩)
        obtain ⟨mp1, hmp1_ok, hmp1_b⟩ := multiproof_recomputed_refines inst hash
          (f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst) O hO hdedup htrunc
          (c2LeafDigest O c2_salt_seed (c2Col10 h1_coeffs h2_coeffs)) c2_tree hc2_comm (alloc.vec.Vec.deref c_idx) true
          (hash, true, shared256, h1_coeffs, h2_coeffs, c2_salt_seed) (by simpa [vec_deref_val_w] using hc_ne)
          (by simpa [vec_deref_val_w] using hc_le) (by simpa [vec_deref_val_w] using hc_pw)
          (fun x hx => by simpa using hc_lt x (by simpa [vec_deref_val_w] using hx))
          (fun sid hsid => by
            obtain ⟨sl, hsl_ok, hlen, hsl_v⟩ := subtree_c2_leaves_refines inst hash O hO.fast htr hrev hrev8
              shared256 hsh256 h1_coeffs h2_coeffs (fun j => limbs_of_canonF _ (hh1 j)) (fun j => limbs_of_canonF _ (hh2 j)) c2_salt_seed sid hsid
            exact ⟨sl, hsl_ok, list_eq_fullMerkleRow O _ (256 * sid.val) sl.val hlen hsl_v⟩)
        obtain ⟨mp2, hmp2_ok, hmp2_b⟩ := multiproof_recomputed_refines inst hash
          (f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error inst) O hO hdedup htrunc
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
        have htag2 : transport.Variant.tag transport.Variant.S2 = Result.ok 2#u8 := by simp [transport.Variant.tag]
        have hprojection :
            beforeReplay inst pub hash true shared1024 shared256
              c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
              c2_tree h1_coeffs h2_coeffs sem_bytes state3 alpha z0 z1 z2 =
            Result.ok (core.result.Result.Ok ⟨pp3, alpha, z_arr, kappa, rho, a_pair, u_q, st35⟩) := by
          unfold beforeReplay
          rw [hep0_ok, bind_ok, hep1_ok, bind_ok, hep2_ok, bind_ok, fmt_ood_endpoints_bytes, bind_ok,
              bind_lift, hv0_ok, bind_ok]
          dsimp only [ob0] at hob1_ext
          simp only [hob1_ext, bind_ok, bind_lift, hv1_ok, hob2_ext, hv2_ok, hob3_ext]
          rw [ht0, bind_ok]; dsimp only [t0] at hgp_ok
          rw [hgp_ok, prod_bind_ok, hq_ok, bind_ok]
          dsimp only [z_arr] at hpw_ok
          rw [hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hinact_ok, bind_ok, hinact_b_ok, bind_ok]
          dsimp only [t1] at hkap_ok
          rw [hkap_ok, prod_bind_ok, hwt_ok, bind_ok, hc0_ok, bind_ok,
              arr_idx_w c0 0#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 1#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 2#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 3#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 5#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 6#usize (by rw [c0.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [c0_6] at hc0_b_ok; rw [hc0_b_ok, bind_ok]
          dsimp only [t2] at ha0_ok; rw [ha0_ok, prod_bind_ok]
          rw [hq1_ok, bind_ok, hw1_ok, bind_ok, hft_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hfr_ok, bind_ok,
              hdrop, bind_ok, hc1_ok, bind_ok, hdrop, bind_ok,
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
          dsimp only [t4] at hq_scan_ok; rw [hq_scan_ok, prod_bind_ok]
          rw [hqr, hbr_ok, bind_ok]; dsimp only; rw [hrho_ok, bind_ok,
              arr_idx_w gp 27#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 28#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 29#usize (by rw [gp.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [g_ext, a_pair] at hrk_ok; rw [hrk_ok, bind_ok, hhide_ok, bind_ok]
          rw [decide_eq_true hh, ite_eq_left rfl, htg_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [fmt_off_certificate, bind_ok]
          dsimp only [pref0] at hp1_e
          rw [hp1_e, bind_ok, htag2, bind_ok, hp2_p, bind_ok, hp3_e, bind_ok,
              hp4_e, bind_ok, hp5_e, bind_ok, hp6_e, bind_ok, hp7_e, bind_ok,
              hp8_e, bind_ok, hp9_e, bind_ok, hp10_e, bind_ok,
              hap_op_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          unfold beforeCert
          rw [hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
          rw [hmp0_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, hmp1_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, hmp2_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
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
          build_certificate_and_hints_f5_refines inst hash O hO.digest htr hie pub (alloc.vec.Vec.deref pp3)
            (by rw [vec_deref_val_w]; exact hpp3_len64472) p zsf hzsf_param alpha hα_c (fun _ => rfl)
            z_arr hz_arr_c (fun _ => rfl) kappa rho hkap_c hrho_c rfl a_pair
            (fun k => by fin_cases k; exact ha0_c; exact ha1_c) rfl rfl u_q is his st35 rel_cl qry_cl
            (fun j => fm.val[j.val]'(by rw [hfm_l]; exact j.isLt)) (fun j => hfm_c j.val (by omega))
            hfm_pp3 hrep_pp3
        have hcert_len : (certSumcheckTrace O
            (fun j => if hj : j < 64 then absG (fm.val[j]'(by rw [hfm_l]; exact hj)) else 0)
            (fun j => (∑ k : Fin 8, dualRawWeightG p.x zsf k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)) +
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
          rw [fmt_off_certificate, bind_ok, bind_lift]
          dsimp only [pref0] at hp1_e
          rw [hp1_e, bind_ok, htag2, bind_ok, hp2_p, bind_ok, bind_lift, hp3_e, bind_ok,
              hp4_e, bind_ok, hp5_e, bind_ok, bind_lift, hp6_e, bind_ok, hp7_e, bind_ok,
              bind_lift, hp8_e, bind_ok, hp9_e, bind_ok, hp10_e, bind_ok,
              hap_op_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          unfold f5w24_prover.append_paths
          rw [hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
          rw [hmp0_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, hmp1_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, hmp2_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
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
            rw [← magic_s2_header_eq_wire_headerBytes]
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
        refine ⟨core.result.Result.Err verifier.Error.Rejected, ?_,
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
      refine ⟨core.result.Result.Err verifier.Error.Rejected, ?_,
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

#print axioms powers_f_refines
#print axioms field_f_refines
#print axioms field_g_refines
#print axioms distinct_sorted_refines
#print axioms append_openings_refines
#print axioms append_slot_refines
#print axioms geometry_row_refines
#print axioms compute_geometry_hints_f5_refines
#print axioms finish_relation_round_g_refines
#print axioms claims_bytes_g_refines
#print axioms build_certificate_and_hints_f5_refines
#print axioms append_paths_refines
#print axioms prove_opening_refines

end
end V2.ProverRefine4
