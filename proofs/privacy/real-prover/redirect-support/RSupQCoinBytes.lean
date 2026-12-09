import RSupQCoinBase

/-!
# RSupQCoinBytes — Byte-Layout Preservation of `one_tx::pack_nodes` & Parse-Side Equality

Family-free (imports ONLY `RSupQCoinBase` and below).

Proves directly from the emitted Aeneas code (`ProverAspis/Funs.lean`):
1. Exact constant evaluations for every `compact.OFF_*` and `one_tx.format.*` offset
   (`OFF_SEMANTIC = 16`, ..., `OFF_NODES = 28,359`, `OFF_CERTIFICATE = 55,431`,
   `format.PROOF_BYTES = 55,815`).
2. `pack_nodes_layout`: whenever `one_tx.pack_nodes proof queries cert = ok (Ok packed)`:
   - `packed.val.length = 55815` (`format.PROOF_BYTES`),
   - `packed.val.take 8 = format.MAGIC.val`,
   - `packed.val.slice 8 28359 = proof.val.slice 8 28359`,
   - `packed.val.drop 55431 = cert.val` (and `cert.val.length = 384`).
3. Parse-side equality across any two proofs agreeing on bytes `[8 .. 28359)`:
   - `canonical_scan_eq_of_slice8`,
   - `wide_view_eq_of_slice8`,
   - `relation_view_eq_of_slice8`,
   - `openings_slice_eq_of_slice8`,
   - `preparePackedParse_eq_of_slice8` + `prepare_packed_eq_parse_bind`,
   - `parse_packed_shape_reduces_to_magic_ne`.
4. `final_sumcheck_rounds_loop1_loop0_canonical`: `s0` computed by the inner sumcheck loop
   is unconditionally `WideExactCanonical`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Fix32Core

open Aeneas Aeneas.Std Result ProverAspis Classical
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.R2L PTOP.R2L.Asm

/-! ## 1. Exact `compact.OFF_*` & `one_tx.format.*` Offsets -/

theorem usize_sub_ok_of_le (a b : Usize) (hle : b.val ≤ a.val) :
    ∃ c : Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  have hnotlt : ¬ (a.val < b.val) := by omega
  refine ⟨⟨BitVec.ofNat _ (a.val - b.val)⟩, ?_, ?_⟩
  · simp only [HSub.hSub, UScalar.sub, hnotlt, ↓reduceIte]
  · change (BitVec.ofNat System.Platform.numBits (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    have ha : a.val < 2 ^ System.Platform.numBits := a.hBounds
    exact Nat.mod_eq_of_lt (by omega)

theorem compact_logical_semantic_val (platform : I1.PlatformWord64) :
    ∃ x : Usize, compact.LOGICAL_SEMANTIC = ok x ∧ x.val = 13831 := by
  unfold compact.LOGICAL_SEMANTIC verifier.SEMANTIC_BYTES
  have h29 : (29#usize : Usize).val = 29 := by decide
  have h32 : (32#usize : Usize).val = 32 := by decide
  have h12903 : (12903#usize : Usize).val = 12903 := by decide
  obtain ⟨i, hi, hiv⟩ := usize_mul_ok_of_lt platform 29#usize 32#usize (by rw [h29, h32]; decide)
  rw [h29, h32] at hiv
  obtain ⟨j, hj, hjv⟩ := usize_add_ok_of_lt platform 12903#usize i (by omega)
  refine ⟨j, ?_, by omega⟩
  simp only [hi, hj, bind_ok]

theorem compact_off_y1_val (platform : I1.PlatformWord64) :
    ∃ x : Usize, compact.OFF_Y1 = ok x ∧ x.val = 7031 := by
  obtain ⟨ls, hls, hlsv⟩ := compact_logical_semantic_val platform
  have h1 : (1#usize : Usize).val = 1 := by decide
  have h10 : (10#usize : Usize).val = 10 := by decide
  have h16 : (16#usize : Usize).val = 16 := by decide
  have h28 : (28#usize : Usize).val = 28 := by decide
  have h29 : (29#usize : Usize).val = 29 := by decide
  have h87 : (87#usize : Usize).val = 87 := by decide
  have hscv : ∃ scv : Usize, compact.SEMANTIC_COMPACT_VALUES = ok scv ∧ scv.val = 426 := by
    unfold compact.SEMANTIC_COMPACT_VALUES
    obtain ⟨i, hi, hiv⟩ := usize_mul_ok_of_lt platform 10#usize 28#usize (by rw [h10, h28]; decide)
    rw [h10, h28] at hiv
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok_of_lt platform 1#usize i (by omega)
    obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok_of_lt platform 87#usize 29#usize (by omega)
    obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok_of_lt platform i1 i2 (by omega)
    obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok_of_lt platform i3 29#usize (by omega)
    refine ⟨i4, ?_, by omega⟩
    simp only [hi, hi1, hi2, hi3, hi4, bind_ok]
  obtain ⟨scv, hscv_eq, hscvv⟩ := hscv
  have hcs : ∃ cs : Usize, compact.COMPACT_SEMANTIC = ok cs ∧ cs.val = 7015 := by
    unfold compact.COMPACT_SEMANTIC
    obtain ⟨i1, hi1, hi1v⟩ := usize_mul_ok_of_lt platform 16#usize scv (by rw [h16, hscvv]; decide)
    rw [h16, hscvv] at hi1v
    obtain ⟨cs, hcs_eq, hcsv⟩ := usize_sub_ok_of_le ls i1 (by omega)
    refine ⟨cs, ?_, by omega⟩
    simp only [hscv_eq, hi1, hls, hcs_eq, bind_ok]
  obtain ⟨cs, hcs_eq, hcsv⟩ := hcs
  unfold compact.OFF_Y1
  have hsem := compact_off_semantic_val
  obtain ⟨y1, hy1, hy1v⟩ := usize_add_ok_of_lt platform compact.OFF_SEMANTIC cs (by omega)
  refine ⟨y1, ?_, by omega⟩
  simp only [hcs_eq, hy1, bind_ok]

theorem compact_all_offsets_exact (platform : I1.PlatformWord64) :
    (∃ x : Usize, compact.OFF_Y1 = ok x ∧ x.val = 7031) ∧
    (∃ x : Usize, compact.OFF_INACTIVE = ok x ∧ x.val = 7495) ∧
    (∃ x : Usize, compact.OFF_ROUND0 = ok x ∧ x.val = 7527) ∧
    (∃ x : Usize, compact.OFF_FOLDED_ROOT = ok x ∧ x.val = 7751) ∧
    (∃ x : Usize, compact.OFF_ROUND1 = ok x ∧ x.val = 7783) ∧
    (∃ x : Usize, compact.OFF_FINAL = ok x ∧ x.val = 8007) ∧
    (∃ x : Usize, compact.OFF_OPENINGS = ok x ∧ x.val = 10055) ∧
    (∃ x : Usize, compact.OFF_NODES = ok x ∧ x.val = 28359) := by
  obtain ⟨y1, hy1, hy1v⟩ := compact_off_y1_val platform
  have h16 : (16#usize : Usize).val = 16 := by decide
  have h29 : (29#usize : Usize).val = 29 := by decide
  have h32 : (32#usize : Usize).val = 32 := by decide
  have h224 : (224#usize : Usize).val = 224 := by decide
  have hcy1 : ∃ cy : Usize, compact.COMPACT_Y1 = ok cy ∧ cy.val = 464 := by
    unfold compact.COMPACT_Y1
    obtain ⟨c, hc, hcv⟩ := usize_mul_ok_of_lt platform 29#usize 16#usize (by rw [h29, h16]; decide)
    rw [h29, h16] at hcv
    exact ⟨c, hc, by omega⟩
  obtain ⟨cy, hcy, hcyv⟩ := hcy1
  obtain ⟨inact, hinact_add, hinactv⟩ := usize_add_ok_of_lt platform y1 cy (by omega)
  have hinact : compact.OFF_INACTIVE = ok inact := by
    unfold compact.OFF_INACTIVE; simp only [hy1, hcy, hinact_add, bind_ok]
  obtain ⟨r0, hr0_add, hr0v⟩ := usize_add_ok_of_lt platform inact 32#usize (by omega)
  have hr0 : compact.OFF_ROUND0 = ok r0 := by
    unfold compact.OFF_ROUND0; simp only [hinact, hr0_add, bind_ok]
  obtain ⟨fr, hfr_add, hfrv⟩ := usize_add_ok_of_lt platform r0 224#usize (by omega)
  have hfr : compact.OFF_FOLDED_ROOT = ok fr := by
    unfold compact.OFF_FOLDED_ROOT; simp only [hr0, hfr_add, bind_ok]
  obtain ⟨r1, hr1_add, hr1v⟩ := usize_add_ok_of_lt platform fr 32#usize (by omega)
  have hr1 : compact.OFF_ROUND1 = ok r1 := by
    unfold compact.OFF_ROUND1; simp only [hfr, hr1_add, bind_ok]
  obtain ⟨fin, hfin_add, hfinv⟩ := usize_add_ok_of_lt platform r1 224#usize (by omega)
  have hfin : compact.OFF_FINAL = ok fin := by
    unfold compact.OFF_FINAL; simp only [hr1, hfin_add, bind_ok]
  have hfl : compact.FINAL_LEN.val = 64 := by unfold compact.FINAL_LEN; decide
  obtain ⟨fl32, hfl32, hfl32v⟩ := usize_mul_ok_of_lt platform compact.FINAL_LEN 32#usize (by rw [hfl, h32]; decide)
  rw [hfl, h32] at hfl32v
  obtain ⟨op, hop_add, hopv⟩ := usize_add_ok_of_lt platform fin fl32 (by omega)
  have hop : compact.OFF_OPENINGS = ok op := by
    unfold compact.OFF_OPENINGS; simp only [hfl32, hfin, hop_add, bind_ok]
  obtain ⟨opLen, hopLen, hopLenv⟩ := compact_opening_val platform
  have hqv : compact.QUERIES.val = 22 := by unfold compact.QUERIES; decide
  obtain ⟨qop, hqop, hqopv⟩ := usize_mul_ok_of_lt platform compact.QUERIES opLen (by rw [hqv, hopLenv]; decide)
  rw [hqv, hopLenv] at hqopv
  obtain ⟨nodes, hnodes_add, hnodesv⟩ := usize_add_ok_of_lt platform op qop (by omega)
  have hnodes : compact.OFF_NODES = ok nodes := by
    unfold compact.OFF_NODES; simp only [hopLen, hqop, hop, hnodes_add, bind_ok]
  exact ⟨⟨y1, hy1, hy1v⟩, ⟨inact, hinact, by omega⟩, ⟨r0, hr0, by omega⟩,
    ⟨fr, hfr, by omega⟩, ⟨r1, hr1, by omega⟩, ⟨fin, hfin, by omega⟩,
    ⟨op, hop, by omega⟩, ⟨nodes, hnodes, by omega⟩⟩

theorem one_tx_format_offsets_exact (platform : I1.PlatformWord64) :
    (∃ x : Usize, verifier.candidate.one_tx.format.OFF_NODES = ok x ∧ x.val = 28359) ∧
    (∃ x : Usize, verifier.candidate.one_tx.format.slot_offset 1#usize = ok x ∧ x.val = 37831) ∧
    (∃ x : Usize, verifier.candidate.one_tx.format.slot_offset 2#usize = ok x ∧ x.val = 47303) ∧
    (∃ x : Usize, verifier.candidate.one_tx.format.OFF_CERTIFICATE = ok x ∧ x.val = 55431) ∧
    (∃ x : Usize, verifier.candidate.one_tx.format.PROOF_BYTES = ok x ∧ x.val = 55815) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨offNodes, hNodes, hNodesv⟩⟩ := compact_all_offsets_exact platform
  obtain ⟨hs0, ⟨s1, hs1, hs1v⟩, ⟨s2, hs2, hs2v⟩, ⟨s3, hs3, hs3v⟩⟩ :=
    one_tx_slot_offset_vals platform hNodes (by omega)
  obtain ⟨cb, hcb, hcbv⟩ := one_tx_certificate_bytes_val platform
  have hof : verifier.candidate.one_tx.format.OFF_NODES = ok offNodes := by
    unfold verifier.candidate.one_tx.format.OFF_NODES; exact hNodes
  have hoc : verifier.candidate.one_tx.format.OFF_CERTIFICATE = ok s3 := by
    unfold verifier.candidate.one_tx.format.OFF_CERTIFICATE; exact hs3
  obtain ⟨pb, hpb_add, hpbv⟩ := usize_add_ok_of_lt platform s3 cb (by omega)
  have hpb : verifier.candidate.one_tx.format.PROOF_BYTES = ok pb := by
    unfold verifier.candidate.one_tx.format.PROOF_BYTES
    simp only [hoc, hcb, hpb_add, bind_ok]
  exact ⟨⟨offNodes, hof, hNodesv⟩, ⟨s1, hs1, by omega⟩, ⟨s2, hs2, by omega⟩,
    ⟨s3, hoc, by omega⟩, ⟨pb, hpb, by omega⟩⟩

/-! ## 2. `append_merged_nodes`, `pack_tree`, and `pack_nodes_layout` -/

theorem append_merged_nodes_loop_preserves_prefix
    (known : Slice ((U32 × U32) × (Array U8 32#usize)))
    (merged : alloc.vec.Vec (U32 × U32)) :
    ∀ (rem : Nat) (out out' : alloc.vec.Vec U8) (m : Usize) (failed : Bool),
      merged.val.length < 10000 →
      m.val + rem = merged.val.length →
      verifier.candidate.one_tx.append_merged_nodes_loop out known merged m failed = ok (out', false) →
      failed = false ∧
      out'.val.length = out.val.length + 32 * rem ∧
      out'.val.take out.val.length = out.val := by
  have h1u : (1#usize : Usize).val = 1 := by decide
  intro rem
  induction rem with
  | zero =>
    intro out out' m failed hmlen hm hrun
    unfold verifier.candidate.one_tx.append_merged_nodes_loop at hrun
    rw [loop_step_3] at hrun
    unfold verifier.candidate.one_tx.append_merged_nodes_loop.body at hrun
    have hnotlt : ¬ (m < alloc.vec.Vec.len merged) := by
      change ¬ (m.val < merged.val.length); omega
    simp only [hnotlt, ↓reduceIte, bind_ok] at hrun
    have hp := (res_ok_inj hrun).symm
    rcases Prod.mk.inj hp with ⟨hout, hfail⟩
    subst hout; subst hfail
    exact ⟨rfl, by simp, List.take_length⟩
  | succ r ih =>
    intro out out' m failed hmlen hm hrun
    unfold verifier.candidate.one_tx.append_merged_nodes_loop at hrun
    rw [loop_step_3] at hrun
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hrun
    unfold verifier.candidate.one_tx.append_merged_nodes_loop.body at hbody
    have hlt : m < alloc.vec.Vec.len merged := by
      change m.val < merged.val.length; omega
    simp only [hlt, ↓reduceIte] at hbody
    cases failed with
    | true =>
      simp only [↓reduceIte] at hbody
      have hcf := (res_ok_inj hbody).symm; subst hcf
      simp only [bind_ok] at hcont
      have hp := res_ok_inj hcont
      cases (Prod.mk.inj hp).2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbody
      obtain ⟨p, hp, hrest1⟩ := res_bind_eq_ok hbody
      obtain ⟨o, ho, hrest2⟩ := res_bind_eq_ok hrest1
      cases o with
      | none =>
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hrest2
        have hcf := (res_ok_inj hrest2).symm; subst hcf
        have hm1 : (Std.Usize.wrapping_add m 1#usize).val = m.val + 1 :=
          pv_usize_wrapping_add_val platformWord_holds m 1#usize (by omega)
        have hbad := ih out out' (Std.Usize.wrapping_add m 1#usize) true hmlen (by omega) hcont
        cases hbad.1
      | some node =>
        obtain ⟨⟨out2, f2⟩, hinner, hrest3⟩ := res_bind_eq_ok hrest2
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hinner
        obtain ⟨out2', hext, hok2⟩ := res_bind_eq_ok hinner
        rcases Prod.mk.inj (res_ok_inj hok2) with ⟨rfl, rfl⟩
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hrest3
        have hcf := (res_ok_inj hrest3).symm; subst hcf
        have hm1 : (Std.Usize.wrapping_add m 1#usize).val = m.val + 1 :=
          pv_usize_wrapping_add_val platformWord_holds m 1#usize (by omega)
        have hext_val : out2'.val = out.val ++ node.val := by
          have := vec_extend_from_slice_val out (Array.to_slice node) out2' hext
          simpa [Array.to_slice] using this
        have hn32 : node.val.length = 32 := by simpa using node.property
        have hlen2 : out2'.val.length = out.val.length + 32 := by
          rw [hext_val, List.length_append, hn32]
        obtain ⟨_, hlen_fin, htake_fin⟩ := ih out2' out' (Std.Usize.wrapping_add m 1#usize) false
          hmlen (by omega) hcont
        refine ⟨rfl, by omega, ?_⟩
        have htake2 : out2'.val.take out.val.length = out.val := by
          rw [hext_val, List.take_left]
        calc
          out'.val.take out.val.length
            = (out'.val.take out2'.val.length).take out.val.length := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
          _ = out2'.val.take out.val.length := by rw [htake_fin]
          _ = out.val := htake2

theorem pack_tree_preserves_prefix
    (out out' : alloc.vec.Vec U8) (proof : Slice U8)
    (queries : Array U32 22#usize) (tree s_cur s_nxt maxNodes : Usize)
    (htree : tree.val < 3)
    (hsn : Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES tree = ok maxNodes)
    (hs_nxt : verifier.candidate.one_tx.format.slot_offset (Std.Usize.wrapping_add tree 1#usize) = ok s_nxt)
    (hlen_cur : out.val.length = s_cur.val)
    (hcap : s_cur.val + 32 * maxNodes.val ≤ s_nxt.val)
    (hmax_small : maxNodes.val < 1000)
    (hrun : verifier.candidate.one_tx.pack_tree out proof queries tree = ok (core.result.Result.Ok (), out')) :
    out'.val.length = s_nxt.val ∧ out'.val.take out.val.length = out.val := by
  unfold verifier.candidate.one_tx.pack_tree at hrun
  obtain ⟨⟨r, known⟩, _, h1⟩ := res_bind_eq_ok hrun
  obtain ⟨cf, _, h2⟩ := res_bind_eq_ok h1
  cases cf with
  | Break residual =>
    obtain ⟨r1, hr1, hok⟩ := res_bind_eq_ok h2
    have hp := res_ok_inj hok
    cases residual with
    | Ok inv => cases inv
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_tc_eq, bind_ok] at hr1
      have := res_ok_inj hr1; rw [← this] at hp; cases (Prod.mk.inj hp).1
  | Continue _ =>
    obtain ⟨⟨r1, known1⟩, _, h3⟩ := res_bind_eq_ok h2
    obtain ⟨cf1, _, h4⟩ := res_bind_eq_ok h3
    cases cf1 with
    | Break residual =>
      obtain ⟨r2, hr2, hok⟩ := res_bind_eq_ok h4
      have hp := res_ok_inj hok
      cases residual with
      | Ok inv => cases inv
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_tc_eq, bind_ok] at hr2
        have := res_ok_inj hr2; rw [← this] at hp; cases (Prod.mk.inj hp).1
    | Continue _ =>
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at h4
      obtain ⟨v, _, h5⟩ := res_bind_eq_ok h4
      obtain ⟨merged, _, h6⟩ := res_bind_eq_ok h5
      rw [hsn] at h6
      simp only [bind_tc_eq, bind_ok] at h6
      split at h6
      · have hp := res_ok_inj h6; cases (Prod.mk.inj hp).1
      · rename_i hle_merged
        have hmlen : merged.val.length ≤ maxNodes.val := by
          have : ¬ (maxNodes.val < merged.val.length) := hle_merged; omega
        obtain ⟨⟨r2, out1⟩, happ, h7⟩ := res_bind_eq_ok h6
        obtain ⟨cf2, hcf2, h8⟩ := res_bind_eq_ok h7
        cases cf2 with
        | Break residual =>
          obtain ⟨r3, hr3, hok⟩ := res_bind_eq_ok h8
          have hp := res_ok_inj hok
          cases residual with
          | Ok inv => cases inv
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              bind_tc_eq, bind_ok] at hr3
            have := res_ok_inj hr3; rw [← this] at hp; cases (Prod.mk.inj hp).1
        | Continue _ =>
          have hr2_ok : r2 = core.result.Result.Ok () := by
            cases r2 with
            | Ok u => cases u; rfl
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
              cases res_ok_inj hcf2
          subst hr2_ok
          unfold verifier.candidate.one_tx.append_merged_nodes at happ
          obtain ⟨⟨out1', failed⟩, hloop, hfin⟩ := res_bind_eq_ok happ
          have hfail_false : failed = false ∧ out1' = out1 := by
            cases failed with
            | true =>
              simp at hfin
            | false =>
              simp at hfin
              exact ⟨rfl, hfin⟩
          rcases hfail_false with ⟨rfl, rfl⟩
          obtain ⟨_, hout1_len, hout1_take⟩ :=
            append_merged_nodes_loop_preserves_prefix (alloc.vec.Vec.deref known1) merged
              merged.val.length out out1' 0#usize false (by omega) (by simp) hloop
          obtain ⟨i3, hi3, h8b⟩ := res_bind_eq_ok h8
          rw [hs_nxt] at hi3; have hi3' := res_ok_inj hi3; subst hi3'
          obtain ⟨out2, hres, hok⟩ := res_bind_eq_ok h8b
          have hout2_eq : out2 = out' := (Prod.mk.inj (res_ok_inj hok)).2
          subst hout2_eq
          obtain ⟨hlen_out2, htake_out2⟩ := vec_resize_of_le out1' s_nxt 0#u8 out2 (by omega) hres
          refine ⟨hlen_out2, ?_⟩
          calc
            out2.val.take out.val.length
              = (out2.val.take out1'.val.length).take out.val.length := by
                  rw [List.take_take, Nat.min_eq_left (by omega)]
            _ = out1'.val.take out.val.length := by rw [htake_out2]
            _ = out.val := hout1_take

/-- **Exact packed proof byte layout** proved directly from emitted `one_tx::pack_nodes`:
bytes `0..8` equal `format.MAGIC`, bytes `8..28359` equal `proof[8..28359]`,
bytes `55431..55815` equal `cert`, and total length is `55815`. -/
theorem pack_nodes_layout
    (proof : Slice U8) (queries : Array U32 22#usize) (cert : Slice U8)
    (packed : alloc.vec.Vec U8)
    (hpack : verifier.candidate.one_tx.pack_nodes proof queries cert = ok (core.result.Result.Ok packed)) :
    28359 ≤ proof.val.length ∧
    packed.val.length = 55815 ∧
    packed.val.take 8 = verifier.candidate.one_tx.format.MAGIC.val ∧
    packed.val.slice 8 28359 = proof.val.slice 8 28359 ∧
    packed.val.drop 55431 = cert.val ∧
    cert.val.length = 384 := by
  obtain ⟨_, _, _, _, _, _, _, ⟨offNodes, hNodes, hNodesv⟩⟩ :=
    compact_all_offsets_exact platformWord_holds
  obtain ⟨⟨offNodes', hofNodes, hofNodesv⟩, ⟨s1, hs1, hs1v⟩, ⟨s2, hs2, hs2v⟩,
    ⟨offCert, hoffCert, hoffCertv⟩, ⟨pb, hpb, hpbv⟩⟩ :=
    one_tx_format_offsets_exact platformWord_holds
  have hs3 : verifier.candidate.one_tx.format.slot_offset 3#usize = ok offCert := by
    unfold verifier.candidate.one_tx.format.OFF_CERTIFICATE at hoffCert; exact hoffCert
  have hsn0 : Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES 0#usize = ok 296#usize := by
    simp [verifier.candidate.one_tx.format.SLOT_NODES, Array.index_usize, Array.make]
  have hsn1 : Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES 1#usize = ok 296#usize := by
    simp [verifier.candidate.one_tx.format.SLOT_NODES, Array.index_usize, Array.make]
  have hsn2 : Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES 2#usize = ok 254#usize := by
    simp [verifier.candidate.one_tx.format.SLOT_NODES, Array.index_usize, Array.make]
  have h01 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq; rw [pv_usize_wrapping_add_val platformWord_holds _ _ (by decide)]; decide
  have h12 : Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq; rw [pv_usize_wrapping_add_val platformWord_holds _ _ (by decide)]; decide
  have h23 : Std.Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.eq_of_val_eq; rw [pv_usize_wrapping_add_val platformWord_holds _ _ (by decide)]; decide
  have h296 : (296#usize : Usize).val = 296 := by decide
  have h254 : (254#usize : Usize).val = 254 := by decide
  unfold verifier.candidate.one_tx.pack_nodes at hpack
  rw [hpb] at hpack
  simp only [bind_tc_eq, bind_ok] at hpack
  rw [hNodes] at hpack
  simp only [bind_tc_eq, bind_ok] at hpack
  obtain ⟨s, hs, h1⟩ := res_bind_eq_ok hpack
  obtain ⟨hproof_ge, hs_val⟩ := slice_index_rangeTo_val proof s offNodes hs
  obtain ⟨out1, hout1, h2⟩ := res_bind_eq_ok h1
  have hout1_val : out1.val = proof.val.take 28359 := by
    have := vec_extend_from_slice_val _ s out1 hout1
    simpa [alloc.vec.Vec.with_capacity, hs_val, hNodesv] using this
  have hout1_len : out1.val.length = 28359 := by
    rw [hout1_val, List.length_take]; omega
  obtain ⟨⟨s1m, back⟩, him, h3⟩ := res_bind_eq_ok h2
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at h3
  obtain ⟨s3m, hcopy, h4⟩ := res_bind_eq_ok h3
  obtain ⟨_, _, hout2_len, hout2_take8, hout2_drop8⟩ :=
    vec_overwrite_prefix_val out1 8#usize (Array.to_slice verifier.candidate.one_tx.format.MAGIC)
      s1m s3m back him hcopy
  set out2 := back s3m
  have h8v : (8#usize : Usize).val = 8 := by decide
  rw [h8v] at hout2_take8 hout2_drop8
  have hout2_take8' : out2.val.take 8 = verifier.candidate.one_tx.format.MAGIC.val := by
    simpa [Array.to_slice] using hout2_take8
  -- Tree 0
  obtain ⟨⟨r0, out3⟩, hpt0, h5⟩ := res_bind_eq_ok h4
  obtain ⟨cf0, hcf0, h6⟩ := res_bind_eq_ok h5
  cases cf0 with
  | Break residual =>
    cases residual with
    | Ok inv => cases inv
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_tc_eq, bind_ok] at h6
      cases res_ok_inj h6
  | Continue _ =>
    have hr0_ok : r0 = core.result.Result.Ok () := by
      cases r0 with
      | Ok u => cases u; rfl
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0
    subst hr0_ok
    obtain ⟨hout3_len, hout3_take⟩ := pack_tree_preserves_prefix out2 out3 proof queries
      0#usize offNodes s1 296#usize (by decide) hsn0 (by rw [h01]; exact hs1)
      (by omega) (by omega) (by omega) hpt0
    -- Tree 1
    obtain ⟨⟨r1, out4⟩, hpt1, h7⟩ := res_bind_eq_ok h6
    obtain ⟨cf1, hcf1, h8⟩ := res_bind_eq_ok h7
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok inv => cases inv
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_tc_eq, bind_ok] at h8
        cases res_ok_inj h8
    | Continue _ =>
      have hr1_ok : r1 = core.result.Result.Ok () := by
        cases r1 with
        | Ok u => cases u; rfl
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      subst hr1_ok
      obtain ⟨hout4_len, hout4_take⟩ := pack_tree_preserves_prefix out3 out4 proof queries
        1#usize s1 s2 296#usize (by decide) hsn1 (by rw [h12]; exact hs2)
        (by omega) (by omega) (by omega) hpt1
      -- Tree 2
      obtain ⟨⟨r2, out5⟩, hpt2, h9⟩ := res_bind_eq_ok h8
      obtain ⟨cf2, hcf2, h10⟩ := res_bind_eq_ok h9
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok inv => cases inv
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            bind_tc_eq, bind_ok] at h10
          cases res_ok_inj h10
      | Continue _ =>
        have hr2_ok : r2 = core.result.Result.Ok () := by
          cases r2 with
          | Ok u => cases u; rfl
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
        subst hr2_ok
        obtain ⟨hout5_len, hout5_take⟩ := pack_tree_preserves_prefix out4 out5 proof queries
          2#usize s2 offCert 254#usize (by decide) hsn2 (by rw [h23]; exact hs3)
          (by omega) (by omega) (by omega) hpt2
        -- Append cert
        obtain ⟨out6, hext6, h11⟩ := res_bind_eq_ok h10
        have hout6_val : out6.val = out5.val ++ cert.val :=
          vec_extend_from_slice_val out5 cert out6 hext6
        split at h11
        · cases res_ok_inj h11
        · rename_i hne
          have hpack_eq : out6 = packed := by
            have := res_ok_inj h11; cases this; rfl
          subst hpack_eq
          have hlen_packed : out6.val.length = 55815 := by
            have heq_len : alloc.vec.Vec.len out6 = pb := by
              by_contra hneq
              apply hne
              simp [bne, hneq]
            have := congrArg UScalar.val heq_len
            simpa [alloc.vec.Vec.len, hpbv] using this
          have hcert_len : cert.val.length = 384 := by
            have : out6.val.length = out5.val.length + cert.val.length := by
              rw [hout6_val, List.length_append]
            omega
          have htake_out2 : out6.val.take 28359 = out2.val := by
            have h65 : out6.val.take 55431 = out5.val := by
              rw [hout6_val, show 55431 = out5.val.length by omega, List.take_left]
            have h54 : out5.val.take 47303 = out4.val := by
              rw [show 47303 = out4.val.length by omega]; exact hout5_take
            have h43 : out4.val.take 37831 = out3.val := by
              rw [show 37831 = out3.val.length by omega]; exact hout4_take
            have h32 : out3.val.take 28359 = out2.val := by
              rw [show 28359 = out2.val.length by omega]; exact hout3_take
            calc
              out6.val.take 28359
                = (out6.val.take 55431).take 28359 := by rw [List.take_take, Nat.min_eq_left (by omega)]
              _ = (out5.val.take 47303).take 28359 := by rw [h65, List.take_take, Nat.min_eq_left (by omega)]
              _ = (out4.val.take 37831).take 28359 := by rw [h54, List.take_take, Nat.min_eq_left (by omega)]
              _ = out3.val.take 28359 := by rw [h43]
              _ = out2.val := h32
          refine ⟨by omega, hlen_packed, ?_, ?_, ?_, hcert_len⟩
          · calc
              out6.val.take 8
                = (out6.val.take 28359).take 8 := by rw [List.take_take, Nat.min_eq_left (by omega)]
              _ = out2.val.take 8 := by rw [htake_out2]
              _ = verifier.candidate.one_tx.format.MAGIC.val := hout2_take8'
          · simp only [List.slice]
            rw [← List.drop_take, htake_out2, hout2_drop8, hout1_val, List.drop_take]
          · rw [hout6_val, show 55431 = out5.val.length by omega, List.drop_left]

/-! ## 3. Parse-Side Equality Across `[8 .. 28359)` -/

theorem loop_step_1 {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a = (f a >>= fun cf => match cf with
      | ControlFlow.cont a' => loop f a'
      | ControlFlow.done b => ok b) := by
  rw [loop]; rfl

theorem canonical_scan_loop_eq_of_slice8
    (s1 s2 : Slice U8)
    (hl1 : 28359 ≤ s1.val.length) (hl2 : 28359 ≤ s2.val.length)
    (heq : s1.val.slice 8 28359 = s2.val.slice 8 28359) :
    ∀ (rem : Nat) (k : Usize), k.val + rem = 22 →
      verifier.candidate.canonical_scan_loop { start := k, «end» := 22#usize } s1 =
      verifier.candidate.canonical_scan_loop { start := k, «end» := 22#usize } s2 := by
  obtain ⟨_, _, _, _, _, _, ⟨offOp, hop, hopv⟩, _⟩ := compact_all_offsets_exact platformWord_holds
  obtain ⟨opLen, hopLen, hopLenv⟩ := compact_opening_val platformWord_holds
  have h22 : (22#usize : Usize).val = 22 := by decide
  intro rem
  induction rem with
  | zero =>
    intro k hk
    have hge : (22#usize : Usize).val ≤ k.val := by omega
    unfold verifier.candidate.canonical_scan_loop
    rw [loop_step_1, loop_step_1]
    have hbody1 :
        verifier.candidate.canonical_scan_loop.body s1 { start := k, «end» := 22#usize } =
        ok (ControlFlow.done (core.result.Result.Ok ())) := by
      unfold verifier.candidate.canonical_scan_loop.body
      rw [pv_range_next_ge k 22#usize hge]
      simp only [bind_tc_eq, bind_ok]; rfl
    have hbody2 :
        verifier.candidate.canonical_scan_loop.body s2 { start := k, «end» := 22#usize } =
        ok (ControlFlow.done (core.result.Result.Ok ())) := by
      unfold verifier.candidate.canonical_scan_loop.body
      rw [pv_range_next_ge k 22#usize hge]
      simp only [bind_tc_eq, bind_ok]; rfl
    rw [hbody1, hbody2]
    simp only [bind_tc_eq, bind_ok]
  | succ m ih =>
    intro k hk
    obtain ⟨k', hk'v, hnext⟩ := pv_range_next_lt platformWord_holds k 22#usize (by omega) (by omega)
    unfold verifier.candidate.canonical_scan_loop
    rw [loop_step_1, loop_step_1]
    have hbody1 :
        verifier.candidate.canonical_scan_loop.body s1 { start := k, «end» := 22#usize } =
        (do
          let s ← verifier.candidate.opening s1 k
          let r ← verifier.candidate.scan_opening s
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (ControlFlow.cont { start := k', «end» := 22#usize })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
                (core.convert.FromSame verifier.Error) residual
            ok (ControlFlow.done r1)) := by
      unfold verifier.candidate.canonical_scan_loop.body
      rw [hnext]
      simp only [bind_tc_eq, bind_ok]; rfl
    have hbody2 :
        verifier.candidate.canonical_scan_loop.body s2 { start := k, «end» := 22#usize } =
        (do
          let s ← verifier.candidate.opening s2 k
          let r ← verifier.candidate.scan_opening s
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (ControlFlow.cont { start := k', «end» := 22#usize })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
                (core.convert.FromSame verifier.Error) residual
            ok (ControlFlow.done r1)) := by
      unfold verifier.candidate.canonical_scan_loop.body
      rw [hnext]
      simp only [bind_tc_eq, bind_ok]; rfl
    have hop_eq : verifier.candidate.opening s1 k = verifier.candidate.opening s2 k := by
      unfold verifier.candidate.opening
      rw [hopLen, hop]
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
      have hmul : (Std.Usize.wrapping_mul k opLen).val = k.val * 832 := by
        rw [PlatformWord.usize_wrapping_mul_val k opLen (by rw [hopLenv]; omega), hopLenv]
      have hat : (Std.Usize.wrapping_add offOp (Std.Usize.wrapping_mul k opLen)).val =
          10055 + k.val * 832 := by
        rw [pv_usize_wrapping_add_val platformWord_holds _ _ (by omega), hopv, hmul]
      have hend : (Std.Usize.wrapping_add (Std.Usize.wrapping_add offOp (Std.Usize.wrapping_mul k opLen)) opLen).val =
          10055 + k.val * 832 + 832 := by
        rw [pv_usize_wrapping_add_val platformWord_holds _ _ (by omega), hat, hopLenv]
      exact slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) _ _
        (by omega) (by omega) (by omega) hl1 hl2 heq
    rw [hbody1, hbody2, hop_eq]
    simp only [bind_tc_eq, std_bind_assoc]
    congr 1; funext s; congr 1; funext r; congr 1; funext cf
    cases cf with
    | Break residual =>
      simp only [bind_tc_eq, std_bind_assoc, bind_ok]
    | Continue _ =>
      simp only [bind_tc_eq, bind_ok]
      exact ih k' (by omega)

theorem canonical_scan_eq_of_slice8
    (s1 s2 : Slice U8)
    (hl1 : 28359 ≤ s1.val.length) (hl2 : 28359 ≤ s2.val.length)
    (heq : s1.val.slice 8 28359 = s2.val.slice 8 28359) :
    verifier.candidate.canonical_scan s1 = verifier.candidate.canonical_scan s2 := by
  obtain ⟨⟨y1, hy1, hy1v⟩, ⟨inact, hinact, hinactv⟩, ⟨r0, hr0, hr0v⟩,
    ⟨fr, hfr, hfrv⟩, ⟨r1, hr1, hr1v⟩, ⟨fin, hfin, hfinv⟩, ⟨op, hop, hopv⟩, _⟩ :=
    compact_all_offsets_exact platformWord_holds
  have h32 : (32#usize : Usize).val = 32 := by decide
  have hi2 : (Std.Usize.wrapping_add inact 32#usize).val = 7527 := by
    rw [pv_usize_wrapping_add_val platformWord_holds _ _ (by omega), hinactv, h32]
  have hs_y1 := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) y1 inact
    (by omega) (by omega) (by omega) hl1 hl2 heq
  have hs_inact := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) inact
    (Std.Usize.wrapping_add inact 32#usize) (by omega) (by omega) (by omega) hl1 hl2 heq
  have hs_r0 := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) r0 fr
    (by omega) (by omega) (by omega) hl1 hl2 heq
  have hs_r1 := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) r1 op
    (by omega) (by omega) (by omega) hl1 hl2 heq
  have hloop := canonical_scan_loop_eq_of_slice8 s1 s2 hl1 hl2 heq 22 0#usize (by simp)
  unfold verifier.candidate.canonical_scan
  rw [hy1, hinact]
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
  rw [hs_y1]
  congr 1; funext s; congr 1; funext r; congr 1; funext cf; cases cf with
  | Break _ => rfl
  | Continue _ =>
    dsimp only
    rw [hs_inact]
    congr 1; funext s1'; congr 1; funext r1'; congr 1; funext cf1; cases cf1 with
    | Break _ => rfl
    | Continue _ =>
      dsimp only
      rw [hr0, hfr]
      simp only [bind_tc_eq, bind_ok]
      rw [hs_r0]
      congr 1; funext s2'; congr 1; funext r2'; congr 1; funext cf2; cases cf2 with
      | Break _ => rfl
      | Continue _ =>
        dsimp only
        rw [hr1, hop]
        simp only [bind_tc_eq, bind_ok]
        rw [hs_r1]
        congr 1; funext s3'; congr 1; funext r3'; congr 1; funext cf3; cases cf3 with
        | Break _ => rfl
        | Continue _ => exact hloop

theorem wide_view_eq_of_slice8
    (s1 s2 sem y1 : Slice U8)
    (hl1 : 28359 ≤ s1.val.length) (hl2 : 28359 ≤ s2.val.length)
    (heq : s1.val.slice 8 28359 = s2.val.slice 8 28359) :
    verifier.candidate.wide_view s1 sem y1 = verifier.candidate.wide_view s2 sem y1 := by
  obtain ⟨_, ⟨inact, hinact, hinactv⟩, ⟨r0, hr0, hr0v⟩,
    ⟨fr, hfr, hfrv⟩, ⟨r1, hr1, hr1v⟩, ⟨fin, hfin, hfinv⟩, ⟨op, hop, hopv⟩, _⟩ :=
    compact_all_offsets_exact platformWord_holds
  have h_in := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) inact r0 (by omega) (by omega) (by omega) hl1 hl2 heq
  have h_r0 := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) r0 fr (by omega) (by omega) (by omega) hl1 hl2 heq
  have h_fr := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) fr r1 (by omega) (by omega) (by omega) hl1 hl2 heq
  have h_r1 := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) r1 fin (by omega) (by omega) (by omega) hl1 hl2 heq
  have h_fn := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) fin op (by omega) (by omega) (by omega) hl1 hl2 heq
  unfold verifier.candidate.wide_view
  rw [hinact, hr0]; simp only [bind_tc_eq, bind_ok]
  rw [h_in]
  congr 1; funext s; congr 1; funext o; cases o with
  | none => rfl
  | some v =>
    rw [hfr]; simp only [bind_tc_eq, bind_ok]; rw [h_r0]
    congr 1; funext s1'; rw [hr1]; simp only [bind_tc_eq, bind_ok]; rw [h_fr]
    congr 1; funext s2'; congr 1; funext r; congr 1; funext a
    rw [hfin]; simp only [bind_tc_eq, bind_ok]; rw [h_r1]
    congr 1; funext s3'; rw [hop]; simp only [bind_tc_eq, bind_ok]; rw [h_fn]

theorem relation_view_eq_of_slice8
    (s1 s2 : Slice U8)
    (hl1 : 28359 ≤ s1.val.length) (hl2 : 28359 ≤ s2.val.length)
    (heq : s1.val.slice 8 28359 = s2.val.slice 8 28359) :
    verifier.candidate.one_tx.relation_view s1 = verifier.candidate.one_tx.relation_view s2 := by
  obtain ⟨_, ⟨inact, hinact, hinactv⟩, ⟨r0, hr0, hr0v⟩,
    ⟨fr, hfr, hfrv⟩, ⟨r1, hr1, hr1v⟩, ⟨fin, hfin, hfinv⟩, ⟨op, hop, hopv⟩, _⟩ :=
    compact_all_offsets_exact platformWord_holds
  have h_in := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) inact r0 (by omega) (by omega) (by omega) hl1 hl2 heq
  have h_r0 := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) r0 fr (by omega) (by omega) (by omega) hl1 hl2 heq
  have h_r1 := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) r1 fin (by omega) (by omega) (by omega) hl1 hl2 heq
  have h_fn := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) fin op (by omega) (by omega) (by omega) hl1 hl2 heq
  unfold verifier.candidate.one_tx.relation_view
  rw [hinact, hr0]; simp only [bind_tc_eq, bind_ok]
  rw [h_in]
  congr 1; funext s; congr 1; funext o; cases o with
  | none => rfl
  | some v =>
    rw [hfr]; simp only [bind_tc_eq, bind_ok]; rw [h_r0]
    congr 1; funext s1'; rw [hr1, hfin]; simp only [bind_tc_eq, bind_ok]; rw [h_r1]
    congr 1; funext s2'; rw [hop]; simp only [bind_tc_eq, bind_ok]; rw [h_fn]

theorem openings_slice_eq_of_slice8
    (s1 s2 : Slice U8) (offOp offNodes : Usize)
    (hop : compact.OFF_OPENINGS = ok offOp) (hNodes : compact.OFF_NODES = ok offNodes)
    (hl1 : 28359 ≤ s1.val.length) (hl2 : 28359 ≤ s2.val.length)
    (heq : s1.val.slice 8 28359 = s2.val.slice 8 28359) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s1
      { start := offOp, «end» := offNodes } =
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s2
      { start := offOp, «end» := offNodes } := by
  obtain ⟨_, _, _, _, _, _, ⟨op', hop', hop'v⟩, ⟨n', hn', hn'v⟩⟩ :=
    compact_all_offsets_exact platformWord_holds
  rw [hop] at hop'; have := res_ok_inj hop'; subst this
  rw [hNodes] at hn'; have := res_ok_inj hn'; subst this
  exact slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359) offOp offNodes
    (by omega) (by omega) (by omega) hl1 hl2 heq

/-- Pure (oracle-free) parsing prefix of `verifier.candidate.one_tx.prepare_packed`:
expands `semantic` and `y1` from `proof[16..7495)` and constructs `wide_view` from
`proof[7495..10055)`. -/
def preparePackedParse (proof : Slice U8) :
    Result (core.result.Result verifier.View verifier.Error) := do
  let i ← compact.LOGICAL_SEMANTIC
  let i1 ← compact.LOGICAL_Y1
  let i2 ← Aeneas.Std.lift (Std.Usize.wrapping_add i i1)
  let r ← aspis_core.r0.heap.filled core.marker.CopyU8 i2 0#u8
  let r1 ←
    core.result.Result.map_err
      (verifier.candidate.one_tx.prepare_packed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
        Asm.oracleDigest) r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, deref_mut_back) ← Aeneas.Std.lift (alloc.vec.Vec.deref_mut val)
    let ((semantic, y1), split_at_mut_back) ← core.slice.Slice.split_at_mut s i
    let i3 ← compact.OFF_Y1
    let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      proof { start := compact.OFF_SEMANTIC, «end» := i3 }
    let (r2, semantic1) ← compact.expand_semantic s1 semantic
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i4 ← compact.OFF_INACTIVE
      let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proof { start := i3, «end» := i4 }
      let (r3, y11) ← compact.expand_values s2 y1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s3 := split_at_mut_back (semantic1, y11)
        let val1 := deref_mut_back s3
        let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          val1 { «end» := i }
        let s5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
          val1 { start := i }
        verifier.candidate.wide_view proof s4 s5
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          verifier.View verifier.Error.Insts.CoreConvertFromCodecError residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        verifier.View verifier.Error.Insts.CoreConvertFromCodecError residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      verifier.View (core.convert.FromSame verifier.Error) residual

/-- Oracle-dependent continuation of `prepare_packed` after parsing `v : verifier.View`.
Depends ONLY on `(pub, v, hook, g, H)` — completely independent of the outer proof byte layout. -/
def preparePackedFromView
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (H : Hash) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    Result ((core.result.Result verifier.Prepared verifier.Error) ×
      Array aspis_core.field.wide_exact.WideExact 29#usize) := do
  let r5 ← r1_semantic.verify_unobserved Asm.oracleDigest pub v.semantic H
  let r6 ←
    core.result.Result.map_err
      (verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
        Asm.oracleDigest) r5 ()
  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
  match cf4 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    verifier.candidate.one_tx.Hook.note hook verifier.Phase.Semantic
    verifier.Prepared.new Asm.oracleDigest val2 v H g
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r7 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        verifier.Prepared (core.convert.FromSame verifier.Error) residual
    ok (r7, g)

private theorem bind_pair_congr {α β γ : Type}
    (m : Result (α × β)) (f g : α → β → Result γ)
    (h : ∀ a b, f a b = g a b) :
    ((do let (a, b) ← m; f a b) : Result γ) = ((do let (a, b) ← m; g a b) : Result γ) := by
  congr 1; funext ⟨a, b⟩; exact h a b

private theorem bind_nested_pair_congr {α β δ γ : Type}
    (m : Result ((α × β) × δ)) (f g : α → β → δ → Result γ)
    (h : ∀ a b d, f a b d = g a b d) :
    ((do let ((a, b), d) ← m; f a b d) : Result γ) =
    ((do let ((a, b), d) ← m; g a b d) : Result γ) := by
  congr 1; funext ⟨⟨a, b⟩, d⟩; exact h a b d

private theorem bind_congr_assoc {α γ δ : Type}
    (m : Result α) (f : α → Result δ) (g : α → Result γ) (k : γ → Result δ)
    (h : ∀ a, f a = Std.bind (g a) k) :
    ((do let a ← m; f a) : Result δ) =
    Std.bind ((do let a ← m; g a) : Result γ) k := by
  simp only [bind_tc_eq, std_bind_assoc]
  congr 1; funext a; exact h a

private theorem bind_pair_congr_assoc {α β γ δ : Type}
    (m : Result (α × β)) (f : α → β → Result δ) (g : α → β → Result γ) (k : γ → Result δ)
    (h : ∀ a b, f a b = Std.bind (g a b) k) :
    ((do let (a, b) ← m; f a b) : Result δ) =
    Std.bind ((do let (a, b) ← m; g a b) : Result γ) k := by
  simp only [bind_tc_eq, std_bind_assoc]
  congr 1; funext ⟨a, b⟩; exact h a b

private theorem bind_nested_pair_congr_assoc {α β δ1 γ δ : Type}
    (m : Result ((α × β) × δ1)) (f : α → β → δ1 → Result δ) (g : α → β → δ1 → Result γ) (k : γ → Result δ)
    (h : ∀ a b d, f a b d = Std.bind (g a b d) k) :
    ((do let ((a, b), d) ← m; f a b d) : Result δ) =
    Std.bind ((do let ((a, b), d) ← m; g a b d) : Result γ) k := by
  simp only [bind_tc_eq, std_bind_assoc]
  congr 1; funext ⟨⟨a, b⟩, d⟩; exact h a b d

theorem prepare_packed_eq_parse_bind
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (H : Hash) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.candidate.one_tx.prepare_packed Asm.oracleDigest pub proof H hook g =
    (do
      let rv ← preparePackedParse proof
      match rv with
      | core.result.Result.Ok v => preparePackedFromView pub v H hook g
      | core.result.Result.Err e => ok (core.result.Result.Err e, g)) := by
  unfold verifier.candidate.one_tx.prepare_packed preparePackedParse preparePackedFromView
  simp only [bind_tc_eq, std_bind_assoc]
  congr 1; funext i
  congr 1; funext i1
  congr 1; funext i2
  congr 1; funext r
  congr 1; funext r1
  congr 1; funext cf
  cases cf with
  | Break residual =>
    cases residual with
    | Ok inv => cases inv
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_tc_eq, bind_ok]
  | Continue val =>
    dsimp only
    apply bind_pair_congr_assoc; intro s deref_mut_back
    apply bind_nested_pair_congr_assoc; intro semantic y1 split_at_mut_back
    apply bind_congr_assoc; intro i3
    apply bind_congr_assoc; intro s1
    apply bind_pair_congr_assoc; intro r2 semantic1
    apply bind_congr_assoc; intro cf1
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok inv => cases inv
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          verifier.Error.Insts.CoreConvertFromCodecError,
          verifier.Error.Insts.CoreConvertFromCodecError.from, bind_tc_eq, bind_ok]
    | Continue _ =>
      dsimp only
      apply bind_congr_assoc; intro i4
      apply bind_congr_assoc; intro s2
      apply bind_pair_congr_assoc; intro r3 y11
      apply bind_congr_assoc; intro cf2
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok inv => cases inv
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            verifier.Error.Insts.CoreConvertFromCodecError,
            verifier.Error.Insts.CoreConvertFromCodecError.from, bind_tc_eq, bind_ok]
      | Continue _ =>
        dsimp only
        apply bind_congr_assoc; intro s4
        apply bind_congr_assoc; intro s5
        congr 1; funext r4
        cases r4 with
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
          congr 1; funext r5; congr 1; funext r6; congr 1; funext cf4
          cases cf4 <;> rfl
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            bind_tc_eq, bind_ok]

theorem preparePackedParse_eq_of_slice8
    (s1 s2 : Slice U8)
    (hl1 : 28359 ≤ s1.val.length) (hl2 : 28359 ≤ s2.val.length)
    (heq : s1.val.slice 8 28359 = s2.val.slice 8 28359) :
    preparePackedParse s1 = preparePackedParse s2 := by
  obtain ⟨⟨y1, hy1, hy1v⟩, ⟨inact, hinact, hinactv⟩, _, _, _, _, _, _⟩ :=
    compact_all_offsets_exact platformWord_holds
  have hsem := compact_off_semantic_val
  have hs_sem := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359)
    compact.OFF_SEMANTIC y1 (by omega) (by omega) (by omega) hl1 hl2 heq
  have hs_y1 := slice_index_range_eq_of_slice_eq s1 s2 (lo := 8) (hi := 28359)
    y1 inact (by omega) (by omega) (by omega) hl1 hl2 heq
  unfold preparePackedParse
  congr 1; funext i
  congr 1; funext i1
  congr 1; funext i2
  congr 1; funext r
  congr 1; funext r1
  congr 1; funext cf
  cases cf with
  | Break _ => rfl
  | Continue val =>
    dsimp only
    apply bind_pair_congr; intro s deref_mut_back
    apply bind_nested_pair_congr; intro semantic y1s split_at_mut_back
    rw [hy1]; simp only [bind_tc_eq, bind_ok]
    rw [hs_sem]
    congr 1; funext s1'
    apply bind_pair_congr; intro r2 semantic1
    congr 1; funext cf1
    cases cf1 with
    | Break _ => rfl
    | Continue _ =>
      dsimp only
      rw [hinact]; simp only [bind_tc_eq, bind_ok]
      rw [hs_y1]
      congr 1; funext s2'
      apply bind_pair_congr; intro r3 y11
      congr 1; funext cf2
      cases cf2 with
      | Break _ => rfl
      | Continue _ =>
        dsimp only
        congr 1; funext s4
        congr 1; funext s5
        exact wide_view_eq_of_slice8 s1 s2 s4 s5 hl1 hl2 heq

/-- Prefix facts for `parse_packed_shape (Vec.deref packed)` when `parse_shape proof = ok (Ok S2)`
and `pack_nodes proof queries cert = ok (Ok packed)`. -/
theorem parse_packed_shape_reduces_to_magic_ne
    (proof cert : Slice U8) (queries : Array U32 22#usize) (packed : alloc.vec.Vec U8)
    (hps : verifier.candidate.parse_shape proof = ok (core.result.Result.Ok transport.Variant.S2))
    (hpack : verifier.candidate.one_tx.pack_nodes proof queries cert = ok (core.result.Result.Ok packed)) :
    verifier.candidate.one_tx.parse_packed_shape (alloc.vec.Vec.deref packed) =
    (do
      let b ←
        core.cmp.impls.PartialEqShared.ne
          (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
          (Array.to_slice verifier.candidate.one_tx.format.MAGIC)
          (Array.to_slice verifier.candidate.one_tx.format.MAGIC)
      if b then ok (core.result.Result.Err verifier.Error.Parse)
      else ok (core.result.Result.Ok ())) := by
  obtain ⟨hplen, hp_len, hp_take8, hp_slice8, _, _⟩ :=
    pack_nodes_layout proof queries cert packed hpack
  obtain ⟨_, _, _, _, ⟨pb, hpb, hpbv⟩⟩ := one_tx_format_offsets_exact platformWord_holds
  have h8u : (8#usize : Usize).val = 8 := by decide
  have h9u : (9#usize : Usize).val = 9 := by decide
  have h16u : (16#usize : Usize).val = 16 := by decide
  unfold verifier.candidate.parse_shape at hps
  obtain ⟨cpb, _, hps1⟩ := res_bind_eq_ok hps
  split at hps1
  · cases res_ok_inj hps1
  · obtain ⟨sm, _, hps2⟩ := res_bind_eq_ok hps1
    obtain ⟨sm1, _, hps2'⟩ := res_bind_eq_ok hps2
    obtain ⟨bm, _, hps3⟩ := res_bind_eq_ok hps2'
    split at hps3
    · cases res_ok_inj hps3
    · obtain ⟨b8, hb8, hps4⟩ := res_bind_eq_ok hps3
      obtain ⟨tagS2, htagS2, hps5⟩ := res_bind_eq_ok hps4
      split at hps5
      · cases res_ok_inj hps5
      · rename_i hb8_eq
        obtain ⟨s9_16, hs9_16, hps6⟩ := res_bind_eq_ok hps5
        obtain ⟨s3, hs3, hps6'⟩ := res_bind_eq_ok hps6
        obtain ⟨b9_16, hb9_16, hps7⟩ := res_bind_eq_ok hps6'
        split at hps7
        · cases res_ok_inj hps7
        · rename_i hb9_16_false
          unfold verifier.candidate.one_tx.parse_packed_shape
          rw [hpb]
          simp only [bind_tc_eq, bind_ok]
          have hlen_eq : Slice.len (alloc.vec.Vec.deref packed) = pb := by
            apply UScalar.eq_of_val_eq
            simp [Slice.len, alloc.vec.Vec.deref, hp_len, hpbv]
          simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have h08_packed :
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
                (alloc.vec.Vec.deref packed) { «end» := 8#usize } =
              ok (Array.to_slice verifier.candidate.one_tx.format.MAGIC) := by
            have hcond : (8#usize : Usize).val ≤ (alloc.vec.Vec.deref packed).length := by
              simp [alloc.vec.Vec.deref, Slice.length, hp_len, h8u]
            simp only [core.slice.index.Slice.index,
              core.slice.index.SliceIndexRangeToUsizeSlice.index, hcond, ↓reduceIte]
            congr 1
            rw [Slice.eq_iff]
            simp [List.slice, alloc.vec.Vec.deref, Array.to_slice, h8u, hp_take8]
          rw [h08_packed]
          simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok]
          congr 1; funext b
          cases b with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hpl_deref : 28359 ≤ (alloc.vec.Vec.deref packed).val.length := by
              simp [alloc.vec.Vec.deref, hp_len]
            have hp_slice8' :
                (alloc.vec.Vec.deref packed).val.slice 8 28359 = proof.val.slice 8 28359 := by
              simpa [alloc.vec.Vec.deref] using hp_slice8
            have hb8_packed : Slice.index_usize (alloc.vec.Vec.deref packed) 8#usize = ok b8 := by
              rw [slice_index_usize_eq_of_slice_eq (alloc.vec.Vec.deref packed) proof
                (lo := 8) (hi := 28359) 8#usize (by omega) (by omega) hpl_deref hplen hp_slice8']
              exact hb8
            have hs9_16_packed :
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
                  (alloc.vec.Vec.deref packed) { start := 9#usize, «end» := 16#usize } = ok s9_16 := by
              rw [slice_index_range_eq_of_slice_eq (alloc.vec.Vec.deref packed) proof
                (lo := 8) (hi := 28359) 9#usize 16#usize
                (by omega) (by omega) (by omega) hpl_deref hplen hp_slice8']
              exact hs9_16
            rw [hb8_packed, htagS2]
            simp only [bind_tc_eq, bind_ok, hb8_eq, ↓reduceIte]
            rw [hs9_16_packed]
            simp only [bind_tc_eq, bind_ok]
            rw [hs3]
            simp only [bind_tc_eq, bind_ok]
            rw [hb9_16]
            simp only [bind_tc_eq, bind_ok, hb9_16_false, ↓reduceIte]
            rfl

/-! ## 4. Canonicality of `final_sumcheck_rounds` Inner Accumulator `s0` -/

theorem final_sumcheck_rounds_loop1_loop0_canonical
    (f u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (e : Usize)
    (he : e.val < 10000) :
    ∀ (rem : Nat) (k : Usize) (s0 s1 s2 s0' s1' s2' : aspis_core.field.wide_exact.WideExact),
      k.val + rem = e.val →
      WideExactCanonical s0 →
      verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
        { start := k, «end» := e } f u s0 s1 s2 = ok (s0', s1', s2') →
      WideExactCanonical s0' := by
  intro rem
  induction rem with
  | zero =>
    intro k s0 s1 s2 s0' s1' s2' hk hs0 hrun
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0 at hrun
    rw [loop_step_4] at hrun
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hrun
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0.body at hbody
    rw [pv_range_next_ge k e (by omega)] at hbody
    simp only [bind_tc_eq, bind_ok] at hbody
    have hcf : cf = ControlFlow.done (s0, s1, s2) := (res_ok_inj hbody).symm
    subst hcf
    have hp := res_ok_inj hcont
    rcases Prod.mk.inj hp with ⟨rfl, _⟩
    exact hs0
  | succ m ih =>
    intro k s0 s1 s2 s0' s1' s2' hk hs0 hrun
    obtain ⟨k', hk'v, hnext⟩ := pv_range_next_lt platformWord_holds k e (by omega) (by omega)
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0 at hrun
    rw [loop_step_4] at hrun
    obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hrun
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0.body at hbody
    rw [hnext] at hbody
    simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hbody
    obtain ⟨we, _, h1⟩ := res_bind_eq_ok hbody
    obtain ⟨we1, _, h2⟩ := res_bind_eq_ok h1
    obtain ⟨we2, hmul, h3⟩ := res_bind_eq_ok h2
    obtain ⟨s01, hadd, h4⟩ := res_bind_eq_ok h3
    obtain ⟨we3, _, h5⟩ := res_bind_eq_ok h4
    obtain ⟨we4, _, h6⟩ := res_bind_eq_ok h5
    obtain ⟨we5, _, h7⟩ := res_bind_eq_ok h6
    obtain ⟨s11, _, h8⟩ := res_bind_eq_ok h7
    obtain ⟨we6, _, h9⟩ := res_bind_eq_ok h8
    obtain ⟨we7, _, h10⟩ := res_bind_eq_ok h9
    obtain ⟨we8, _, h11⟩ := res_bind_eq_ok h10
    obtain ⟨we9, _, h12⟩ := res_bind_eq_ok h11
    obtain ⟨we10, _, h13⟩ := res_bind_eq_ok h12
    obtain ⟨we11, _, h14⟩ := res_bind_eq_ok h13
    obtain ⟨we12, _, h15⟩ := res_bind_eq_ok h14
    obtain ⟨we13, _, h16⟩ := res_bind_eq_ok h15
    obtain ⟨we14, _, h17⟩ := res_bind_eq_ok h16
    obtain ⟨we15, _, h18⟩ := res_bind_eq_ok h17
    obtain ⟨we16, _, h19⟩ := res_bind_eq_ok h18
    obtain ⟨s21, _, h20⟩ := res_bind_eq_ok h19
    have hcf := (res_ok_inj h20).symm; subst hcf
    have hs01 : WideExactCanonical s01 :=
      wideExact_add_canonical hs0 (wideExact_mul_canonical we we1 hmul) hadd
    exact ih k' s01 s11 s21 s0' s1' s2' (by omega) hs01 hcont

end PTOP.R2L.Fix32Core
end
