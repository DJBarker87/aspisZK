import R2LInhab2Nullifier
import R2LInhab2Parts

noncomputable section
namespace PTOP.R2L.Inhab2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace pair_forest_copy_builder
open PTOP.R2L.Inhab
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ### Clean pinned input-matching bundles (ZERO assumed sub-call returns)

Every sub-call (`CopyRecords.new`, `CopyRecords.input_leaf`, `CopyRecords.path_digest`,
`CopyRecords.nullifier`, `CopyRecords.recipient`, `CopyRecords.change`,
`CopyRecords.output_pair`, `CopyRecords.append_root`, `format.pool_v1_nullifier`,
`pair_trace.pair_empty_roots`, `pair_forest_trace.lane_root`,
`reconstruct_nonfull_root`, `parts`, and `rust_writer_chain`) has been proved total
from input canonicity in `R2LInhab2Records`, `R2LInhab2Nullifier`, and `R2LInhab2Parts`.
Only equalities between free public/witness/snapshot fields and the computed values
(plus, for private transfer only, `p.change_commitment[7]! ≠ M31.ZERO`) remain. -/

structure WithdrawalInputsMatch
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1)
    (s : Snapshot) : Prop where
  input_leaf_matches : ∀ records d,
    CopyRecords.new w.input p.amount none w.change s p.asset_id = ok records →
    CopyRecords.input_leaf records = ok d →
    (if w.input.pair.selected_second then w.input.pair.pair_leaf.second_commitment
     else w.input.pair.pair_leaf.first_commitment) = d
  nullifier_matches : ∀ nf,
    format.pool_v1_nullifier w.input.pair.nullifier_key w.input.pair.salt = ok nf →
    p.nullifier = nf
  change_matches : ∀ records d,
    CopyRecords.new w.input p.amount none w.change s p.asset_id = ok records →
    CopyRecords.change records = ok d →
    p.change_commitment = d
  anchor_matches : ∀ records d,
    CopyRecords.new w.input p.amount none w.change s p.asset_id = ok records →
    CopyRecords.path_digest records 24#usize = ok d →
    p.anchor_root = d
  snap_next_zero : s.next_pair_index = 0#u64
  snap_seq_zero : s.sequence = 0#u64
  snap_empty_root : ∀ empty, pair_trace.pair_empty_roots = ok empty →
    s.current_root = empty[20]! ∧ ∀ l < 20, s.frontier[l]! = empty[l]!

structure TransferInputsMatch
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1)
    (s : Snapshot) : Prop where
  input_leaf_matches : ∀ records d,
    CopyRecords.new w.input w.recipient.value (some w.recipient) w.change s p.asset_id = ok records →
    CopyRecords.input_leaf records = ok d →
    (if w.input.pair.selected_second then w.input.pair.pair_leaf.second_commitment
     else w.input.pair.pair_leaf.first_commitment) = d
  nullifier_matches : ∀ nf,
    format.pool_v1_nullifier w.input.pair.nullifier_key w.input.pair.salt = ok nf →
    p.nullifier = nf
  recipient_matches : ∀ records d,
    CopyRecords.new w.input w.recipient.value (some w.recipient) w.change s p.asset_id = ok records →
    CopyRecords.recipient records = ok d →
    p.recipient_commitment = d
  change_matches : ∀ records d,
    CopyRecords.new w.input w.recipient.value (some w.recipient) w.change s p.asset_id = ok records →
    CopyRecords.change records = ok d →
    p.change_commitment = d
  change_sentinel_nonzero : p.change_commitment[7]! ≠ aspis_core.field.M31.ZERO
  anchor_matches : ∀ records d,
    CopyRecords.new w.input w.recipient.value (some w.recipient) w.change s p.asset_id = ok records →
    CopyRecords.path_digest records 24#usize = ok d →
    p.anchor_root = d
  snap_next_zero : s.next_pair_index = 0#u64
  snap_seq_zero : s.sequence = 0#u64
  snap_empty_root : ∀ empty, pair_trace.pair_empty_roots = ok empty →
    s.current_root = empty[20]! ∧ ∀ l < 20, s.frontier[l]! = empty[l]!

/-! ### Pinned end-to-end theorems (Items 1, 2, 3) -/

private theorem u32_lt_pM25_of_not_ge_valLimit (v : U32) (h : ¬ v ≥ 1073741824#u32) :
    v.val < I2.pM25 := by
  have hlt : v.val < 1073741824 := by
    by_contra hge
    have : 1073741824 ≤ v.val := by omega
    exact h ((UScalar.le_equiv _ _).mpr (by change (1073741824#u32).val ≤ v.val; exact this))
  have hp : I2.pM25 = 2147483647 := rfl
  omega

theorem withdrawal_compile_returns_pinned (std : StdRows2) (andW : I1.StdFeeAndThenWithdrawal22)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context) (s : Snapshot)
    (wf_outer : WithdrawalOuterWF p w ctx s)
    (hm : WithdrawalInputsMatch p w s) :
    ∃ compiled, I3.CompileReturn32 (.Withdrawal p) compiled := by
  obtain ⟨anchor, hlane, hanc_canon, houter_eq⟩ :=
    withdrawal_outer_eq_forest_pinned std.platform std.optEqU32 andW std.iterAll std.iterAny p w ctx s wf_outer
  have hcanon := wf_outer.canonical
  have hin_val_lt : w.input.pair.value.val < I2.pM25 :=
    u32_lt_pM25_of_not_ge_valLimit _ wf_outer.input_bound
  have hout_val_lt : p.amount.val < I2.pM25 :=
    u32_lt_pM25_of_not_ge_valLimit _ wf_outer.amount_bound
  have hchg_val_lt : w.change.value.val < I2.pM25 :=
    u32_lt_pM25_of_not_ge_valLimit _ wf_outer.change_bound
  have hnk_can : DigCanon w.input.pair.nullifier_key :=
    digCanon_of_digestTail _ hcanon.1
  have hsalt_can : DigCanon w.input.pair.salt :=
    digCanon_of_digestTail _ hcanon.2.1
  have hsibs_can : Compile.DigestsTail w.input.pair.membership.siblings 0 :=
    hcanon.2.2.2.2.2.2.2.2.2.2.1
  have hsuper_can : Compile.DigestsTail w.input.super_root_siblings 0 :=
    hcanon.2.2.2.2.2.2.2.2.2.2.2.1
  have hfront_can : Compile.DigestsTail s.frontier 0 :=
    hcanon.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨compiled, hforest⟩ := compile_forest_from_copies_withdrawal_ok
    std.platform std.rangeUsize (optBranchUnit_of_std std.optBranch)
    w.input p.amount w.change (withdrawalForestPublic p) anchor s rfl
    (fun records empty hrec hemp => by
      obtain ⟨empty', hemp', hempty_can⟩ := pair_empty_roots_ok std.platform
      have hemp_eq : empty = empty' := Result.ok_injective (hemp.symm.trans hemp')
      subst hemp_eq
      have hspec := copy_records_new_spec std.platform w.input p.amount none w.change s p.asset_id
        records empty hrec hemp hempty_can hcanon hin_val_lt hout_val_lt hchg_val_lt
      obtain ⟨d_in, hd_in, _⟩ := copy_records_input_leaf_ok std.platform std.arrayMap records hspec.canon
      have hd_in_eq := hm.input_leaf_matches records d_in hrec hd_in
      have hin_eq : CopyRecords.input_leaf records =
          ok (if w.input.pair.selected_second then w.input.pair.pair_leaf.second_commitment
              else w.input.pair.pair_leaf.first_commitment) := by rw [hd_in, hd_in_eq]
      obtain ⟨nf, hnf_copy, hnf_fn, _⟩ := copy_records_nullifier_eq_fn std.platform std.arrayMap
        std.sliceChunks w.input p.amount none w.change s p.asset_id records empty hspec hnk_can hsalt_can
      have hnf_eq := hm.nullifier_matches nf hnf_fn
      obtain ⟨d_chg, hd_chg, _⟩ := copy_records_change_ok std.platform std.arrayMap records hspec.canon
      have hchg_eq := hm.change_matches records d_chg hrec hd_chg
      obtain ⟨op, hop, hop_can⟩ := copy_records_output_pair_ok std.platform std.arrayMap records hspec.canon
      obtain ⟨d_anc, hd_anc, _⟩ := copy_records_path_digest_ok std.platform std.arrayMap records hspec.canon
        24#usize (by decide)
      have hanc_eq := hm.anchor_matches records d_anc hrec hd_anc
      have hsnap_emp := hm.snap_empty_root empty hemp
      exact {
        input_leaf_eq := hin_eq
        leaf_wf := wf_outer.leaf_wf
        path1_eq := fun ld hld =>
          path1_eq_leaf_digest std.platform std.arrayMap w.input p.amount none w.change s p.asset_id
            records empty hspec wf_outer.leaf_wf hin_eq ld hld
        path21_eq :=
          path21_eq_lane_root std.platform std.arrayMap w.input p.amount none w.change s p.asset_id
            records empty hspec wf_outer.leaf_wf hsibs_can hin_eq anchor hlane
        nullifier_copy_eq := by dsimp only [withdrawalForestPublic]; rw [hnf_copy, hnf_eq]
        nullifier_fn_eq := by dsimp only [withdrawalForestPublic]; rw [hnf_fn, hnf_eq]
        change_copy_eq := by dsimp only [withdrawalForestPublic]; rw [hd_chg, hchg_eq]
        change_canon := wf_outer.change_commit_canon
        recipient_copy_eq := fun _ h => nomatch h
        output_pair_ok := ⟨op, hop, hop_can⟩
        snap_seq_eq := by rw [hm.snap_seq_zero, hm.snap_next_zero]
        snap_not_full := by rw [hm.snap_next_zero]; decide
        snap_frontier_canon := hfront_can
        snap_frontier_empty := fun l hl _ => hsnap_emp.2 l hl
        snap_root0 := fun _ => hsnap_emp.1
        snap_root_nz := fun hnz => absurd hm.snap_next_zero hnz
        append_root_eq := fun op' next receipt hop' happ =>
          append_root_eq_append_one_zero std.platform std.arrayMap w.input p.amount none w.change
            s p.asset_id records empty hspec hm.snap_next_zero hempty_can op' hop' next receipt happ
        super_root_canon := hsuper_can
        path24_eq := by dsimp only [withdrawalForestPublic]; rw [hd_anc, hanc_eq]
        parts_ok := parts_ok_of_canon std.platform std.rangeIncl records.w records.p hspec.canon })
  exact ⟨compiled, w, ctx, s, houter_eq.trans hforest⟩

theorem transfer_compile_returns_pinned (std : StdRows2) (andT : I1.StdFeeAndThenTransfer22)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : Context) (s : Snapshot)
    (wf_outer : TransferOuterWF p w ctx s)
    (hm : TransferInputsMatch p w s) :
    ∃ compiled, I3.CompileReturn32 (.PrivateTransfer p) compiled := by
  obtain ⟨anchor, hlane, hanc_canon, houter_eq⟩ :=
    transfer_outer_eq_forest_pinned std.platform std.optEqU32 andT std.iterAll std.iterAny p w ctx s wf_outer
  have hcanon := wf_outer.canonical
  have hin_val_lt : w.input.pair.value.val < I2.pM25 :=
    u32_lt_pM25_of_not_ge_valLimit _ wf_outer.input_bound
  have hout_val_lt : w.recipient.value.val < I2.pM25 :=
    u32_lt_pM25_of_not_ge_valLimit _ wf_outer.recipient_bound
  have hchg_val_lt : w.change.value.val < I2.pM25 :=
    u32_lt_pM25_of_not_ge_valLimit _ wf_outer.change_bound
  have hnk_can : DigCanon w.input.pair.nullifier_key :=
    digCanon_of_digestTail _ hcanon.1
  have hsalt_can : DigCanon w.input.pair.salt :=
    digCanon_of_digestTail _ hcanon.2.1
  have hsibs_can : Compile.DigestsTail w.input.pair.membership.siblings 0 :=
    hcanon.2.2.2.2.2.2.2.2.2.2.1
  have hsuper_can : Compile.DigestsTail w.input.super_root_siblings 0 :=
    hcanon.2.2.2.2.2.2.2.2.2.2.2.1
  have hfront_can : Compile.DigestsTail s.frontier 0 :=
    hcanon.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨compiled, hforest⟩ := compile_forest_from_copies_transfer_ok
    std.platform std.rangeUsize (optBranchUnit_of_std std.optBranch)
    w.input w.recipient.value w.recipient w.change (transferForestPublic p) anchor s
    p.recipient_commitment rfl
    (fun records empty hrec hemp => by
      obtain ⟨empty', hemp', hempty_can⟩ := pair_empty_roots_ok std.platform
      have hemp_eq : empty = empty' := Result.ok_injective (hemp.symm.trans hemp')
      subst hemp_eq
      have hspec := copy_records_new_spec std.platform w.input w.recipient.value (some w.recipient)
        w.change s p.asset_id records empty hrec hemp hempty_can hcanon hin_val_lt hout_val_lt hchg_val_lt
      obtain ⟨d_in, hd_in, _⟩ := copy_records_input_leaf_ok std.platform std.arrayMap records hspec.canon
      have hd_in_eq := hm.input_leaf_matches records d_in hrec hd_in
      have hin_eq : CopyRecords.input_leaf records =
          ok (if w.input.pair.selected_second then w.input.pair.pair_leaf.second_commitment
              else w.input.pair.pair_leaf.first_commitment) := by rw [hd_in, hd_in_eq]
      obtain ⟨nf, hnf_copy, hnf_fn, _⟩ := copy_records_nullifier_eq_fn std.platform std.arrayMap
        std.sliceChunks w.input w.recipient.value (some w.recipient) w.change s p.asset_id
        records empty hspec hnk_can hsalt_can
      have hnf_eq := hm.nullifier_matches nf hnf_fn
      obtain ⟨d_rec, hd_rec, _⟩ := copy_records_recipient_ok std.platform std.arrayMap records hspec.canon
      have hrec_eq := hm.recipient_matches records d_rec hrec hd_rec
      obtain ⟨d_chg, hd_chg, _⟩ := copy_records_change_ok std.platform std.arrayMap records hspec.canon
      have hchg_eq := hm.change_matches records d_chg hrec hd_chg
      obtain ⟨op, hop, hop_can⟩ := copy_records_output_pair_ok std.platform std.arrayMap records hspec.canon
      obtain ⟨d_anc, hd_anc, _⟩ := copy_records_path_digest_ok std.platform std.arrayMap records hspec.canon
        24#usize (by decide)
      have hanc_eq := hm.anchor_matches records d_anc hrec hd_anc
      have hsnap_emp := hm.snap_empty_root empty hemp
      exact {
        input_leaf_eq := hin_eq
        leaf_wf := wf_outer.leaf_wf
        path1_eq := fun ld hld =>
          path1_eq_leaf_digest std.platform std.arrayMap w.input w.recipient.value (some w.recipient)
            w.change s p.asset_id records empty hspec wf_outer.leaf_wf hin_eq ld hld
        path21_eq :=
          path21_eq_lane_root std.platform std.arrayMap w.input w.recipient.value (some w.recipient)
            w.change s p.asset_id records empty hspec wf_outer.leaf_wf hsibs_can hin_eq anchor hlane
        nullifier_copy_eq := by dsimp only [transferForestPublic]; rw [hnf_copy, hnf_eq]
        nullifier_fn_eq := by dsimp only [transferForestPublic]; rw [hnf_fn, hnf_eq]
        change_copy_eq := by dsimp only [transferForestPublic]; rw [hd_chg, hchg_eq]
        change_canon := wf_outer.change_commit_canon
        recipient_copy_eq := fun expected hexp => by
          dsimp only [transferForestPublic] at hexp ⊢
          have he : expected = p.recipient_commitment := Option.some.inj hexp.symm
          subst he
          exact ⟨by rw [hd_rec, hrec_eq], wf_outer.recipient_commit_canon, hm.change_sentinel_nonzero⟩
        output_pair_ok := ⟨op, hop, hop_can⟩
        snap_seq_eq := by rw [hm.snap_seq_zero, hm.snap_next_zero]
        snap_not_full := by rw [hm.snap_next_zero]; decide
        snap_frontier_canon := hfront_can
        snap_frontier_empty := fun l hl _ => hsnap_emp.2 l hl
        snap_root0 := fun _ => hsnap_emp.1
        snap_root_nz := fun hnz => absurd hm.snap_next_zero hnz
        append_root_eq := fun op' next receipt hop' happ =>
          append_root_eq_append_one_zero std.platform std.arrayMap w.input w.recipient.value
            (some w.recipient) w.change s p.asset_id records empty hspec hm.snap_next_zero hempty_can
            op' hop' next receipt happ
        super_root_canon := hsuper_can
        path24_eq := by dsimp only [transferForestPublic]; rw [hd_anc, hanc_eq]
        parts_ok := parts_ok_of_canon std.platform std.rangeIncl records.w records.p hspec.canon })
  exact ⟨compiled, w, ctx, s, houter_eq.trans hforest⟩

/-! ### Symbolic exhibition of concrete inputs and self-vacuity proof (Items 4 & 5) -/

def zeroDigest : Digest := Array.repeat 8#usize aspis_core.field.M31.ZERO
def oneBytes32 : Array U8 32#usize := Array.repeat 32#usize 1#u8

private theorem zeroDigest_canon : DigCanon zeroDigest := by
  intro j hj
  unfold zeroDigest
  rw [array_repeat_get 8#usize aspis_core.field.M31.ZERO j hj]
  unfold aspis_core.field.M31.ZERO; decide

private theorem zeroDigest_tail : Compile.DigestTail zeroDigest 0 :=
  digestTail_of_digCanon zeroDigest zeroDigest_canon

private theorem oneBytes32_ne_zero : oneBytes32.val ≠ stmtZeroBinding.val := by
  intro h
  have h0 := congrArg (fun l : List U8 => l[0]!) h
  unfold oneBytes32 stmtZeroBinding at h0
  have h1 : (Array.repeat 32#usize 1#u8).val[0]! = 1#u8 := by
    rw [← Array.getElem!_Nat_eq, array_repeat_get 32#usize 1#u8 0 (by decide)]
  have h2 : (Array.repeat 32#usize 0#u8).val[0]! = 0#u8 := by
    rw [← Array.getElem!_Nat_eq, array_repeat_get 32#usize 0#u8 0 (by decide)]
  rw [h1, h2] at h0
  exact absurd h0 (by decide)

private theorem input_leaf_r_indep (w1 w2 : RW) (p1 p2 : RP)
    (hsk : w1.sk = w2.sk) (hiv : w1.input_value = w2.input_value)
    (hsalt : w1.salt = w2.salt) (hasset : p1.asset = p2.asset) :
    input_leaf_r w1 p1 = input_leaf_r w2 p2 := by
  have h3v : (3#usize).val = 3 := rfl
  unfold input_leaf_r note_digest_r sponge_pre
  rw [h3v]
  simp only [schunk, owner_d,
    show ¬ (1#usize = 0#usize) by decide, show ¬ (1#usize = 25#usize) by decide,
    show ¬ (2#usize = 0#usize) by decide, show ¬ (2#usize = 25#usize) by decide,
    show ¬ (2#usize = 1#usize) by decide,
    show ¬ (3#usize = 0#usize) by decide, show ¬ (3#usize = 25#usize) by decide,
    show ¬ (3#usize = 1#usize) by decide, show ¬ (3#usize = 2#usize) by decide,
    ↓reduceIte, hsk, hiv, hsalt, hasset]

private theorem change_dr_indep (w1 w2 : RW) (p1 p2 : RP)
    (hown : w1.change_owner = w2.change_owner) (hval : w1.change_value = w2.change_value)
    (hsalt : w1.change_salt = w2.change_salt) (hasset : p1.asset = p2.asset) :
    change_dr w1 p1 = change_dr w2 p2 := by
  have h32v : (32#usize).val = 32 := rfl
  unfold change_dr note_digest_r sponge_pre
  rw [h32v]
  simp only [schunk,
    show ¬ (30#usize = 0#usize) by decide, show ¬ (30#usize = 25#usize) by decide,
    show ¬ (30#usize = 1#usize) by decide, show ¬ (30#usize = 2#usize) by decide,
    show ¬ (30#usize = 3#usize) by decide, show ¬ (30#usize = 26#usize) by decide,
    show ¬ (30#usize = 27#usize) by decide, show ¬ (30#usize = 28#usize) by decide,
    show ¬ (30#usize = 29#usize) by decide,
    show ¬ (31#usize = 0#usize) by decide, show ¬ (31#usize = 25#usize) by decide,
    show ¬ (31#usize = 1#usize) by decide, show ¬ (31#usize = 2#usize) by decide,
    show ¬ (31#usize = 3#usize) by decide, show ¬ (31#usize = 26#usize) by decide,
    show ¬ (31#usize = 27#usize) by decide, show ¬ (31#usize = 28#usize) by decide,
    show ¬ (31#usize = 29#usize) by decide, show ¬ (31#usize = 30#usize) by decide,
    show ¬ (32#usize = 0#usize) by decide, show ¬ (32#usize = 25#usize) by decide,
    show ¬ (32#usize = 1#usize) by decide, show ¬ (32#usize = 2#usize) by decide,
    show ¬ (32#usize = 3#usize) by decide, show ¬ (32#usize = 26#usize) by decide,
    show ¬ (32#usize = 27#usize) by decide, show ¬ (32#usize = 28#usize) by decide,
    show ¬ (32#usize = 29#usize) by decide, show ¬ (32#usize = 30#usize) by decide,
    show ¬ (32#usize = 31#usize) by decide,
    ↓reduceIte, hown, hval, hsalt, hasset]

private theorem copy_records_new_change_fields
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : Snapshot) (asset : aspis_core.field.M31) (records : CopyRecords)
    (hrec : CopyRecords.new input out_value recipient change snapshot asset = ok records) :
    records.w.change_owner = change.owner_key ∧
    records.w.change_value = change.value ∧
    records.w.change_salt = change.salt ∧
    records.p.asset = asset := by
  unfold CopyRecords.new at hrec
  obtain ⟨⟨w', p'⟩, hre, hok⟩ := I1.bind_returns _ _ _ hrec
  have hrec_eq : records = { w := w', p := p' } := (Result.ok_injective hok).symm
  subst hrec_eq
  unfold pair_forest_copy_builder.records at hre
  obtain ⟨other, _, hre⟩ := I1.bind_returns _ _ _ hre
  obtain ⟨p1, _, hre⟩ := I1.bind_returns _ _ _ hre
  obtain ⟨empty, _, hre⟩ := I1.bind_returns _ _ _ hre
  simp only [raw_ok, bind_ok] at hre
  obtain ⟨o0, _, hre⟩ := I1.bind_returns _ _ _ hre
  obtain ⟨o1, _, hre⟩ := I1.bind_returns _ _ _ hre
  simp only [lift, bind_ok] at hre
  obtain ⟨a9, _, hre⟩ := I1.bind_returns _ _ _ hre
  obtain ⟨a10, _, hre⟩ := I1.bind_returns _ _ _ hre
  obtain ⟨a10_1, _, hre⟩ := I1.bind_returns _ _ _ hre
  have hwp := Result.ok_injective hre
  cases hwp
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Canonical prototype `(RW, RP)` for evaluating `input_leaf_r` on `(sk = 0^8, value = in_val, asset = 0, salt = 0^8)`. -/
def protoRW (in_val chg_val : U32) : RW :=
  { sk := zeroDigest,
    input_value := in_val,
    output_value := 1#u32,
    change_value := chg_val,
    salt := zeroDigest,
    pair_first := zeroDigest,
    pair_second := zeroDigest,
    pair_occupied := 0#u32,
    pair_inverse := 0#u32,
    recipient_owner := zeroDigest,
    recipient_salt := zeroDigest,
    change_owner := zeroDigest,
    change_salt := zeroDigest,
    bits := Array.repeat 24#usize 0#u32,
    sibs := Array.repeat 24#usize zeroDigest }

def protoRP (transfer : Bool) : RP :=
  { asset := 0#u32,
    transfer := transfer,
    next_pair_index := 0#u64,
    frontier := Array.repeat 20#usize zeroDigest,
    empty := Array.repeat 20#usize zeroDigest }

private theorem protoRWCanon (in_val chg_val : U32) (transfer : Bool)
    (hin : in_val.val < I2.pM25) (hchg : chg_val.val < I2.pM25) :
    RWCanon (protoRW in_val chg_val) (protoRP transfer) :=
  { input_value := hin,
    output_value := by dsimp only [protoRW]; decide,
    change_value := hchg,
    asset := by dsimp only [protoRP]; decide,
    sk := zeroDigest_canon,
    salt := zeroDigest_canon,
    pair_first := zeroDigest_canon,
    pair_second := zeroDigest_canon,
    recipient_owner := zeroDigest_canon,
    recipient_salt := zeroDigest_canon,
    change_owner := zeroDigest_canon,
    change_salt := zeroDigest_canon,
    sibs := fun l hl => by
      dsimp only [protoRW]; rw [array_repeat_get 24#usize zeroDigest l hl]; exact zeroDigest_canon,
    frontier := fun l hl => by
      dsimp only [protoRP]; rw [array_repeat_get 20#usize zeroDigest l hl]; exact zeroDigest_canon,
    empty := fun l hl => by
      dsimp only [protoRP]; rw [array_repeat_get 20#usize zeroDigest l hl]; exact zeroDigest_canon }

/-- Exact single isolated residual for private transfer:
for our concrete transfer change note (`owner_key = 0^8`, `value = 1`, `asset = 0`, `salt = 0^8`),
the 8th limb (`[7]!`) of its Poseidon2 note commitment is nonzero (`≠ M31.ZERO`).
`change_dr (protoRW 2#u32 1#u32) (protoRP true)` is proved total (`change_dr_ok`), so this
predicate is non-vacuous; per protocol rules, we do NOT evaluate the hash in the kernel. -/
def TransferChangeSentinelNonzero : Prop :=
  ∀ d : Digest, change_dr (protoRW 2#u32 1#u32) (protoRP true) = ok d →
    d[7]! ≠ aspis_core.field.M31.ZERO

private def mkFrontier (empty : Array Digest 21#usize) : Array Digest 20#usize :=
  Array.make 20#usize [
    empty[0]!, empty[1]!, empty[2]!, empty[3]!, empty[4]!,
    empty[5]!, empty[6]!, empty[7]!, empty[8]!, empty[9]!,
    empty[10]!, empty[11]!, empty[12]!, empty[13]!, empty[14]!,
    empty[15]!, empty[16]!, empty[17]!, empty[18]!, empty[19]!]

private theorem mkFrontier_get (empty : Array Digest 21#usize) (l : Nat) (hl : l < 20) :
    (mkFrontier empty)[l]! = empty[l]! := by
  unfold mkFrontier
  interval_cases l <;> rfl

private theorem mkFrontier_canon (empty : Array Digest 21#usize) (he : Compile.DigestsTail empty 0) :
    Compile.DigestsTail (mkFrontier empty) 0 := by
  intro l _ hl
  have hl20 : l < 20 := by change l < (20#usize).val at hl; exact hl
  rw [mkFrontier_get empty l hl20]
  exact he l (Nat.zero_le _) (by change l < 21; omega)

private def emptySpentSlice : Slice Digest :=
  Slice.from [] (by decide)

private theorem emptySpentSlice_val : emptySpentSlice.val = [] := by
  simp [emptySpentSlice, Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse]

private def mkBaseInput (in_val : U32) (in_leaf : Digest) : PoolV1PairForestInputNoteWitnessV1 :=
  { pair := {
      nullifier_key := zeroDigest,
      salt := zeroDigest,
      value := in_val,
      pair_leaf := {
        first_commitment := in_leaf,
        second_occupied := aspis_core.field.M31.ZERO,
        second_commitment := zeroDigest,
        second_occupancy_inverse := aspis_core.field.M31.ZERO },
      selected_second := false,
      membership := {
        siblings := Array.repeat 20#usize zeroDigest,
        index := 0#u32 } },
    super_root_siblings := Array.repeat 3#usize zeroDigest,
    super_root_directions := Array.repeat 3#usize false }

private theorem baseInput_pairLeafWF (in_leaf : Digest) (hleaf : Compile.DigestTail in_leaf 0) :
    PairLeafWF {
      first_commitment := in_leaf,
      second_occupied := aspis_core.field.M31.ZERO,
      second_commitment := zeroDigest,
      second_occupancy_inverse := aspis_core.field.M31.ZERO } :=
  { first_canon := hleaf,
    second_canon := zeroDigest_tail,
    occupied_bool := Or.inl rfl,
    empty_zero := fun _ => ⟨rfl, fun j hj => by
      unfold zeroDigest; rw [array_repeat_get 8#usize aspis_core.field.M31.ZERO j hj]⟩,
    occ_inv := fun h => by
      dsimp only at h
      unfold aspis_core.field.M31.ZERO aspis_core.field.M31.ONE at h
      exact absurd h (by decide) }

private theorem repeat_zeroDigest_tail {n : Usize} :
    Compile.DigestsTail (Array.repeat n zeroDigest) 0 := by
  intro k _ hk
  rw [array_repeat_get n zeroDigest k hk]
  exact zeroDigest_tail

private def mkInitialSnapshot (empty : Array Digest 21#usize) : Snapshot :=
  { pool := oneBytes32,
    deployment_domain := oneBytes32,
    sequence := 0#u64,
    next_pair_index := 0#u64,
    current_root := empty[20]!,
    frontier := mkFrontier empty }

private def mkBaseContext : Context :=
  { runtime_binding := {
      pool := oneBytes32,
      deployment_domain := oneBytes32,
      anchor_sequence := 0#u64,
      anchor_root := zeroDigest,
      asset_id := 0#u32 },
    spent_nullifiers := emptySpentSlice }

/-- **FINAL NON-VACUITY (WITHDRAWAL) — ZERO RESIDUALS.**
From general Rust stdlib rows alone (`StdRows2`, no Aspis functions/closures, no hash evaluation),
exhibits a concrete symbolic `(p, w, ctx, s)`, instantiates `withdrawal_compile_returns_pinned`
(self-checking non-vacuity of every hypothesis bundle), and proves
`∃ p compiled, I3.CompileReturn32 (.Withdrawal p) compiled`. -/
theorem withdrawal_compile_return32_inhabited (std : StdRows2) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∃ (p : payment_relation.PoolV1WithdrawalPublicV1), ∃ compiled,
      I3.CompileReturn32 (.Withdrawal p) compiled := by
  obtain ⟨empty, hempty, hempty_can⟩ := pair_empty_roots_ok std.platform
  obtain ⟨in_leaf, hin_leaf, hin_leaf_can⟩ :=
    input_leaf_r_ok std.platform (protoRW 1#u32 0#u32) (protoRP false)
      (protoRWCanon 1#u32 0#u32 false (by decide) (by decide))
  let snap0 : Snapshot := mkInitialSnapshot empty
  let ctx0 : Context := mkBaseContext
  let chg0 : payment_relation.PoolV1OutputNoteWitnessV1 :=
    { owner_key := zeroDigest, salt := zeroDigest, value := 0#u32 }
  let w0 : PoolV1PairForestWithdrawalWitnessV1 :=
    { input := mkBaseInput 1#u32 in_leaf, change := chg0 }
  have hwcanon : Compile.WitnessCanonical w0.input none w0.change snap0 0#u32 :=
    ⟨zeroDigest_tail, zeroDigest_tail, digestTail_of_digCanon in_leaf hin_leaf_can,
     zeroDigest_tail,
     (by dsimp only [w0, mkBaseInput]; unfold aspis_core.field.M31.ZERO aspis_core.field.P; decide),
     (by dsimp only [w0, mkBaseInput]; unfold aspis_core.field.M31.ZERO aspis_core.field.P; decide),
     ⟨zeroDigest_tail, zeroDigest_tail⟩,
     hempty_can 20 (Nat.zero_le _) (by decide),
     (by unfold aspis_core.field.P; decide), trivial,
     repeat_zeroDigest_tail, repeat_zeroDigest_tail, mkFrontier_canon empty hempty_can⟩
  obtain ⟨records0, hrec0⟩ := copy_records_new_ok std.platform w0.input 1#u32 none w0.change snap0 0#u32
  have hspec0 := copy_records_new_spec std.platform w0.input 1#u32 none w0.change snap0 0#u32
    records0 empty hrec0 hempty hempty_can hwcanon
    (by change (1#u32).val < I2.pM25; decide) (by decide) (by change (0#u32).val < I2.pM25; decide)
  obtain ⟨nf0, _, hnf0_fn, hnf0_can⟩ := copy_records_nullifier_eq_fn std.platform std.arrayMap
    std.sliceChunks w0.input 1#u32 none w0.change snap0 0#u32 records0 empty hspec0
    zeroDigest_canon zeroDigest_canon
  obtain ⟨chg_c0, hchg_c0, hchg_c0_can⟩ := copy_records_change_ok std.platform std.arrayMap
    records0 hspec0.canon
  obtain ⟨anc0, hanc0, _⟩ := copy_records_path_digest_ok std.platform std.arrayMap
    records0 hspec0.canon 24#usize (by decide)
  let p0 : payment_relation.PoolV1WithdrawalPublicV1 :=
    { pool := oneBytes32,
      deployment_domain := oneBytes32,
      anchor_sequence := 0#u64,
      anchor_root := anc0,
      nullifier := nf0,
      asset_id := 0#u32,
      amount := 1#u32,
      destination_token_account := oneBytes32,
      change_commitment := chg_c0,
      fee_amount := 0#u32,
      fee_payout_token_account := stmtZeroBinding,
      delivery_digest := stmtZeroBinding }
  have hwf_outer : WithdrawalOuterWF p0 w0 ctx0 snap0 :=
    { canonical := hwcanon,
      leaf_wf := baseInput_pairLeafWF in_leaf (digestTail_of_digCanon in_leaf hin_leaf_can),
      selected_spendable := fun h => Bool.noConfusion h,
      pool_nonzero := oneBytes32_ne_zero,
      domain_nonzero := oneBytes32_ne_zero,
      sequence_bound := (by change (0#u64).val ≤ 1048576; decide),
      nullifier_canon := digestTail_of_digCanon nf0 hnf0_can,
      amount_nonzero := (by change 1#u32 ≠ 0#u32; decide),
      amount_bound := (by change ¬ (1#u32 ≥ 1073741824#u32); decide),
      destination_nonzero := oneBytes32_ne_zero,
      change_commit_canon := hchg_c0_can,
      bind_pool := rfl,
      bind_domain := rfl,
      bind_seq := rfl,
      bind_asset := rfl,
      unspent := (by rw [show ctx0.spent_nullifiers = emptySpentSlice from rfl, emptySpentSlice_val]; simp),
      input_nonzero := (by change 1#u32 ≠ 0#u32; decide),
      input_bound := (by change ¬ (1#u32 ≥ 1073741824#u32); decide),
      index_bound := (by change ¬ (0#u32 ≥ 1048576#u32); decide),
      snap_pool := rfl,
      snap_domain := rfl,
      change_bound := (by change ¬ (0#u32 ≥ 1073741824#u32); decide),
      fee_valid := stmt_validate_fee_zero,
      conservation := (by change (1#u32).val + (0#u32).val + (0#u32).val = (1#u32).val; decide) }
  have hm : WithdrawalInputsMatch p0 w0 snap0 :=
    { input_leaf_matches := fun records d hrec hd => by
        have hreq : records = records0 := Result.ok_injective (hrec.symm.trans hrec0)
        subst hreq
        have hleaf_eq : input_leaf_r records.w records.p = ok in_leaf := by
          rw [input_leaf_r_indep records.w (protoRW 1#u32 0#u32) records.p (protoRP false)
            hspec0.sk_eq hspec0.in_val_eq hspec0.salt_eq hspec0.asset_eq]
          exact hin_leaf
        have hcopy_eq : CopyRecords.input_leaf records = ok in_leaf := by
          unfold CopyRecords.input_leaf
          rw [hleaf_eq, bind_ok, digest_eq_ok_self std.arrayMap]
        exact Result.ok_injective (hcopy_eq.symm.trans hd)
      nullifier_matches := fun nf hnf =>
        Result.ok_injective (hnf0_fn.symm.trans hnf)
      change_matches := fun records d hrec hd => by
        have hreq : records = records0 := Result.ok_injective (hrec.symm.trans hrec0)
        subst hreq
        exact Result.ok_injective (hchg_c0.symm.trans hd)
      anchor_matches := fun records d hrec hd => by
        have hreq : records = records0 := Result.ok_injective (hrec.symm.trans hrec0)
        subst hreq
        exact Result.ok_injective (hanc0.symm.trans hd)
      snap_next_zero := rfl
      snap_seq_zero := rfl
      snap_empty_root := fun empty' hemp' => by
        have heq : empty' = empty := Result.ok_injective (hemp'.symm.trans hempty)
        subst empty'
        exact ⟨rfl, fun l hl => mkFrontier_get empty l hl⟩ }
  exact ⟨p0, withdrawal_compile_returns_pinned std andW p0 w0 ctx0 snap0 hwf_outer hm⟩

/-- **FINAL NON-VACUITY (PRIVATE TRANSFER) — ONE ISOLATED RESIDUAL (`TransferChangeSentinelNonzero`).**
From general Rust stdlib rows (`StdRows2`) plus the single isolated non-zero-limb predicate
on the exhibited change note's Poseidon2 commitment (not evaluated in the kernel), exhibits a
concrete symbolic `(p, w, ctx, s)`, instantiates `transfer_compile_returns_pinned`
(self-checking non-vacuity of every hypothesis bundle), and proves
`∃ p compiled, I3.CompileReturn32 (.PrivateTransfer p) compiled`. -/
theorem transfer_compile_return32_inhabited (std : StdRows2) (andT : I1.StdFeeAndThenTransfer22)
    (hchg_nz : TransferChangeSentinelNonzero) :
    ∃ (p : payment_relation.PoolV1PrivateTransferPublicV1), ∃ compiled,
      I3.CompileReturn32 (.PrivateTransfer p) compiled := by
  obtain ⟨empty, hempty, hempty_can⟩ := pair_empty_roots_ok std.platform
  obtain ⟨in_leaf, hin_leaf, hin_leaf_can⟩ :=
    input_leaf_r_ok std.platform (protoRW 2#u32 1#u32) (protoRP true)
      (protoRWCanon 2#u32 1#u32 true (by decide) (by decide))
  let snap0 : Snapshot := mkInitialSnapshot empty
  let ctx0 : Context := mkBaseContext
  let rec0 : payment_relation.PoolV1OutputNoteWitnessV1 :=
    { owner_key := zeroDigest, salt := zeroDigest, value := 1#u32 }
  let chg0 : payment_relation.PoolV1OutputNoteWitnessV1 :=
    { owner_key := zeroDigest, salt := zeroDigest, value := 1#u32 }
  let w0 : PoolV1PairForestPrivateTransferWitnessV1 :=
    { input := mkBaseInput 2#u32 in_leaf, recipient := rec0, change := chg0 }
  have hwcanon : Compile.WitnessCanonical w0.input (some w0.recipient) w0.change snap0 0#u32 :=
    ⟨zeroDigest_tail, zeroDigest_tail, digestTail_of_digCanon in_leaf hin_leaf_can,
     zeroDigest_tail,
     (by dsimp only [w0, mkBaseInput]; unfold aspis_core.field.M31.ZERO aspis_core.field.P; decide),
     (by dsimp only [w0, mkBaseInput]; unfold aspis_core.field.M31.ZERO aspis_core.field.P; decide),
     ⟨zeroDigest_tail, zeroDigest_tail⟩,
     hempty_can 20 (Nat.zero_le _) (by decide),
     (by unfold aspis_core.field.P; decide), ⟨zeroDigest_tail, zeroDigest_tail⟩,
     repeat_zeroDigest_tail, repeat_zeroDigest_tail, mkFrontier_canon empty hempty_can⟩
  obtain ⟨records0, hrec0⟩ := copy_records_new_ok std.platform w0.input 1#u32 (some w0.recipient) w0.change snap0 0#u32
  have hspec0 := copy_records_new_spec std.platform w0.input 1#u32 (some w0.recipient) w0.change snap0 0#u32
    records0 empty hrec0 hempty hempty_can hwcanon
    (by change (2#u32).val < I2.pM25; decide) (by decide) (by change (1#u32).val < I2.pM25; decide)
  obtain ⟨hco, hcv, hcs, hca⟩ := copy_records_new_change_fields w0.input 1#u32
    (some w0.recipient) w0.change snap0 0#u32 records0 hrec0
  obtain ⟨nf0, _, hnf0_fn, hnf0_can⟩ := copy_records_nullifier_eq_fn std.platform std.arrayMap
    std.sliceChunks w0.input 1#u32 (some w0.recipient) w0.change snap0 0#u32 records0 empty hspec0
    zeroDigest_canon zeroDigest_canon
  obtain ⟨rec_c0, hrec_c0, hrec_c0_can⟩ := copy_records_recipient_ok std.platform std.arrayMap
    records0 hspec0.canon
  obtain ⟨chg_d0, hchg_d0, hchg_d0_can⟩ := change_dr_ok std.platform records0.w records0.p hspec0.canon
  have hchg_c0 : CopyRecords.change records0 = ok chg_d0 := by
    unfold CopyRecords.change
    rw [hchg_d0, bind_ok, digest_eq_ok_self std.arrayMap]
  have hchg_d0_proto : change_dr (protoRW 2#u32 1#u32) (protoRP true) = ok chg_d0 := by
    rw [← change_dr_indep records0.w (protoRW 2#u32 1#u32) records0.p (protoRP true) hco hcv hcs hca]
    exact hchg_d0
  have hchg_d0_nz : chg_d0[7]! ≠ aspis_core.field.M31.ZERO := hchg_nz chg_d0 hchg_d0_proto
  obtain ⟨anc0, hanc0, _⟩ := copy_records_path_digest_ok std.platform std.arrayMap
    records0 hspec0.canon 24#usize (by decide)
  let p0 : payment_relation.PoolV1PrivateTransferPublicV1 :=
    { pool := oneBytes32,
      deployment_domain := oneBytes32,
      anchor_sequence := 0#u64,
      anchor_root := anc0,
      nullifier := nf0,
      asset_id := 0#u32,
      recipient_commitment := rec_c0,
      change_commitment := chg_d0,
      fee_amount := 0#u32,
      fee_payout_token_account := stmtZeroBinding,
      delivery_digest := stmtZeroBinding }
  have hwf_outer : TransferOuterWF p0 w0 ctx0 snap0 :=
    { canonical := hwcanon,
      leaf_wf := baseInput_pairLeafWF in_leaf (digestTail_of_digCanon in_leaf hin_leaf_can),
      selected_spendable := fun h => Bool.noConfusion h,
      pool_nonzero := oneBytes32_ne_zero,
      domain_nonzero := oneBytes32_ne_zero,
      sequence_bound := (by change (0#u64).val ≤ 1048576; decide),
      nullifier_canon := digestTail_of_digCanon nf0 hnf0_can,
      recipient_commit_canon := hrec_c0_can,
      change_commit_canon := digestTail_of_digCanon chg_d0 hchg_d0_can,
      bind_pool := rfl,
      bind_domain := rfl,
      bind_seq := rfl,
      bind_asset := rfl,
      unspent := (by rw [show ctx0.spent_nullifiers = emptySpentSlice from rfl, emptySpentSlice_val]; simp),
      input_nonzero := (by change 2#u32 ≠ 0#u32; decide),
      input_bound := (by change ¬ (2#u32 ≥ 1073741824#u32); decide),
      index_bound := (by change ¬ (0#u32 ≥ 1048576#u32); decide),
      snap_pool := rfl,
      snap_domain := rfl,
      recipient_nonzero := (by change 1#u32 ≠ 0#u32; decide),
      recipient_bound := (by change ¬ (1#u32 ≥ 1073741824#u32); decide),
      change_bound := (by change ¬ (1#u32 ≥ 1073741824#u32); decide),
      fee_valid := stmt_validate_fee_zero,
      conservation := (by change (1#u32).val + (1#u32).val + (0#u32).val = (2#u32).val; decide) }
  have hm : TransferInputsMatch p0 w0 snap0 :=
    { input_leaf_matches := fun records d hrec hd => by
        have hreq : records = records0 := Result.ok_injective (hrec.symm.trans hrec0)
        subst hreq
        have hleaf_eq : input_leaf_r records.w records.p = ok in_leaf := by
          rw [input_leaf_r_indep records.w (protoRW 2#u32 1#u32) records.p (protoRP true)
            hspec0.sk_eq hspec0.in_val_eq hspec0.salt_eq hspec0.asset_eq]
          exact hin_leaf
        have hcopy_eq : CopyRecords.input_leaf records = ok in_leaf := by
          unfold CopyRecords.input_leaf
          rw [hleaf_eq, bind_ok, digest_eq_ok_self std.arrayMap]
        exact Result.ok_injective (hcopy_eq.symm.trans hd)
      nullifier_matches := fun nf hnf =>
        Result.ok_injective (hnf0_fn.symm.trans hnf)
      recipient_matches := fun records d hrec hd => by
        have hreq : records = records0 := Result.ok_injective (hrec.symm.trans hrec0)
        subst hreq
        exact Result.ok_injective (hrec_c0.symm.trans hd)
      change_matches := fun records d hrec hd => by
        have hreq : records = records0 := Result.ok_injective (hrec.symm.trans hrec0)
        subst hreq
        exact Result.ok_injective (hchg_c0.symm.trans hd)
      change_sentinel_nonzero := hchg_d0_nz
      anchor_matches := fun records d hrec hd => by
        have hreq : records = records0 := Result.ok_injective (hrec.symm.trans hrec0)
        subst hreq
        exact Result.ok_injective (hanc0.symm.trans hd)
      snap_next_zero := rfl
      snap_seq_zero := rfl
      snap_empty_root := fun empty' hemp' => by
        have heq : empty' = empty := Result.ok_injective (hemp'.symm.trans hempty)
        subst empty'
        exact ⟨rfl, fun l hl => mkFrontier_get empty l hl⟩ }
  exact ⟨p0, transfer_compile_returns_pinned std andT p0 w0 ctx0 snap0 hwf_outer hm⟩

#print axioms withdrawal_compile_returns_pinned
#print axioms transfer_compile_returns_pinned
#print axioms withdrawal_compile_return32_inhabited
#print axioms transfer_compile_return32_inhabited
end PTOP.R2L.Inhab2
end
