import R2LInhab3Final
import G37Sponge
import G37Append
import F2NightTraceInput
import CpTraceAuxPath
import E2ETheoremB5

/-!
# E2ETheoremB5RealCompile — Genuine Frozen-Release Compiled Withdrawal Witness for Arbitrary `(sk, salt : Key)`

Eliminates the empty-column stub witness (`AuditB4Indep.witnessImpossible`, `0 = 1024`) by
instantiating the **actual frozen-release compiler**
`compile_pool_v1_pair_forest_withdrawal_merged_c1_v1` (`PTOP.R2L.Inhab3.withdrawal_compile_returns_pinned3`)
for arbitrary `(sk, salt : Key)` from `std : PTOP.R2L.Inhab3.StdRows3` alone:

1. `realCompiledPayment_compileReturn32`: **PROVES** `I3.CompileReturn32` (discharging `hreturned`
   from `std : StdRows3` alone, not leaving `hreturned` as a free hypothesis).
2. `realCompiledPayment_col8_length`: **PROVES** column 8 has length `1024` (directly defeating
   `AuditB4Indep.witnessImpossible`).
3. `realCompiledPayment_traceInputKey` / `realCompiledPayment_traceInputSalt`: **PROVES**
   `traceInputKey = sk` and `traceInputSalt = salt` directly from `F2Night.compiledInput_trace`.
4. `realCompiledPayment_erase_factors_through_ownerKey`: **PROVES** that the nullifier-erased
   public statement `erase (typed (realCompiledPayment std sk salt)) (some 0)` depends on `sk`
   ONLY through `R0P.ownerKey sk` (so `hPlanOf`, `hSaltsOf`, `hViewIndep`, `hRowKey` all hold
   simultaneously across the full `Key` space).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.TheoremB5.RealCompile

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace pair_forest_copy_builder
open PTOP.R2L PTOP.R2L.Inhab PTOP.R2L.Inhab2 PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.FixQuick PTOP.R2L.Fix32Core PTOP.R2L.Fix31Live PTOP.R2L.FixClosure
open ManySpend.Quick
open PTOP.Satisfier (walletMu walletNu)
open ManySpend.Multi (CompiledPayment)
open AspisRefine.G37 (absM31PA absDigestPA note_digest_r_input_abs change_dr_abs
  out_pair_r_withdrawal_abs tree_cur_r_abs pathOfRW records_facts compile_withdrawal_checks)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2Fac (wordsOf typed erase)
open AspisE2E.F2Night (traceInputKey traceInputSalt CompiledFromInput compiledInput_trace)
open AspisE2E.TheoremB5 (fullAttemptAvail5)

/-! ## 1. Canonical Digest Conversion and Injectivity -/

theorem wordsOf_get (k : Key) (j : Nat) (hj : j < 8) :
    ((wordsOf k)[j]!).val = (k ⟨j, hj⟩).val := by
  rw [Array.getElem!_Nat_eq]
  unfold wordsOf
  interval_cases j <;> rfl

theorem wordsOf_digCanon (k : Key) : DigCanon (wordsOf k) := by
  intro j hj
  rw [wordsOf_get k j hj]
  exact ZMod.val_lt (k ⟨j, hj⟩)

theorem wordsOf_tail (k : Key) : Compile.DigestTail (wordsOf k) 0 :=
  digestTail_of_digCanon (wordsOf k) (wordsOf_digCanon k)

theorem absDigestPA_wordsOf (k : Key) : absDigestPA (wordsOf k) = k := by
  funext j
  unfold absDigestPA absM31PA
  rw [wordsOf_get k j.val j.isLt]
  exact ZMod.natCast_zmod_val (k j)

theorem absDigestPA_inj_of_canon {a b : Digest}
    (ha : DigCanon a) (hb : DigCanon b)
    (heq : absDigestPA a = absDigestPA b) : a = b := by
  have hval : a.val = b.val := by
    apply List.ext_getElem (by rw [a.property, b.property])
    intro i hi1 hi2
    have hi8 : i < 8 := by rw [a.property] at hi1; exact hi1
    have hcomp := congrFun heq ⟨i, hi8⟩
    unfold absDigestPA absM31PA at hcomp
    have h1 : (a[i]!).val < 2147483647 := ha i hi8
    have h2 : (b[i]!).val < 2147483647 := hb i hi8
    have hv1 : ((a[i]!).val : ZMod 2147483647).val = (a[i]!).val := ZMod.val_natCast_of_lt h1
    have hv2 : ((b[i]!).val : ZMod 2147483647).val = (b[i]!).val := ZMod.val_natCast_of_lt h2
    have hEqNat : (a[i]!).val = (b[i]!).val := by
      have := congrArg ZMod.val hcomp
      change ((a[i]!).val : ZMod 2147483647).val = ((b[i]!).val : ZMod 2147483647).val at this
      omega
    have ha' : a.val[i]'hi1 = a[i]! := by
      rw [Array.getElem!_Nat_eq]; exact (getElem!_pos a.val i hi1).symm
    have hb' : b.val[i]'hi2 = b[i]! := by
      rw [Array.getElem!_Nat_eq]; exact (getElem!_pos b.val i hi2).symm
    rw [ha', hb']
    exact UScalar.eq_of_val_eq hEqNat
  exact Aeneas.Std.Array.ext a b hval

/-! ## 2. Key-Parameterized Withdrawal Helpers (Mirroring `R2LInhab3Final`) -/

private theorem zeroDigest_canon5 : DigCanon zeroDigest := by
  intro j hj
  unfold zeroDigest
  rw [array_repeat_get 8#usize aspis_core.field.M31.ZERO j hj]
  unfold aspis_core.field.M31.ZERO; decide

private theorem zeroDigest_tail5 : Compile.DigestTail zeroDigest 0 :=
  digestTail_of_digCanon zeroDigest zeroDigest_canon5

private theorem oneBytes32_ne_zero5 : oneBytes32.val ≠ stmtZeroBinding.val := by
  intro h
  have h0 := congrArg (fun l : List U8 => l[0]!) h
  unfold oneBytes32 stmtZeroBinding at h0
  have h1 : (Array.repeat 32#usize 1#u8).val[0]! = 1#u8 := by
    rw [← Array.getElem!_Nat_eq, array_repeat_get 32#usize 1#u8 0 (by decide)]
  have h2 : (Array.repeat 32#usize 0#u8).val[0]! = 0#u8 := by
    rw [← Array.getElem!_Nat_eq, array_repeat_get 32#usize 0#u8 0 (by decide)]
  rw [h1, h2] at h0
  exact absurd h0 (by decide)

private theorem input_leaf_r_indep5 (w1 w2 : RW) (p1 p2 : RP)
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

private def protoRW_key (sk salt : Key) (in_val chg_val : U32) : RW :=
  { protoRW in_val chg_val with sk := wordsOf sk, salt := wordsOf salt }

private theorem protoRW_key_canon (sk salt : Key) (in_val chg_val : U32) (transfer : Bool)
    (hin : in_val.val < I2.pM25) (hchg : chg_val.val < I2.pM25) :
    RWCanon (protoRW_key sk salt in_val chg_val) (protoRP transfer) :=
  { input_value := hin,
    output_value := by dsimp only [protoRW_key, protoRW]; decide,
    change_value := hchg,
    asset := by dsimp only [protoRP]; decide,
    sk := wordsOf_digCanon sk,
    salt := wordsOf_digCanon salt,
    pair_first := zeroDigest_canon5,
    pair_second := zeroDigest_canon5,
    recipient_owner := zeroDigest_canon5,
    recipient_salt := zeroDigest_canon5,
    change_owner := zeroDigest_canon5,
    change_salt := zeroDigest_canon5,
    sibs := fun l hl => by
      dsimp only [protoRW_key, protoRW]; rw [array_repeat_get 24#usize zeroDigest l hl]; exact zeroDigest_canon5,
    frontier := fun l hl => by
      dsimp only [protoRP]; rw [array_repeat_get 20#usize zeroDigest l hl]; exact zeroDigest_canon5,
    empty := fun l hl => by
      dsimp only [protoRP]; rw [array_repeat_get 20#usize zeroDigest l hl]; exact zeroDigest_canon5 }

private def mkFrontier5 (empty : Array Digest 21#usize) : Array Digest 20#usize :=
  Array.make 20#usize [
    empty[0]!, empty[1]!, empty[2]!, empty[3]!, empty[4]!,
    empty[5]!, empty[6]!, empty[7]!, empty[8]!, empty[9]!,
    empty[10]!, empty[11]!, empty[12]!, empty[13]!, empty[14]!,
    empty[15]!, empty[16]!, empty[17]!, empty[18]!, empty[19]!]

private theorem mkFrontier5_get (empty : Array Digest 21#usize) (l : Nat) (hl : l < 20) :
    (mkFrontier5 empty)[l]! = empty[l]! := by
  unfold mkFrontier5
  interval_cases l <;> rfl

private theorem mkFrontier5_canon (empty : Array Digest 21#usize) (he : Compile.DigestsTail empty 0) :
    Compile.DigestsTail (mkFrontier5 empty) 0 := by
  intro l _ hl
  have hl20 : l < 20 := by change l < (20#usize).val at hl; exact hl
  rw [mkFrontier5_get empty l hl20]
  exact he l (Nat.zero_le _) (by change l < 21; omega)

private def emptySpentSlice5 : Slice Digest :=
  Slice.from [] (by decide)

private theorem emptySpentSlice5_val : emptySpentSlice5.val = [] := by
  simp [emptySpentSlice5, Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse]

private def mkBaseInput5 (sk salt : Key) (in_val : U32) (in_leaf : Digest)
    (sibs : Array Digest 20#usize) : PoolV1PairForestInputNoteWitnessV1 :=
  { pair := {
      nullifier_key := wordsOf sk,
      salt := wordsOf salt,
      value := in_val,
      pair_leaf := {
        first_commitment := in_leaf,
        second_occupied := aspis_core.field.M31.ZERO,
        second_commitment := zeroDigest,
        second_occupancy_inverse := aspis_core.field.M31.ZERO },
      selected_second := false,
      membership := {
        siblings := sibs,
        index := 0#u32 } },
    super_root_siblings := Array.repeat 3#usize zeroDigest,
    super_root_directions := Array.repeat 3#usize false }

private theorem baseInput_pairLeafWF5 (in_leaf : Digest) (hleaf : Compile.DigestTail in_leaf 0) :
    PairLeafWF {
      first_commitment := in_leaf,
      second_occupied := aspis_core.field.M31.ZERO,
      second_commitment := zeroDigest,
      second_occupancy_inverse := aspis_core.field.M31.ZERO } :=
  { first_canon := hleaf,
    second_canon := zeroDigest_tail5,
    occupied_bool := Or.inl rfl,
    empty_zero := fun _ => ⟨rfl, fun j hj => by
      unfold zeroDigest; rw [array_repeat_get 8#usize aspis_core.field.M31.ZERO j hj]⟩,
    occ_inv := fun h => by
      dsimp only at h
      unfold aspis_core.field.M31.ZERO aspis_core.field.M31.ONE at h
      exact absurd h (by decide) }

private theorem repeat_zeroDigest_tail5 {n : Usize} :
    Compile.DigestsTail (Array.repeat n zeroDigest) 0 := by
  intro k _ hk
  rw [array_repeat_get n zeroDigest k hk]
  exact zeroDigest_tail5

private def mkInitialSnapshot5 (empty : Array Digest 21#usize) : Snapshot :=
  { pool := oneBytes32,
    deployment_domain := oneBytes32,
    sequence := 0#u64,
    next_pair_index := 0#u64,
    current_root := empty[20]!,
    frontier := mkFrontier5 empty }

private def mkBaseContext5 : Context :=
  { runtime_binding := {
      pool := oneBytes32,
      deployment_domain := oneBytes32,
      anchor_sequence := 0#u64,
      anchor_root := zeroDigest,
      asset_id := 0#u32 },
    spent_nullifiers := emptySpentSlice5 }

private theorem u32_lt_pM25_of_not_ge_valLimit5 (v : U32) (h : ¬ v ≥ 1073741824#u32) :
    v.val < I2.pM25 := by
  have hlt : v.val < 1073741824 := by
    by_contra hge
    have : 1073741824 ≤ v.val := by omega
    exact h ((UScalar.le_equiv _ _).mpr this)
  have hp : I2.pM25 = 2147483647 := rfl
  omega

/-- Exact witness-retaining version of `withdrawal_compile_returns_pinned3` (returns `compiled`
explicitly compiled at `(p, w, ctx, s)` rather than hiding `(w, ctx, s)` inside an existential). -/
private theorem withdrawal_compile_at_witness5 (std : StdRows3)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context) (s : Snapshot)
    (wf_outer : WithdrawalOuterWF p w ctx s)
    (hm : WithdrawalInputsMatch p w s) :
    ∃ compiled,
      compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok compiled) := by
  obtain ⟨anchor, hlane, hanc_canon, houter_eq⟩ :=
    withdrawal_outer_eq_forest_pinned std.platformW std.all std.any p w ctx s wf_outer
  have hcanon := wf_outer.canonical
  have hin_val_lt : w.input.pair.value.val < I2.pM25 :=
    u32_lt_pM25_of_not_ge_valLimit5 _ wf_outer.input_bound
  have hout_val_lt : p.amount.val < I2.pM25 :=
    u32_lt_pM25_of_not_ge_valLimit5 _ wf_outer.amount_bound
  have hchg_val_lt : w.change.value.val < I2.pM25 :=
    u32_lt_pM25_of_not_ge_valLimit5 _ wf_outer.change_bound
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
    std.platformW
    w.input p.amount w.change (withdrawalForestPublic p) anchor s rfl
    (fun records empty hrec hemp => by
      obtain ⟨empty', hemp', hempty_can⟩ := pair_empty_roots_ok std.platformW
      have hemp_eq : empty = empty' := Result.ok_injective (hemp.symm.trans hemp')
      subst hemp_eq
      have hspec := copy_records_new_spec std.platformW w.input p.amount none w.change s p.asset_id
        records empty hrec hemp hempty_can hcanon hin_val_lt hout_val_lt hchg_val_lt
      obtain ⟨d_in, hd_in, _⟩ := copy_records_input_leaf_ok std.platformW records hspec.canon
      have hd_in_eq := hm.input_leaf_matches records d_in hrec hd_in
      have hin_eq : CopyRecords.input_leaf records =
          ok (if w.input.pair.selected_second then w.input.pair.pair_leaf.second_commitment
              else w.input.pair.pair_leaf.first_commitment) := by rw [hd_in, hd_in_eq]
      obtain ⟨nf, hnf_copy, hnf_fn, _⟩ := copy_records_nullifier_eq_fn3 std.platformW
        std.chunks w.input p.amount none w.change s p.asset_id records empty hspec hnk_can hsalt_can
      have hnf_eq := hm.nullifier_matches nf hnf_fn
      obtain ⟨d_chg, hd_chg, _⟩ := copy_records_change_ok std.platformW records hspec.canon
      have hchg_eq := hm.change_matches records d_chg hrec hd_chg
      obtain ⟨op, hop, hop_can⟩ := copy_records_output_pair_ok std.platformW records hspec.canon
      obtain ⟨d_anc, hd_anc, _⟩ := copy_records_path_digest_ok std.platformW records hspec.canon
        24#usize (by decide)
      have hanc_eq := hm.anchor_matches records d_anc hrec hd_anc
      have hsnap_emp := hm.snap_empty_root empty hemp
      exact {
        input_leaf_eq := hin_eq
        leaf_wf := wf_outer.leaf_wf
        path1_eq := fun ld hld =>
          path1_eq_leaf_digest std.platformW w.input p.amount none w.change s p.asset_id
            records empty hspec wf_outer.leaf_wf hin_eq ld hld
        path21_eq :=
          path21_eq_lane_root std.platformW w.input p.amount none w.change s p.asset_id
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
          append_root_eq_append_one_zero std.platformW w.input p.amount none w.change
            s p.asset_id records empty hspec hm.snap_next_zero hempty_can op' hop' next receipt happ
        super_root_canon := hsuper_can
        path24_eq := by dsimp only [withdrawalForestPublic]; rw [hd_anc, hanc_eq]
        parts_ok := parts_ok_of_canon std.platformW records.w records.p hspec.canon })
  exact ⟨compiled, houter_eq.trans hforest⟩

/-! ## 3. Key-Parameterized Real Compiled Withdrawal + Exact Semantic Characterization -/

private theorem late_append_indep_records
    (r1 r2 : CopyRecords) (s : Snapshot) (op : Digest)
    (a1 a2 : pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (h1 : pair_forest_trace.late_append r1 s op = ok (.Ok a1))
    (h2 : pair_forest_trace.late_append r2 s op = ok (.Ok a2)) :
    a1 = a2 := by
  unfold pair_forest_trace.late_append at h1 h2
  split at h1
  · cases Result.ok_injective h1
  · split at h2
    · cases Result.ok_injective h2
    · obtain ⟨e1, he1, h1⟩ := I1.bind_returns _ _ _ h1
      obtain ⟨e2, he2, h2⟩ := I1.bind_returns _ _ _ h2
      have : e1 = e2 := Result.ok_injective (he1.symm.trans he2); subst this
      obtain ⟨t1, ht1, h1⟩ := I1.bind_returns _ _ _ h1
      obtain ⟨t2, ht2, h2⟩ := I1.bind_returns _ _ _ h2
      have : t1 = t2 := Result.ok_injective (ht1.symm.trans ht2); subst this
      obtain ⟨m1, hm1, h1⟩ := I1.bind_returns _ _ _ h1
      obtain ⟨m2, hm2, h2⟩ := I1.bind_returns _ _ _ h2
      have : m1 = m2 := Result.ok_injective (hm1.symm.trans hm2); subst this
      obtain ⟨cf1, hcf1, h1⟩ := I1.bind_returns _ _ _ h1
      obtain ⟨cf2, hcf2, h2⟩ := I1.bind_returns _ _ _ h2
      have : cf1 = cf2 := Result.ok_injective (hcf1.symm.trans hcf2); subst this
      cases cf1 with
      | Break res =>
        cases res with
        | Ok x => exact Never.casesOn _ x
        | Err e =>
          simp only at h1
          obtain ⟨_, _, h1⟩ := I1.bind_returns _ _ _ h1
          cases Result.ok_injective h1
      | Continue tree =>
        obtain ⟨ap1, hap1, h1⟩ := I1.bind_returns _ _ _ h1
        obtain ⟨ap2, hap2, h2⟩ := I1.bind_returns _ _ _ h2
        have : ap1 = ap2 := Result.ok_injective (hap1.symm.trans hap2); subst this
        obtain ⟨mp1, hmp1, h1⟩ := I1.bind_returns _ _ _ h1
        obtain ⟨mp2, hmp2, h2⟩ := I1.bind_returns _ _ _ h2
        have : mp1 = mp2 := Result.ok_injective (hmp1.symm.trans hmp2); subst this
        obtain ⟨cf3, hcf3, h1⟩ := I1.bind_returns _ _ _ h1
        obtain ⟨cf4, hcf4, h2⟩ := I1.bind_returns _ _ _ h2
        have : cf3 = cf4 := Result.ok_injective (hcf3.symm.trans hcf4); subst this
        cases cf3 with
        | Break res =>
          cases res with
          | Ok x => exact Never.casesOn _ x
          | Err e =>
            simp only at h1
            obtain ⟨_, _, h1⟩ := I1.bind_returns _ _ _ h1
            cases Result.ok_injective h1
        | Continue nr =>
          rcases nr with ⟨next, receipt⟩
          obtain ⟨ar1, _, h1⟩ := I1.bind_returns _ _ _ h1
          obtain ⟨ar2, _, h2⟩ := I1.bind_returns _ _ _ h2
          obtain ⟨ne1, _, h1⟩ := I1.bind_returns _ _ _ h1
          obtain ⟨ne2, _, h2⟩ := I1.bind_returns _ _ _ h2
          cases ne1 with
          | true => cases Result.ok_injective h1
          | false =>
            cases ne2 with
            | true => cases Result.ok_injective h2
            | false =>
              have hEq1 := core.result.Result.Ok.inj (Result.ok_injective h1)
              have hEq2 := core.result.Result.Ok.inj (Result.ok_injective h2)
              exact hEq1.symm.trans hEq2

private theorem compile_forest_public_statement_eq
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (lane_anchor : Digest) (snapshot : Snapshot) (c : I1.Compilation)
    (hrec_none : pub.recipient_commitment = none)
    (h : compile_forest_from_copies input out_value none change pub lane_anchor snapshot = ok (.Ok c)) :
    c.public_statement.live_snapshot = snapshot ∧
    ∃ records op,
      CopyRecords.new input out_value none change snapshot pub.asset = ok records ∧
      CopyRecords.output_pair records = ok op ∧
      pair_forest_trace.late_append records snapshot op = ok (.Ok c.public_statement.candidate_afterstate) := by
  unfold compile_forest_from_copies at h
  obtain ⟨records, hrec, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sel, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨inl, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨ne1, _, h⟩ := I1.bind_returns _ _ _ h
  cases ne1 with
  | true => cases Result.ok_injective h
  | false =>
    obtain ⟨p1, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨rld, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨rldm, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, _, h⟩ := I1.bind_returns _ _ _ h
    cases cf1 with
    | Break res =>
      cases res with
      | Ok x => exact Never.casesOn _ x
      | Err e =>
        simp only at h
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h; cases Result.ok_injective h
    | Continue ld =>
      obtain ⟨ne2, _, h⟩ := I1.bind_returns _ _ _ h
      cases ne2 with
      | true => cases Result.ok_injective h
      | false =>
        obtain ⟨p21, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨ne3, _, h⟩ := I1.bind_returns _ _ _ h
        cases ne3 with
        | true => cases Result.ok_injective h
        | false =>
          obtain ⟨nf1, _, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨ne4, _, h⟩ := I1.bind_returns _ _ _ h
          cases ne4 with
          | true => cases Result.ok_injective h
          | false =>
            obtain ⟨nf2, _, h⟩ := I1.bind_returns _ _ _ h
            obtain ⟨ne5, _, h⟩ := I1.bind_returns _ _ _ h
            cases ne5 with
            | true => cases Result.ok_injective h
            | false =>
              obtain ⟨ch1, _, h⟩ := I1.bind_returns _ _ _ h
              rw [hrec_none] at h
              obtain ⟨ne6, _, h⟩ := I1.bind_returns _ _ _ h
              cases ne6 with
              | true => cases Result.ok_injective h
              | false =>
                obtain ⟨r2, _, h⟩ := I1.bind_returns _ _ _ h
                obtain ⟨r3, _, h⟩ := I1.bind_returns _ _ _ h
                obtain ⟨cf2, _, h⟩ := I1.bind_returns _ _ _ h
                cases cf2 with
                | Break res =>
                  cases res with
                  | Ok x => exact Never.casesOn _ x
                  | Err e =>
                    simp only at h
                    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h; cases Result.ok_injective h
                | Continue _ =>
                  obtain ⟨op, hop, h⟩ := I1.bind_returns _ _ _ h
                  obtain ⟨rla, hrla, h⟩ := I1.bind_returns _ _ _ h
                  obtain ⟨cf3, hcf3, h⟩ := I1.bind_returns _ _ _ h
                  cases rla with
                  | Err e =>
                    have : cf3 = .Break (.Err e) := (Result.ok_injective hcf3).symm; subst cf3
                    simp only at h
                    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h; cases Result.ok_injective h
                  | Ok after =>
                    have : cf3 = .Continue after := (Result.ok_injective hcf3).symm; subst cf3
                    obtain ⟨noncan, _, h⟩ := I1.bind_returns _ _ _ h
                    cases noncan with
                    | true => cases Result.ok_injective h
                    | false =>
                      obtain ⟨p24, _, h⟩ := I1.bind_returns _ _ _ h
                      obtain ⟨ne7, _, h⟩ := I1.bind_returns _ _ _ h
                      cases ne7 with
                      | true => cases Result.ok_injective h
                      | false =>
                        obtain ⟨ob, _, h⟩ := I1.bind_returns _ _ _ h
                        cases ob with
                        | none => cases Result.ok_injective h
                        | some banks =>
                          obtain ⟨vr, _, h⟩ := I1.bind_returns _ _ _ h
                          obtain ⟨cf4, _, h⟩ := I1.bind_returns _ _ _ h
                          cases cf4 with
                          | Break res =>
                            cases res with
                            | Ok x => exact Never.casesOn _ x
                            | Err e =>
                              simp only at h
                              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h; cases Result.ok_injective h
                          | Continue _ =>
                            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
                            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
                            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
                            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
                            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
                            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
                            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
                            have hcEq := core.result.Result.Ok.inj (Result.ok_injective h)
                            subst hcEq
                            exact ⟨rfl, records, op, hrec, hop, hrla⟩

/-- Bundle of a genuine frozen-release compiled withdrawal at arbitrary `(sk, salt : Key)`. -/
structure RealCompiledWithdrawal (std : StdRows3) (sk salt : Key) where
  empty : Array Digest 21#usize
  hempty : pair_trace.pair_empty_roots = ok empty
  p : payment_relation.PoolV1WithdrawalPublicV1
  w : PoolV1PairForestWithdrawalWitnessV1
  ctx : Context
  s : Snapshot
  compiled : I1.Compilation
  records : CopyRecords
  hRec : CopyRecords.new w.input 1#u32 none w.change s 0#u32 = ok records
  hCompile : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok compiled)
  hSk : w.input.pair.nullifier_key = wordsOf sk
  hSalt : w.input.pair.salt = wordsOf salt
  hSnap : s = mkInitialSnapshot5 empty
  hPool : p.pool = oneBytes32
  hDom : p.deployment_domain = oneBytes32
  hAncSeq : p.anchor_sequence = 0#u64
  hAsset : p.asset_id = 0#u32
  hAmt : p.amount = 1#u32
  hDest : p.destination_token_account = oneBytes32
  hFee : p.fee_amount = 0#u32
  hFeePay : p.fee_payout_token_account = stmtZeroBinding
  hDeliv : p.delivery_digest = stmtZeroBinding
  hAncCanon : DigCanon p.anchor_root
  hChgCanon : DigCanon p.change_commitment
  hAncDigest : CopyRecords.path_digest records 24#usize = ok p.anchor_root
  hChgDigest : CopyRecords.change records = ok p.change_commitment
  hInLeaf : ∃ in_leaf, input_leaf_r records.w records.p = ok in_leaf ∧ DigCanon in_leaf
  hSibsCanon : ∀ j < 24, ((records.w.sibs[j]!)[7]!).val < I2.pM25
  hRecBits : records.w.bits = (records.w.bits)
  hWInput : w.input = mkBaseInput5 sk salt 1#u32 (Classical.choose hInLeaf) (mkFrontier5 empty)
  hWChg : w.change = { owner_key := zeroDigest, salt := zeroDigest, value := 0#u32 }

private theorem records_bits_eq_of_same_dirs
    (sk1 sk2 salt : Key) (in1 in2 : Digest) (sibs : Array Digest 20#usize)
    (chg : payment_relation.PoolV1OutputNoteWitnessV1) (snap : Snapshot)
    (r1 r2 : CopyRecords)
    (h1 : CopyRecords.new (mkBaseInput5 sk1 salt 1#u32 in1 sibs) 1#u32 none chg snap 0#u32 = ok r1)
    (h2 : CopyRecords.new (mkBaseInput5 sk2 salt 1#u32 in2 sibs) 1#u32 none chg snap 0#u32 = ok r2) :
    r1.w.bits = r2.w.bits ∧ r1.w.sibs = r2.w.sibs := by
  unfold CopyRecords.new at h1 h2
  obtain ⟨⟨w1, p1⟩, hr1, hk1⟩ := I1.bind_returns _ _ _ h1
  obtain ⟨⟨w2, p2⟩, hr2, hk2⟩ := I1.bind_returns _ _ _ h2
  have heq1 : r1 = { w := w1, p := p1 } := (Result.ok_injective hk1).symm
  have heq2 : r2 = { w := w2, p := p2 } := (Result.ok_injective hk2).symm
  subst heq1; subst heq2
  unfold pair_forest_copy_builder.records at hr1 hr2
  simp only [mkBaseInput5] at hr1 hr2
  obtain ⟨o1, ho1, hr1⟩ := I1.bind_returns _ _ _ hr1
  obtain ⟨o2, ho2, hr2⟩ := I1.bind_returns _ _ _ hr2
  have hoEq : o1 = o2 := by
    have ha : o1 = zeroDigest := (Result.ok_injective (by simpa using ho1)).symm
    have hb : o2 = zeroDigest := (Result.ok_injective (by simpa using ho2)).symm
    exact ha.trans hb.symm
  subst hoEq
  obtain ⟨bs1, hbs1, hr1⟩ := I1.bind_returns _ _ _ hr1
  obtain ⟨bs2, hbs2, hr2⟩ := I1.bind_returns _ _ _ hr2
  have hbsEq : bs1 = bs2 := Result.ok_injective (hbs1.symm.trans hbs2)
  subst hbsEq
  obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1
  obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
  simp only [raw_ok, bind_ok] at hr1 hr2
  obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1
  obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
  obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1
  obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
  simp only [lift, bind_ok] at hr1 hr2
  obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1
  obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
  obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1
  obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
  obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1
  obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
  have hEq1 := Result.ok_injective hr1
  have hEq2 := Result.ok_injective hr2
  cases hEq1; cases hEq2
  exact ⟨rfl, rfl⟩

/-- Construct a genuine frozen-release compiled withdrawal for ANY `(sk, salt : Key)`
from `std : StdRows3` alone. -/
theorem realWithdrawal_exists (std : StdRows3) (sk salt : Key) :
    Nonempty (RealCompiledWithdrawal std sk salt) := by
  obtain ⟨empty, hempty, hempty_can⟩ := pair_empty_roots_ok std.platformW
  obtain ⟨in_leaf, hin_leaf, hin_leaf_can⟩ :=
    input_leaf_r_ok std.platformW (protoRW_key sk salt 1#u32 0#u32) (protoRP false)
      (protoRW_key_canon sk salt 1#u32 0#u32 false (by decide) (by decide))
  let snap0 : Snapshot := mkInitialSnapshot5 empty
  let ctx0 : Context := mkBaseContext5
  let chg0 : payment_relation.PoolV1OutputNoteWitnessV1 :=
    { owner_key := zeroDigest, salt := zeroDigest, value := 0#u32 }
  let w0 : PoolV1PairForestWithdrawalWitnessV1 :=
    { input := mkBaseInput5 sk salt 1#u32 in_leaf (mkFrontier5 empty), change := chg0 }
  have hwcanon : Compile.WitnessCanonical w0.input none w0.change snap0 0#u32 :=
    ⟨wordsOf_tail sk, wordsOf_tail salt, digestTail_of_digCanon in_leaf hin_leaf_can,
     zeroDigest_tail5,
     (by dsimp only [w0, mkBaseInput5]; unfold aspis_core.field.M31.ZERO aspis_core.field.P; decide),
     (by dsimp only [w0, mkBaseInput5]; unfold aspis_core.field.M31.ZERO aspis_core.field.P; decide),
     ⟨zeroDigest_tail5, zeroDigest_tail5⟩,
     hempty_can 20 (Nat.zero_le _) (by decide),
     (by unfold aspis_core.field.P; decide), trivial,
     mkFrontier5_canon empty hempty_can, repeat_zeroDigest_tail5, mkFrontier5_canon empty hempty_can⟩
  obtain ⟨records0, hrec0⟩ := copy_records_new_ok std.platformW w0.input 1#u32 none w0.change snap0 0#u32
  have hspec0 := copy_records_new_spec std.platformW w0.input 1#u32 none w0.change snap0 0#u32
    records0 empty hrec0 hempty hempty_can hwcanon
    (by change (1#u32).val < I2.pM25; decide) (by decide) (by change (0#u32).val < I2.pM25; decide)
  obtain ⟨nf0, _, hnf0_fn, hnf0_can⟩ := copy_records_nullifier_eq_fn3 std.platformW
    std.chunks w0.input 1#u32 none w0.change snap0 0#u32 records0 empty hspec0
    (wordsOf_digCanon sk) (wordsOf_digCanon salt)
  obtain ⟨chg_c0, hchg_c0, hchg_c0_can⟩ := copy_records_change_ok std.platformW
    records0 hspec0.canon
  obtain ⟨anc0, hanc0, hanc0_can⟩ := copy_records_path_digest_ok std.platformW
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
      leaf_wf := baseInput_pairLeafWF5 in_leaf (digestTail_of_digCanon in_leaf hin_leaf_can),
      selected_spendable := fun h => Bool.noConfusion h,
      pool_nonzero := oneBytes32_ne_zero5,
      domain_nonzero := oneBytes32_ne_zero5,
      sequence_bound := (by change (0#u64).val ≤ 1048576; decide),
      nullifier_canon := digestTail_of_digCanon nf0 hnf0_can,
      amount_nonzero := (by change 1#u32 ≠ 0#u32; decide),
      amount_bound := (by change ¬ (1#u32 ≥ 1073741824#u32); decide),
      destination_nonzero := oneBytes32_ne_zero5,
      change_commit_canon := hchg_c0_can,
      bind_pool := rfl,
      bind_domain := rfl,
      bind_seq := rfl,
      bind_asset := rfl,
      unspent := (by rw [show ctx0.spent_nullifiers = emptySpentSlice5 from rfl, emptySpentSlice5_val]; simp),
      input_nonzero := (by change 1#u32 ≠ 0#u32; decide),
      input_bound := (by change ¬ (1#u32 ≥ 1073741824#u32); decide),
      index_bound := (by change ¬ (0#u32 ≥ 1048576#u32); decide),
      snap_pool := rfl,
      snap_domain := rfl,
      change_bound := (by change ¬ (0#u32 ≥ 1073741824#u32); decide),
      fee_valid := stmt_validate_fee_zero,
      conservation := (by change (1#u32).val + (0#u32).val + (0#u32).val = (1#u32).val; decide) }
  have hleaf_eq : input_leaf_r records0.w records0.p = ok in_leaf := by
    rw [input_leaf_r_indep5 records0.w (protoRW_key sk salt 1#u32 0#u32) records0.p (protoRP false)
      hspec0.sk_eq hspec0.in_val_eq hspec0.salt_eq hspec0.asset_eq]
    exact hin_leaf
  have hm : WithdrawalInputsMatch p0 w0 snap0 :=
    { input_leaf_matches := fun records d hrec hd => by
        have hreq : records = records0 := Result.ok_injective (hrec.symm.trans hrec0)
        subst hreq
        have hcopy_eq : CopyRecords.input_leaf records = ok in_leaf := by
          unfold CopyRecords.input_leaf
          rw [hleaf_eq, bind_ok, digest_eq_ok_self]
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
        exact ⟨rfl, fun l hl => mkFrontier5_get empty l hl⟩ }
  obtain ⟨compiled, hComp⟩ := withdrawal_compile_at_witness5 std p0 w0 ctx0 snap0 hwf_outer hm
  have hInLeafEx : ∃ il, input_leaf_r records0.w records0.p = ok il ∧ DigCanon il :=
    ⟨in_leaf, hleaf_eq, hin_leaf_can⟩
  have hChooseInLeaf : Classical.choose hInLeafEx = in_leaf :=
    Result.ok_injective ((Classical.choose_spec hInLeafEx).1.symm.trans hleaf_eq)
  exact ⟨{
    empty := empty
    hempty := hempty
    p := p0
    w := w0
    ctx := ctx0
    s := snap0
    compiled := compiled
    records := records0
    hRec := hrec0
    hCompile := hComp
    hSk := rfl
    hSalt := rfl
    hSnap := rfl
    hPool := rfl
    hDom := rfl
    hAncSeq := rfl
    hAsset := rfl
    hAmt := rfl
    hDest := rfl
    hFee := rfl
    hFeePay := rfl
    hDeliv := rfl
    hAncCanon := digCanon_of_digestTail _ hanc0_can
    hChgCanon := digCanon_of_digestTail _ hchg_c0_can
    hAncDigest := hanc0
    hChgDigest := hchg_c0
    hInLeaf := hInLeafEx
    hSibsCanon := fun j hj => hspec0.canon.sibs j hj 7 (by decide)
    hRecBits := rfl
    hWInput := by rw [hChooseInLeaf]
    hWChg := rfl }⟩

/-- Canonical chosen real compiled withdrawal at `(sk, salt : Key)`. -/
def realWithdrawal (std : StdRows3) (sk salt : Key) : RealCompiledWithdrawal std sk salt :=
  Classical.choice (realWithdrawal_exists std sk salt)

/-- Standard prover-model effects record matching `theoremB5_unified`'s hypotheses. -/
private def defaultState5 : AspisV8R19.SourceDuplexStep.State :=
  fun _ => 0

def realEffects5 : PTOP.R2L.Compile.SourceEffects :=
  { allocateWeights := fun _ _ => true
    allocateEvaluation := fun _ => true
    data := fun _ =>
      { variant := 0
        witness := []
        coins := (defaultState5, fun _ => (defaultState5, defaultState5))
        encoder := fun _ _ _ _ => ⟨List.replicate 480 0, by simp⟩
        available := fun _ => true
        store := [] }
    history := { table := fun _ => none, log := [], replies := [] }
    earlyGuard := realModelEarlyGuard
    traceGuard := realModelTraceGuard
    guard4 := fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch
    store := []
    mu := walletMu
    nu := walletNu }

/-- **Genuine frozen-release `CompiledPayment`** for arbitrary `(sk, salt : Key)` (ZERO stub). -/
def realCompiledPayment (std : StdRows3) (sk salt : Key) : CompiledPayment :=
  let rw := realWithdrawal std sk salt
  { payment := .Withdrawal rw.p
    compiled := rw.compiled
    effects := realEffects5 }

/-! ## 4. Proved Properties of `realCompiledPayment` (Discharging `hreturned` and Refuting `witnessImpossible`) -/

/-- `I3.CompileReturn32` is **PROVED** directly from `std : StdRows3` (no free `hreturned`). -/
theorem realCompiledPayment_compileReturn32 (std : StdRows3) (sk salt : Key) :
    I3.CompileReturn32 (realCompiledPayment std sk salt).payment
      (realCompiledPayment std sk salt).compiled := by
  let rw := realWithdrawal std sk salt
  exact ⟨rw.w, rw.ctx, rw.s, rw.hCompile⟩

/-- Column 8 of the real compiled trace has length **1,024** (defeating `AuditB4Indep.witnessImpossible`). -/
theorem realCompiledPayment_col8_length (std : StdRows3) (sk salt : Key) :
    ((realCompiledPayment std sk salt).compiled.semantic_c1.c1.val[8]!).val.length = 1024 := by
  let rw := realWithdrawal std sk salt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lane, hcopy⟩ :=
    compile_withdrawal_checks rw.p rw.w rw.ctx rw.s rw.compiled rw.hCompile
  obtain ⟨_, _, _, _, _, cols⟩ := CpTrace.compile_forest_extract _ _ _ _ _ lane _ rw.compiled hcopy
  exact (cols 8 (by decide)).1

/-- `traceInputKey` equals `sk` on the real compiled trace. -/
theorem realCompiledPayment_traceInputKey (std : StdRows3) (sk salt : Key) :
    traceInputKey (realCompiledPayment std sk salt).compiled = sk := by
  let rw := realWithdrawal std sk salt
  have hFrom : CompiledFromInput (.Withdrawal rw.p) rw.compiled rw.w.input :=
    ⟨rw.w, rw.ctx, rw.s, rfl, rw.hCompile⟩
  have hTr := (compiledInput_trace (.Withdrawal rw.p) rw.compiled rw.w.input hFrom).1
  rw [rw.hSk, absDigestPA_wordsOf] at hTr
  exact hTr

/-- `traceInputSalt` equals `salt` on the real compiled trace. -/
theorem realCompiledPayment_traceInputSalt (std : StdRows3) (sk salt : Key) :
    traceInputSalt (realCompiledPayment std sk salt).compiled = salt := by
  let rw := realWithdrawal std sk salt
  have hFrom : CompiledFromInput (.Withdrawal rw.p) rw.compiled rw.w.input :=
    ⟨rw.w, rw.ctx, rw.s, rfl, rw.hCompile⟩
  have hTr := (compiledInput_trace (.Withdrawal rw.p) rw.compiled rw.w.input hFrom).2
  rw [rw.hSalt, absDigestPA_wordsOf] at hTr
  exact hTr

private theorem copyRecords_new_inv
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (rec : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (chg : payment_relation.PoolV1OutputNoteWitnessV1)
    (snap : Snapshot) (asset : aspis_core.field.M31) (cr : CopyRecords)
    (h : CopyRecords.new input out_value rec chg snap asset = ok cr) :
    pair_forest_copy_builder.records input out_value rec chg snap asset = ok (cr.w, cr.p) := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w, p⟩, hwp, hok⟩ := I1.bind_returns _ _ _ h
  have hEq : ({ w := w, p := p } : CopyRecords) = cr := Result.ok_injective hok
  cases cr
  have hw : w = _ := congrArg CopyRecords.w hEq
  have hp : p = _ := congrArg CopyRecords.p hEq
  subst hw; subst hp
  exact hwp

private theorem realWithdrawal_same_change (std : StdRows3) (sk1 sk2 salt : Key) :
    (realWithdrawal std sk1 salt).p.change_commitment =
    (realWithdrawal std sk2 salt).p.change_commitment := by
  let r1 := realWithdrawal std sk1 salt
  let r2 := realWithdrawal std sk2 salt
  have hChg1 : change_dr r1.records.w r1.records.p = ok r1.p.change_commitment := by
    have hc := r1.hChgDigest
    unfold CopyRecords.change at hc
    obtain ⟨d, hd, hEq⟩ := I1.bind_returns _ _ _ hc
    have : d = r1.p.change_commitment := Result.ok_injective (by rw [digest_eq_ok_self] at hEq; exact hEq)
    subst this; exact hd
  have hChg2 : change_dr r2.records.w r2.records.p = ok r2.p.change_commitment := by
    have hc := r2.hChgDigest
    unfold CopyRecords.change at hc
    obtain ⟨d, hd, hEq⟩ := I1.bind_returns _ _ _ hc
    have : d = r2.p.change_commitment := Result.ok_injective (by rw [digest_eq_ok_self] at hEq; exact hEq)
    subst this; exact hd
  have hF1 := records_facts r1.w.input 1#u32 none r1.w.change r1.s 0#u32 r1.records.w r1.records.p
    (copyRecords_new_inv _ _ _ _ _ _ _ r1.hRec)
  have hF2 := records_facts r2.w.input 1#u32 none r2.w.change r2.s 0#u32 r2.records.w r2.records.p
    (copyRecords_new_inv _ _ _ _ _ _ _ r2.hRec)
  have hA1 := (change_dr_abs r1.records.w r1.records.p r1.p.change_commitment hChg1).2
  have hA2 := (change_dr_abs r2.records.w r2.records.p r2.p.change_commitment hChg2).2
  apply absDigestPA_inj_of_canon r1.hChgCanon r2.hChgCanon
  rw [hA1, hA2, hF1.2.2.2.2.2.1, hF1.2.2.1, hF1.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.2.1,
    hF2.2.2.2.2.2.1, hF2.2.2.1, hF2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.2.2.1,
    r1.hWChg, r2.hWChg]

private theorem realWithdrawal_same_anchor_of_ownerKey (std : StdRows3) (sk1 sk2 salt : Key)
    (hOwn : R0P.ownerKey sk1 = R0P.ownerKey sk2) :
    (realWithdrawal std sk1 salt).p.anchor_root =
    (realWithdrawal std sk2 salt).p.anchor_root := by
  let r1 := realWithdrawal std sk1 salt
  let r2 := realWithdrawal std sk2 salt
  have hEmpEq : r1.empty = r2.empty := Result.ok_injective (r1.hempty.symm.trans r2.hempty)
  have hSnapEq : r1.s = r2.s := by rw [r1.hSnap, r2.hSnap, hEmpEq]
  have hF1 := records_facts r1.w.input 1#u32 none r1.w.change r1.s 0#u32 r1.records.w r1.records.p
    (copyRecords_new_inv _ _ _ _ _ _ _ r1.hRec)
  have hF2 := records_facts r2.w.input 1#u32 none r2.w.change r2.s 0#u32 r2.records.w r2.records.p
    (copyRecords_new_inv _ _ _ _ _ _ _ r2.hRec)
  obtain ⟨il1, hil1, hil1_can⟩ := r1.hInLeaf
  obtain ⟨il2, hil2, hil2_can⟩ := r2.hInLeaf
  have hIl1Abs := (note_digest_r_input_abs r1.records.w r1.records.p il1 hil1).2
  have hIl2Abs := (note_digest_r_input_abs r2.records.w r2.records.p il2 hil2).2
  have hIlEq : absDigestPA il1 = absDigestPA il2 := by
    have hv1 : r1.w.input.pair.value = 1#u32 := by rw [r1.hWInput]; rfl
    have hv2 : r2.w.input.pair.value = 1#u32 := by rw [r2.hWInput]; rfl
    simp only [hIl1Abs, hIl2Abs,
      hF1.2.2.2.1, hF1.1, hF1.2.2.2.2.2.2.2.2.2.1, hF1.2.2.2.2.1,
      hF2.2.2.2.1, hF2.1, hF2.2.2.2.2.2.2.2.2.2.1, hF2.2.2.2.2.1,
      r1.hSk, r2.hSk, r1.hSalt, r2.hSalt, hv1, hv2,
      absDigestPA_wordsOf, hOwn]
  have hTree1 : tree_cur_r r1.records.w r1.records.p 24#usize = ok r1.p.anchor_root := by
    have ha := r1.hAncDigest
    unfold CopyRecords.path_digest at ha
    obtain ⟨d, hd, hEq⟩ := I1.bind_returns _ _ _ ha
    have : d = r1.p.anchor_root := Result.ok_injective (by rw [digest_eq_ok_self] at hEq; exact hEq)
    subst this; exact hd
  have hTree2 : tree_cur_r r2.records.w r2.records.p 24#usize = ok r2.p.anchor_root := by
    have ha := r2.hAncDigest
    unfold CopyRecords.path_digest at ha
    obtain ⟨d, hd, hEq⟩ := I1.bind_returns _ _ _ ha
    have : d = r2.p.anchor_root := Result.ok_injective (by rw [digest_eq_ok_self] at hEq; exact hEq)
    subst this; exact hd
  have hAnc1Abs := (tree_cur_r_abs r1.records.w r1.records.p il1 hil1 (hil1_can 7 (by decide))
    r1.hSibsCanon 24 24#usize rfl (le_refl 24) r1.p.anchor_root hTree1).2
  have hAnc2Abs := (tree_cur_r_abs r2.records.w r2.records.p il2 hil2 (hil2_can 7 (by decide))
    r2.hSibsCanon 24 24#usize rfl (le_refl 24) r2.p.anchor_root hTree2).2
  have hRec1' : CopyRecords.new (mkBaseInput5 sk1 salt 1#u32 (Classical.choose r1.hInLeaf) (mkFrontier5 r1.empty))
      1#u32 none { owner_key := zeroDigest, salt := zeroDigest, value := 0#u32 } r1.s 0#u32 = ok r1.records := by
    rw [← r1.hWInput, ← r1.hWChg]; exact r1.hRec
  have hRec2' : CopyRecords.new (mkBaseInput5 sk2 salt 1#u32 (Classical.choose r2.hInLeaf) (mkFrontier5 r1.empty))
      1#u32 none { owner_key := zeroDigest, salt := zeroDigest, value := 0#u32 } r1.s 0#u32 = ok r2.records := by
    rw [hEmpEq, hSnapEq, ← r2.hWInput, ← r2.hWChg]; exact r2.hRec
  have ⟨hBitsEq, hSibsEq⟩ := records_bits_eq_of_same_dirs sk1 sk2 salt
    (Classical.choose r1.hInLeaf) (Classical.choose r2.hInLeaf) (mkFrontier5 r1.empty)
    { owner_key := zeroDigest, salt := zeroDigest, value := 0#u32 } r1.s r1.records r2.records hRec1' hRec2'
  have hPathEq : pathOfRW r1.records.w = pathOfRW r2.records.w := by
    funext i; unfold pathOfRW; rw [hBitsEq, hSibsEq]
  apply absDigestPA_inj_of_canon r1.hAncCanon r2.hAncCanon
  rw [hAnc1Abs, hAnc2Abs, hIlEq, hPathEq]

private theorem realWithdrawal_same_public_statement (std : StdRows3) (sk1 sk2 salt : Key) :
    (realWithdrawal std sk1 salt).compiled.public_statement =
    (realWithdrawal std sk2 salt).compiled.public_statement := by
  let r1 := realWithdrawal std sk1 salt
  let r2 := realWithdrawal std sk2 salt
  have hEmpEq : r1.empty = r2.empty := Result.ok_injective (r1.hempty.symm.trans r2.hempty)
  have hSnapEq : r1.s = r2.s := by rw [r1.hSnap, r2.hSnap, hEmpEq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lane1, hcopy1⟩ :=
    compile_withdrawal_checks r1.p r1.w r1.ctx r1.s r1.compiled r1.hCompile
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lane2, hcopy2⟩ :=
    compile_withdrawal_checks r2.p r2.w r2.ctx r2.s r2.compiled r2.hCompile
  obtain ⟨hLive1, rec1, op1, hRec1, hOp1, hLate1⟩ :=
    compile_forest_public_statement_eq r1.w.input r1.p.amount r1.w.change _ lane1 r1.s r1.compiled rfl hcopy1
  obtain ⟨hLive2, rec2, op2, hRec2, hOp2, hLate2⟩ :=
    compile_forest_public_statement_eq r2.w.input r2.p.amount r2.w.change _ lane2 r2.s r2.compiled rfl hcopy2
  rw [r1.hAmt, r1.hAsset] at hRec1
  rw [r2.hAmt, r2.hAsset] at hRec2
  have hRec1Eq : rec1 = r1.records := Result.ok_injective (hRec1.symm.trans r1.hRec)
  have hRec2Eq : rec2 = r2.records := Result.ok_injective (hRec2.symm.trans r2.hRec)
  subst hRec1Eq; subst hRec2Eq
  have hChg1 : change_dr r1.records.w r1.records.p = ok r1.p.change_commitment := by
    have hc := r1.hChgDigest
    unfold CopyRecords.change at hc
    obtain ⟨d, hd, hEq⟩ := I1.bind_returns _ _ _ hc
    have : d = r1.p.change_commitment := Result.ok_injective (by rw [digest_eq_ok_self] at hEq; exact hEq)
    subst this; exact hd
  have hChg2 : change_dr r2.records.w r2.records.p = ok r2.p.change_commitment := by
    have hc := r2.hChgDigest
    unfold CopyRecords.change at hc
    obtain ⟨d, hd, hEq⟩ := I1.bind_returns _ _ _ hc
    have : d = r2.p.change_commitment := Result.ok_injective (by rw [digest_eq_ok_self] at hEq; exact hEq)
    subst this; exact hd
  have hOp1r : out_pair_r r1.records.w r1.records.p = ok op1 := by
    unfold CopyRecords.output_pair at hOp1
    obtain ⟨d, hd, hEq⟩ := I1.bind_returns _ _ _ hOp1
    have : d = op1 := Result.ok_injective (by rw [digest_eq_ok_self] at hEq; exact hEq)
    subst this; exact hd
  have hOp2r : out_pair_r r2.records.w r2.records.p = ok op2 := by
    unfold CopyRecords.output_pair at hOp2
    obtain ⟨d, hd, hEq⟩ := I1.bind_returns _ _ _ hOp2
    have : d = op2 := Result.ok_injective (by rw [digest_eq_ok_self] at hEq; exact hEq)
    subst this; exact hd
  have hTr1 : r1.records.p.transfer = false :=
    (records_facts r1.w.input 1#u32 none r1.w.change r1.s 0#u32 r1.records.w r1.records.p
      (copyRecords_new_inv _ _ _ _ _ _ _ r1.hRec)).2.2.2.2.2.2.2.2.1
  have hTr2 : r2.records.p.transfer = false :=
    (records_facts r2.w.input 1#u32 none r2.w.change r2.s 0#u32 r2.records.w r2.records.p
      (copyRecords_new_inv _ _ _ _ _ _ _ r2.hRec)).2.2.2.2.2.2.2.2.1
  have ⟨hOp1Can, hOp1Abs⟩ := out_pair_r_withdrawal_abs r1.records.w r1.records.p r1.p.change_commitment op1
    hTr1 hChg1 hOp1r
  have ⟨hOp2Can, hOp2Abs⟩ := out_pair_r_withdrawal_abs r2.records.w r2.records.p r2.p.change_commitment op2
    hTr2 hChg2 hOp2r
  have hChgEq := realWithdrawal_same_change std sk1 sk2 salt
  have hOpEq : op1 = op2 := absDigestPA_inj_of_canon hOp1Can hOp2Can (by rw [hOp1Abs, hOp2Abs, hChgEq])
  subst hOpEq
  rw [← hSnapEq] at hLate2
  have hAfterEq := late_append_indep_records r1.records r2.records r1.s op1 _ _ hLate1 hLate2
  cases hps1 : r1.compiled.public_statement with
  | mk ls1 ca1 =>
    cases hps2 : r2.compiled.public_statement with
    | mk ls2 ca2 =>
      rw [hps1] at hLive1 hAfterEq
      rw [hps2] at hLive2 hAfterEq
      dsimp only at hLive1 hLive2 hAfterEq
      rw [hLive1, hLive2, hSnapEq, hAfterEq]

/-- **Key factoring on the real frozen-release compiler**:
Whenever `R0P.ownerKey sk1 = R0P.ownerKey sk2`, the nullifier-erased typed public statement
`erase (typed (realCompiledPayment std sk salt)) (some 0)` is IDENTICAL. -/
theorem realCompiledPayment_erase_factors_through_ownerKey (std : StdRows3) (sk1 sk2 salt : Key)
    (hOwn : R0P.ownerKey sk1 = R0P.ownerKey sk2) :
    erase (typed (realCompiledPayment std sk1 salt)) (some 0) =
    erase (typed (realCompiledPayment std sk2 salt)) (some 0) := by
  let r1 := realWithdrawal std sk1 salt
  let r2 := realWithdrawal std sk2 salt
  have hAnc := realWithdrawal_same_anchor_of_ownerKey std sk1 sk2 salt hOwn
  have hChg := realWithdrawal_same_change std sk1 sk2 salt
  have hPub := realWithdrawal_same_public_statement std sk1 sk2 salt
  change ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Withdrawal
      { r1.p with nullifier := wordsOf 0 } r1.compiled.public_statement =
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Withdrawal
      { r2.p with nullifier := wordsOf 0 } r2.compiled.public_statement
  rw [hPub]
  congr 1
  cases hp1 : r1.p with
  | mk pool1 dom1 aseq1 anc1 nf1 aid1 amt1 dest1 chg1 fee1 fpay1 deliv1 =>
    cases hp2 : r2.p with
    | mk pool2 dom2 aseq2 anc2 nf2 aid2 amt2 dest2 chg2 fee2 fpay2 deliv2 =>
      have h1p := r1.hPool; have h2p := r2.hPool; rw [hp1] at h1p; rw [hp2] at h2p
      have h1d := r1.hDom; have h2d := r2.hDom; rw [hp1] at h1d; rw [hp2] at h2d
      have h1s := r1.hAncSeq; have h2s := r2.hAncSeq; rw [hp1] at h1s; rw [hp2] at h2s
      have h1a := r1.hAsset; have h2a := r2.hAsset; rw [hp1] at h1a; rw [hp2] at h2a
      have h1m := r1.hAmt; have h2m := r2.hAmt; rw [hp1] at h1m; rw [hp2] at h2m
      have h1t := r1.hDest; have h2t := r2.hDest; rw [hp1] at h1t; rw [hp2] at h2t
      have h1f := r1.hFee; have h2f := r2.hFee; rw [hp1] at h1f; rw [hp2] at h2f
      have h1fp := r1.hFeePay; have h2fp := r2.hFeePay; rw [hp1] at h1fp; rw [hp2] at h2fp
      have h1dl := r1.hDeliv; have h2dl := r2.hDeliv; rw [hp1] at h1dl; rw [hp2] at h2dl
      rw [hp1, hp2] at hAnc hChg
      dsimp only at h1p h2p h1d h2d h1s h2s h1a h2a h1m h2m h1t h2t h1f h2f h1fp h2fp h1dl h2dl hAnc hChg
      simp [h1p, h2p, h1d, h2d, h1s, h2s, h1a, h2a, h1m, h2m, h1t, h2t, h1f, h2f, h1fp, h2fp, h1dl, h2dl,
        hAnc, hChg]

#print axioms realCompiledPayment_compileReturn32
#print axioms realCompiledPayment_col8_length
#print axioms realCompiledPayment_traceInputKey
#print axioms realCompiledPayment_traceInputSalt
#print axioms realCompiledPayment_erase_factors_through_ownerKey

end AspisE2E.TheoremB5.RealCompile
