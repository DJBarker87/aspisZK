import PlatformWord
import CpAlignStage24Codecs
import G37WalletLinkNamed

/-!
# CpAlign Stage 24 Public-Statement Preconditions (`CpAlignStage24Pub`)

Proves `AspisRefine.Join.PublicPre (trPublic pubPA)`,
`TransitionConsistent sp`, `ProverAspis...encode_pool_v1_pair_verified_afterstate_v1`,
and `AspisRefine.Semantic.absPublic (trPublic pubPA) = ok (some pub)`
directly from `hcompile`, `r0.Public.public_bytes = ok (.Ok out)`, and
`WalletHonest20` (for both Transfer and Withdrawal).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open CpLink.VerifyBridge
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14

attribute [local instance] Classical.propDecidable

/-! ## 1. Extraction Helpers (`forest_snapshot_root_canon`, `late_append_index_facts`, `pubCanon_of_x1_public_bytes`) -/

private theorem bind_returns_prod {α β γ : Type} (m : Result (α × β)) (f : α → β → Result γ) (z : γ)
    (h : (do let (a, b) ← m; f a b) = ok z) : ∃ a b, m = ok (a, b) ∧ f a b = ok z := by
  obtain ⟨⟨a, b⟩, hm, hf⟩ := I1.bind_returns m (fun (p : α × β) => f p.1 p.2) z h
  exact ⟨a, b, hm, hf⟩

private theorem bind_statement_common {β : Type} (a₁ a₂ : Array U8 32#usize)
    (a₃ : U64) (a₄ a₅ : Array AspisX1.aspis_core.field.M31 8#usize) (a₆ : AspisX1.aspis_core.field.M31)
    (f : Array U8 32#usize → Array U8 32#usize → U64 → Array AspisX1.aspis_core.field.M31 8#usize →
      Array AspisX1.aspis_core.field.M31 8#usize → Result β) :
    (do let (x₁, x₂, x₃, x₄, x₅, _) ← ok (a₁, a₂, a₃, a₄, a₅, a₆); f x₁ x₂ x₃ x₄ x₅) =
      f a₁ a₂ a₃ a₄ a₅ := by
  rw [bind_ok]; rfl

private theorem late_tail_ok
    (t : AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
    (s' : Slice U8)
    (h : AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1
      t (Array.to_slice (Array.repeat 1520#usize 0#u8)) = ok (.Ok (), s'))
    (f : core.result.Result Unit AspisX1.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementErrorV1 →
      Result (core.result.Result Unit AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalFormatErrorV1))
    (hf : f (.Ok ()) = ok (.Ok ())) :
    (let (s, _) := (Array.repeat 1520#usize 0#u8).to_slice_mut
     do let (r4, _) ← AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 t s
        f r4) = ok (.Ok ()) := by
  change (do let (r4, _) ← AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 t (Array.to_slice (Array.repeat 1520#usize 0#u8)); f r4) = ok (.Ok ())
  rw [h, bind_ok]
  exact hf

private theorem forest_digest_canonical_true_s24
    (d : Array ProverAspis.aspis_core.field.M31 8#usize)
    (h : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical d = ok true) :
    ∀ x ∈ d.val, AspisRefine.CanonM31 x := by
  have hlen : d.val.length = 8 := d.property
  have hslen : (Slice.len (Array.to_slice d)).val = 8 := by
    rw [Slice.len_val, Array.length_to_slice]; rfl
  have hfalse : ∀ (i : Usize), i.val ≤ 8 →
      ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop d false i = ok false := by
    intro i hi
    induction hrem : 8 - i.val generalizing i with
    | zero =>
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop.body d false i =
          ok (.done false) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop.body
        simp only [Aeneas.Std.lift, bind_ok]
        have hge : ¬ (i < Slice.len (Array.to_slice d)) := by rw [UScalar.lt_equiv, hslen]; omega
        rw [ite_eq_right hge]
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop
      rw [Aeneas.Std.loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    | succ rem ih =>
      have hilt : i.val < 8 := by omega
      have hilt' : i < Slice.len (Array.to_slice d) := by rw [UScalar.lt_equiv, hslen]; exact hilt
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        simpa using (usize_add_ok_s24 i 1#usize (by simp; omega)).2
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop.body d false i =
          ok (.cont (false, Usize.wrapping_add i 1#usize)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop.body
        simp only [Aeneas.Std.lift, bind_ok]
        rw [ite_eq_left hilt']
        simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok]
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop
      rw [Aeneas.Std.loop.eq_def]; dsimp only; rw [hbody, bind_ok]
      exact ih (Usize.wrapping_add i 1#usize) (by omega) (by omega)
  have haux : ∀ (i : Usize), i.val ≤ 8 →
      ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop d true i = ok true →
      ∀ j, i.val ≤ j → (hj : j < 8) → AspisRefine.CanonM31 (d.val[j]'(by omega)) := by
    intro i hi hl
    induction hrem : 8 - i.val generalizing i with
    | zero => intro j hge hj; omega
    | succ rem ih =>
      have hilt : i.val < 8 := by omega
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop at hl
      rw [Aeneas.Std.loop.eq_def] at hl
      obtain ⟨r, hr, hl⟩ := I1.bind_returns _ _ _ hl
      dsimp only at hr
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop.body at hr
      simp only [Aeneas.Std.lift, bind_ok] at hr
      have hilt' : i < Slice.len (Array.to_slice d) := by rw [UScalar.lt_equiv, hslen]; exact hilt
      rw [ite_eq_left hilt'] at hr
      simp only [↓reduceIte] at hr
      have hidx : Array.index_usize d i = ok (d.val[i.val]'(by omega)) := by
        simp [Array.index_usize, hlen, hilt]
      rw [hidx, bind_ok] at hr
      simp only [bind_tc_eq, bind_ok] at hr
      have hreq := Result.ok_injective hr; subst hreq
      dsimp only at hl
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        simpa using (usize_add_ok_s24 i 1#usize (by simp; omega)).2
      have hlt_i : decide (d.val[i.val]'(by omega) < ProverAspis.aspis_core.field.P) = true := by
        cases hdec : decide (d.val[i.val]'(by omega) < ProverAspis.aspis_core.field.P) with
        | true => rfl
        | false =>
          rw [hdec] at hl
          change ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_digest_canonical_loop
            d false (Usize.wrapping_add i 1#usize) = ok true at hl
          rw [hfalse (Usize.wrapping_add i 1#usize) (by omega)] at hl
          cases Result.ok_injective hl
      have hcan_i : AspisRefine.CanonM31 (d.val[i.val]'(by omega)) := by
        have hltU := of_decide_eq_true hlt_i
        simp only [ProverAspis.aspis_core.field.P, UScalar.lt_equiv, UScalar.ofNatCore_val_eq] at hltU
        exact hltU
      rw [hlt_i] at hl
      have hrest := ih (Usize.wrapping_add i 1#usize) (by omega) hl (by omega)
      intro j hge hj
      by_cases hje : j = i.val
      · subst hje; exact hcan_i
      · exact hrest j (by omega) hj
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  exact haux 0#usize (by decide) h j (Nat.zero_le _) (by omega)

private theorem forest_snapshot_root_canon
    (inp : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestInputNoteWitnessV1)
    (rec : Option ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1OutputNoteWitnessV1)
    (chg : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1OutputNoteWitnessV1)
    (s : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (asset : ProverAspis.aspis_core.field.M31)
    (h : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical inp rec chg s asset = ok (.Ok ())) :
    ∀ x ∈ s.current_root.val, AspisRefine.CanonM31 x := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical at h
  obtain ⟨b, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨snap1, v0⟩, hv0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v1, hv1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v2, hv2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v3, hv3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v4, hv4, h⟩ := I1.bind_returns _ _ _ h
  cases v4; · cases Result.ok_injective h
  have hv3t : v3 = true := by
    cases v3 with
    | true => rfl
    | false =>
      have hslen : (Slice.len (Array.to_slice snap1.frontier)).val = 20 := by
        rw [Slice.len_val, Array.length_to_slice]; rfl
      have hl2 : ∀ (i : Usize), i.val ≤ 20 →
          ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop2 snap1 false i = ok false := by
        intro i hi
        induction hrem : 20 - i.val generalizing i with
        | zero =>
          have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop2.body snap1 false i =
              ok (.done false) := by
            unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop2.body
            simp only [Aeneas.Std.lift, bind_ok]
            have hge : ¬ (i < Slice.len (Array.to_slice snap1.frontier)) := by rw [UScalar.lt_equiv, hslen]; omega
            rw [ite_eq_right hge]
          unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop2
          rw [Aeneas.Std.loop.eq_def]; dsimp only; rw [hbody, bind_ok]
        | succ rem ih =>
          have hilt : i.val < 20 := by omega
          have hilt' : i < Slice.len (Array.to_slice snap1.frontier) := by rw [UScalar.lt_equiv, hslen]; exact hilt
          have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            simpa using (usize_add_ok_s24 i 1#usize (by simp; omega)).2
          have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop2.body snap1 false i =
              ok (.cont (false, Usize.wrapping_add i 1#usize)) := by
            unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop2.body
            simp only [Aeneas.Std.lift, bind_ok]
            rw [ite_eq_left hilt']
            simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok]
          unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop2
          rw [Aeneas.Std.loop.eq_def]; dsimp only; rw [hbody, bind_ok]
          exact ih (Usize.wrapping_add i 1#usize) (by omega) (by omega)
      rw [hl2 0#usize (by decide)] at hv4; cases Result.ok_injective hv4
  subst hv3t
  have hv2t : v2 = true := by
    cases v2 with
    | true => rfl
    | false =>
      have hslen : (Slice.len (Array.to_slice inp.super_root_siblings)).val = 3 := by
        rw [Slice.len_val, Array.length_to_slice]; rfl
      have hl1 : ∀ (i : Usize), i.val ≤ 3 →
          ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop1 inp.super_root_siblings false i = ok false := by
        intro i hi
        induction hrem : 3 - i.val generalizing i with
        | zero =>
          have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop1.body inp.super_root_siblings false i =
              ok (.done false) := by
            unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop1.body
            simp only [Aeneas.Std.lift, bind_ok]
            have hge : ¬ (i < Slice.len (Array.to_slice inp.super_root_siblings)) := by rw [UScalar.lt_equiv, hslen]; omega
            rw [ite_eq_right hge]
          unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop1
          rw [Aeneas.Std.loop.eq_def]; dsimp only; rw [hbody, bind_ok]
        | succ rem ih =>
          have hilt : i.val < 3 := by omega
          have hilt' : i < Slice.len (Array.to_slice inp.super_root_siblings) := by rw [UScalar.lt_equiv, hslen]; exact hilt
          have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            simpa using (usize_add_ok_s24 i 1#usize (by simp; omega)).2
          have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop1.body inp.super_root_siblings false i =
              ok (.cont (false, Usize.wrapping_add i 1#usize)) := by
            unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop1.body
            simp only [Aeneas.Std.lift, bind_ok]
            rw [ite_eq_left hilt']
            simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok]
          unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop1
          rw [Aeneas.Std.loop.eq_def]; dsimp only; rw [hbody, bind_ok]
          exact ih (Usize.wrapping_add i 1#usize) (by omega) (by omega)
      rw [hl1 0#usize (by decide)] at hv3; cases Result.ok_injective hv3
  subst hv2t
  have hv1t : v1 = true := by
    cases v1 with
    | true => rfl
    | false =>
      have hslen : (Slice.len (Array.to_slice inp.pair.membership.siblings)).val = 20 := by
        rw [Slice.len_val, Array.length_to_slice]; rfl
      have hl0 : ∀ (i : Usize), i.val ≤ 20 →
          ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop0 inp.pair.membership false i = ok false := by
        intro i hi
        induction hrem : 20 - i.val generalizing i with
        | zero =>
          have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop0.body inp.pair.membership false i =
              ok (.done false) := by
            unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop0.body
            simp only [Aeneas.Std.lift, bind_ok]
            have hge : ¬ (i < Slice.len (Array.to_slice inp.pair.membership.siblings)) := by rw [UScalar.lt_equiv, hslen]; omega
            rw [ite_eq_right hge]
          unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop0
          rw [Aeneas.Std.loop.eq_def]; dsimp only; rw [hbody, bind_ok]
        | succ rem ih =>
          have hilt : i.val < 20 := by omega
          have hilt' : i < Slice.len (Array.to_slice inp.pair.membership.siblings) := by rw [UScalar.lt_equiv, hslen]; exact hilt
          have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
            simpa using (usize_add_ok_s24 i 1#usize (by simp; omega)).2
          have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop0.body inp.pair.membership false i =
              ok (.cont (false, Usize.wrapping_add i 1#usize)) := by
            unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop0.body
            simp only [Aeneas.Std.lift, bind_ok]
            rw [ite_eq_left hilt']
            simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok]
          unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.forest_witness_canonical_loop0
          rw [Aeneas.Std.loop.eq_def]; dsimp only; rw [hbody, bind_ok]
          exact ih (Usize.wrapping_add i 1#usize) (by omega) (by omega)
      rw [hl0 0#usize (by decide)] at hv2; cases Result.ok_injective hv2
  subst hv1t
  have hv0t : v0 = true := by
    cases rec with
    | none => exact Result.ok_injective hv1
    | some _ =>
      cases v0 with
      | false => simp at hv1
      | true => rfl
  subst hv0t
  cases b; · cases (Prod.mk.inj (Result.ok_injective hv0)).2
  rw [ite_eq_left rfl] at hv0
  obtain ⟨b1, _, hv0⟩ := I1.bind_returns _ _ _ hv0; cases b1; · simp [bind_ok] at hv0
  obtain ⟨b2, _, hv0⟩ := I1.bind_returns _ _ _ hv0; cases b2; · simp [bind_ok] at hv0
  obtain ⟨b3, _, hv0⟩ := I1.bind_returns _ _ _ hv0; cases b3; · simp [bind_ok] at hv0
  rw [ite_eq_left rfl] at hv0; dsimp only at hv0
  split at hv0; swap; · simp [bind_ok] at hv0
  split at hv0; swap; · simp [bind_ok] at hv0
  obtain ⟨b4, _, hv0⟩ := I1.bind_returns _ _ _ hv0; cases b4; · simp [bind_ok] at hv0
  obtain ⟨b5, _, hv0⟩ := I1.bind_returns _ _ _ hv0; cases b5; · simp [bind_ok] at hv0
  obtain ⟨b6, hb6, hv0⟩ := I1.bind_returns _ _ _ hv0
  cases b6; · simp [bind_ok] at hv0
  exact forest_digest_canonical_true_s24 s.current_root hb6

private theorem late_append_index_facts
    (records : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_builder.CopyRecords)
    (snapshot : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (op : Array ProverAspis.aspis_core.field.M31 8#usize)
    (afterstate : ProverAspis.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (h : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.late_append records snapshot op = ok (.Ok afterstate)) :
    snapshot.sequence = snapshot.next_pair_index ∧
    snapshot.next_pair_index.val < 1048576 ∧
    afterstate.next_pair_index.val = snapshot.next_pair_index.val + 1 := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.late_append at h
  split at h; · cases Result.ok_injective h
  rename_i hseq_ne
  have hseq : snapshot.sequence = snapshot.next_pair_index :=
    UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hseq_ne)
  obtain ⟨empty, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
  unfold core.result.Result.map_err at hr1
  rcases r with val0 | e0
  swap; · obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1; cases Result.ok_injective hr1
  have hval_eq : val0 = val := core.result.Result.Ok.inj (Result.ok_injective hr1); subst hval_eq
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.from_parts_with_empty_roots at hr
  obtain ⟨rfp, hrfp, hr⟩ := I1.bind_returns _ _ _ hr
  rcases rfp with vim | ef; swap; · cases Result.ok_injective hr
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.into_inner at hr
  simp only [bind_ok] at hr
  have hval_def : vim.inner = val0 := core.result.Result.Ok.inj (Result.ok_injective hr)
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts at hrfp
  obtain ⟨rv, hrv, hrfp⟩ := I1.bind_returns _ _ _ hrfp
  rcases rv with ⟨⟩ | ev
  swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrfp
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrfp
  have hvim : ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.mk
      (ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.mk
        snapshot.next_pair_index snapshot.current_root snapshot.frontier) empty = vim :=
    core.result.Result.Ok.inj (Result.ok_injective hrfp)
  have hval_fields : val0 = ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.mk
      snapshot.next_pair_index snapshot.current_root snapshot.frontier := by rw [← hval_def, ← hvim]
  subst hval_fields
  obtain ⟨hidx_le, _⟩ := validate_with_empty_roots_facts _ empty hrv
  obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with val1 | e1
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
  unfold core.result.Result.map_err at hr3
  rcases r2 with val1' | e2
  swap; · obtain ⟨_, _, hr3⟩ := I1.bind_returns _ _ _ hr3; cases Result.ok_injective hr3
  have hval1_eq : val1' = val1 := core.result.Result.Ok.inj (Result.ok_injective hr3); subst hval1_eq
  rcases val1' with ⟨next, recpt⟩
  dsimp only at h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b_ne, _, h⟩ := I1.bind_returns _ _ _ h
  cases b_ne; swap; · cases Result.ok_injective h
  have hafter : afterstate = { next_pair_index := next.next_leaf_index, next_root := next.root, next_frontier := next.frontier } :=
    (core.result.Result.Ok.inj (Result.ok_injective h)).symm
  subst hafter
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_with_empty_roots at hr2
  obtain ⟨rfp2, hrfp2, hr2⟩ := I1.bind_returns _ _ _ hr2
  rcases rfp2 with vim2 | ef2
  swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr2
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.from_parts at hrfp2
  obtain ⟨rv2, _, hrfp2⟩ := I1.bind_returns _ _ _ hrfp2
  rcases rv2 with ⟨⟩ | ev2
  swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hrfp2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrfp2
  have hvim2 : { inner := { next_leaf_index := snapshot.next_pair_index, root := snapshot.current_root, frontier := snapshot.frontier }, empty := empty } = vim2 :=
    core.result.Result.Ok.inj (Result.ok_injective hrfp2)
  subst hvim2
  obtain ⟨ra, hra, hr2⟩ := I1.bind_returns _ _ _ hr2
  rcases ra with ⟨vim3, rec3⟩ | ea; swap; · simp [core.result.Result.map, core.result.Result.Insts.CoreOpsTry.branch] at hr2
  unfold core.result.Result.map at hr2
  obtain ⟨⟨next', recpt'⟩, hcl, hr2⟩ := I1.bind_returns _ _ _ hr2
  have hnext_eq : next' = next := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hr2))).1
  subst hnext_eq
  simp only [ProverAspis.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_with_empty_roots.closure.Insts.CoreOpsFunctionFnOnceTuplePairValidatedIncrementalMerkleTreeV1AppendOneV1PairIncrementalMerkleTreeV1AppendOneV1.call_once,
    ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.into_inner, bind_ok] at hcl
  have hvim3 : vim3.inner = next' := (Prod.mk.inj (Result.ok_injective hcl)).1
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.ValidatedIncrementalMerkleTreeV1.append_one at hra
  obtain ⟨rcore, hcore, hra⟩ := I1.bind_returns _ _ _ hra
  rcases rcore with ⟨inner3, rec3'⟩ | ecore; swap; · cases Result.ok_injective hra
  have hinner3 : inner3 = next' := by
    have := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hra))).1; rw [← hvim3, ← this]
  subst hinner3
  unfold ProverAspis.aspis_statement.pool_v1.incremental_merkle.append_one_core_v1 at hcore
  rw [pool_leaf_capacity_val, bind_ok] at hcore
  split at hcore; · cases Result.ok_injective hcore
  rename_i hne_full
  have hidx_lt : snapshot.next_pair_index.val < 1048576 := by
    have hne' : snapshot.next_pair_index.val ≠ 1048576 := fun heq => hne_full (UScalar.eq_of_val_eq heq)
    have hle' : snapshot.next_pair_index.val ≤ 1048576 := hidx_le
    omega
  obtain ⟨⟨fr', car', l'⟩, _, hcore⟩ := I1.bind_returns _ _ _ hcore
  obtain ⟨next_leaf_index, hnext_idx, hcore⟩ := I1.bind_returns _ _ _ hcore
  have hnext_idx' : next_leaf_index = U64.wrapping_add snapshot.next_pair_index 1#u64 :=
    (Result.ok_injective hnext_idx).symm
  subst hnext_idx'
  rw [I2.POOL_DEPTH_val30] at hcore
  have hnl : inner3.next_leaf_index = U64.wrapping_add snapshot.next_pair_index 1#u64 := by
    split at hcore
    · obtain ⟨_, _, hcore⟩ := I1.bind_returns _ _ _ hcore
      have := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hcore))).1
      rw [← this]
    · obtain ⟨_, _, hcore⟩ := I1.bind_returns _ _ _ hcore
      obtain ⟨r_rec, _, hcore⟩ := I1.bind_returns _ _ _ hcore
      rcases r_rec with root1 | _; swap; · cases Result.ok_injective hcore
      obtain ⟨_, _, hcore⟩ := I1.bind_returns _ _ _ hcore
      have := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hcore))).1
      rw [← this]
  refine ⟨hseq, hidx_lt, ?_⟩
  change inner3.next_leaf_index.val = snapshot.next_pair_index.val + 1
  rw [hnl, U64.wrapping_add_val_eq]
  simp only [UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem fields_canon_of_ok
    (out out' : alloc.vec.Vec U8) (values : Slice AspisX1.aspis_core.field.M31)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out values =
      ok (.Ok (), out')) :
    ∀ x ∈ values.val, AspisRefine.CanonM31 x := by
  have haux : ∀ (i : Nat) (o o' : alloc.vec.Vec U8), i ≤ values.val.length →
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop
        ⟨values, i⟩ o = ok (core.result.Result.Ok (), o') →
      ∀ j, i ≤ j → (hj : j < values.val.length) → AspisRefine.CanonM31 (values.val[j]'hj) := by
    intro i o o' hi hl
    induction hrem : values.val.length - i generalizing i o with
    | zero => intro j hge hj; omega
    | succ rem ih =>
      have hilt : i < values.val.length := by omega
      unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop at hl
      rw [Aeneas.Std.loop.eq_def] at hl
      obtain ⟨r, hr, hl⟩ := I1.bind_returns _ _ _ hl
      dsimp only at hr
      unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body at hr
      have hstep : core.slice.iter.IteratorSliceIter.next ⟨values, i⟩ =
          ok (some (values.val[i]'hilt), ⟨values, i + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next, hilt]
      obtain ⟨o_opt, iter1, hnext, hr⟩ := bind_returns_prod _ _ _ hr
      have ⟨ho_eq, hiter_eq⟩ := Prod.mk.inj (Result.ok_injective (hnext.symm.trans hstep))
      subst ho_eq; subst hiter_eq
      change (if (values.val[i]'hilt) ≥ AspisX1.aspis_core.field.P then _ else _) = ok r at hr
      split at hr
      · have hreq := Result.ok_injective hr; subst hreq; cases (Prod.mk.inj (Result.ok_injective hl)).1
      rename_i hnge
      have hcan_i : AspisRefine.CanonM31 (values.val[i]'hilt) := by
        simp only [AspisX1.aspis_core.field.P, ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq] at hnge
        change (values.val[i]'hilt).val < 2147483647; omega
      simp only [Aeneas.Std.lift, bind_ok] at hr
      obtain ⟨o1, _, hr⟩ := I1.bind_returns _ _ _ hr
      have hreq := Result.ok_injective hr; subst hreq
      dsimp only at hl
      have hrest := ih (i + 1) o1 (by omega) hl (by omega)
      intro j hge hj
      by_cases hje : j = i
      · subst hje; exact hcan_i
      · exact hrest j (by omega) hj
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields at h
  have hinto : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter values = ok ⟨values, 0⟩ := rfl
  rw [hinto, bind_ok] at h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  exact haux 0 out out' (Nat.zero_le _) h j (Nat.zero_le _) hj

private theorem frontier_step_peel
    (out out' : alloc.vec.Vec U8) (s : Slice AspisX1.aspis_core.field.M31)
    (k : alloc.vec.Vec U8 → Result ((core.result.Result Unit AspisX1.aspis_core.state_only_prefix.r0.Error) × alloc.vec.Vec U8))
    (h : (do
      let (r, o1) ← AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k o1
      | .Break residual => do
        let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame AspisX1.aspis_core.state_only_prefix.r0.Error) residual
        ok (r', o1)) = ok (.Ok (), out')) :
    (∀ x ∈ s.val, AspisRefine.CanonM31 x) ∧ ∃ o1, k o1 = ok (.Ok (), out') := by
  obtain ⟨r, o1, hr, h⟩ := bind_returns_prod _ _ _ h
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact ⟨fields_canon_of_ok out o1 s hr, o1, h⟩

private theorem frontier_canon_of_ok
    (out out' : alloc.vec.Vec U8) (fr : Array (Array AspisX1.aspis_core.field.M31 8#usize) 20#usize)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier out fr =
      ok (.Ok (), out')) :
    ∀ i : Fin 20, ∀ x ∈ (fr.val[i.val]'(by rw [fr.property]; exact i.isLt)).val, AspisRefine.CanonM31 x := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier at h
  have hidx : ∀ (k : Usize) (hk : k.val < 20),
      Array.index_usize fr k = ok (fr.val[k.val]'(by rw [fr.property]; exact hk)) := by
    intro k hk; simp [Array.index_usize, fr.property, hk]
  simp only [hidx 0#usize (by decide), hidx 1#usize (by decide), hidx 2#usize (by decide),
    hidx 3#usize (by decide), hidx 4#usize (by decide), hidx 5#usize (by decide),
    hidx 6#usize (by decide), hidx 7#usize (by decide), hidx 8#usize (by decide),
    hidx 9#usize (by decide), hidx 10#usize (by decide), hidx 11#usize (by decide),
    hidx 12#usize (by decide), hidx 13#usize (by decide), hidx 14#usize (by decide),
    hidx 15#usize (by decide), hidx 16#usize (by decide), hidx 17#usize (by decide),
    hidx 18#usize (by decide), hidx 19#usize (by decide),
    UScalar.ofNatCore_val_eq, bind_ok, Aeneas.Std.lift] at h
  obtain ⟨hc0, o1, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc1, o2, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc2, o3, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc3, o4, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc4, o5, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc5, o6, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc6, o7, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc7, o8, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc8, o9, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc9, o10, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc10, o11, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc11, o12, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc12, o13, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc13, o14, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc14, o15, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc15, o16, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc16, o17, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc17, o18, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc18, o19, h⟩ := frontier_step_peel _ _ _ _ h
  obtain ⟨hc19, _, _⟩ := frontier_step_peel _ _ _ _ h
  intro i
  fin_cases i <;> dsimp only
  · simpa [Array.to_slice] using hc0
  · simpa [Array.to_slice] using hc1
  · simpa [Array.to_slice] using hc2
  · simpa [Array.to_slice] using hc3
  · simpa [Array.to_slice] using hc4
  · simpa [Array.to_slice] using hc5
  · simpa [Array.to_slice] using hc6
  · simpa [Array.to_slice] using hc7
  · simpa [Array.to_slice] using hc8
  · simpa [Array.to_slice] using hc9
  · simpa [Array.to_slice] using hc10
  · simpa [Array.to_slice] using hc11
  · simpa [Array.to_slice] using hc12
  · simpa [Array.to_slice] using hc13
  · simpa [Array.to_slice] using hc14
  · simpa [Array.to_slice] using hc15
  · simpa [Array.to_slice] using hc16
  · simpa [Array.to_slice] using hc17
  · simpa [Array.to_slice] using hc18
  · simpa [Array.to_slice] using hc19

private theorem pub_bytes_fields_peel
    (out : alloc.vec.Vec U8) (s : Slice AspisX1.aspis_core.field.M31)
    (outFinal : alloc.vec.Vec U8)
    (k : alloc.vec.Vec U8 → Result (core.result.Result (alloc.vec.Vec U8) AspisX1.aspis_core.state_only_prefix.r0.Error))
    (h : (do
      let (r, o1) ← AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k o1
      | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec U8) (core.convert.FromSame AspisX1.aspis_core.state_only_prefix.r0.Error) residual) =
      ok (core.result.Result.Ok outFinal)) :
    (∀ x ∈ s.val, AspisRefine.CanonM31 x) ∧ ∃ o1, k o1 = ok (.Ok outFinal) := by
  obtain ⟨r, o1, hr, h⟩ := bind_returns_prod _ _ _ h
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact ⟨fields_canon_of_ok out o1 s hr, o1, h⟩

private theorem pub_bytes_frontier_peel
    (out : alloc.vec.Vec U8) (fr : Array (Array AspisX1.aspis_core.field.M31 8#usize) 20#usize)
    (outFinal : alloc.vec.Vec U8)
    (k : alloc.vec.Vec U8 → Result (core.result.Result (alloc.vec.Vec U8) AspisX1.aspis_core.state_only_prefix.r0.Error))
    (h : (do
      let (r, o1) ← AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier out fr
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k o1
      | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec U8) (core.convert.FromSame AspisX1.aspis_core.state_only_prefix.r0.Error) residual) =
      ok (core.result.Result.Ok outFinal)) :
    (∀ i : Fin 20, ∀ x ∈ (fr.val[i.val]'(by rw [fr.property]; exact i.isLt)).val, AspisRefine.CanonM31 x) ∧
    ∃ o1, k o1 = ok (.Ok outFinal) := by
  obtain ⟨r, o1, hr, h⟩ := bind_returns_prod _ _ _ h
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at h
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact ⟨frontier_canon_of_ok out o1 fr hr, o1, h⟩

private theorem pubCanon_of_x1_public_bytes
    (pubX1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (sp : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (out : alloc.vec.Vec U8)
    (hsem : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pubX1 = ok sp)
    (hout : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pubX1 = ok (.Ok out)) :
    AspisRefine.TerminalW7.PubCanon sp ∧
    (∀ x ∈ sp.anchor.val, AspisRefine.CanonM31 x) ∧
    (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, AspisRefine.CanonM31 x) ∧
    (∀ i : Fin 20, ∀ x ∈ (sp.transition.live_snapshot.frontier.val[i.val]'(by rw [sp.transition.live_snapshot.frontier.property]; exact i.isLt)).val, AspisRefine.CanonM31 x) ∧
    (∀ i : Fin 20, ∀ x ∈ (sp.transition.candidate_afterstate.next_frontier.val[i.val]'(by rw [sp.transition.candidate_afterstate.next_frontier.property]; exact i.isLt)).val, AspisRefine.CanonM31 x) := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes at hout
  rw [hsem, bind_ok] at hout
  obtain ⟨rf, _, hout⟩ := I1.bind_returns _ _ _ hout
  obtain ⟨rf1, _, hout⟩ := I1.bind_returns _ _ _ hout
  obtain ⟨cf0, hcf0, hout⟩ := I1.bind_returns _ _ _ hout
  rcases rf1 with ⟨⟩ | ef; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0; subst hcf0; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hout
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0; subst hcf0
  dsimp only at hout
  have hdirect :
      (∀ x ∈ sp.anchor.val, AspisRefine.CanonM31 x) ∧
      (∀ x ∈ sp.nullifier.val, AspisRefine.CanonM31 x) ∧
      AspisRefine.CanonM31 sp.asset_id ∧
      (∀ v, sp.recipient = some v → ∀ x ∈ v.val, AspisRefine.CanonM31 x) ∧
      (∀ x ∈ sp.change.val, AspisRefine.CanonM31 x) ∧
      AspisRefine.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) ∧
      (∀ i : Fin 20, ∀ x ∈ (sp.transition.live_snapshot.frontier.val[i.val]'(by rw [sp.transition.live_snapshot.frontier.property]; exact i.isLt)).val, AspisRefine.CanonM31 x) ∧
      (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, AspisRefine.CanonM31 x) ∧
      (∀ i : Fin 20, ∀ x ∈ (sp.transition.candidate_afterstate.next_frontier.val[i.val]'(by rw [sp.transition.candidate_afterstate.next_frontier.property]; exact i.isLt)).val, AspisRefine.CanonM31 x) := by
    cases hsv : sp.variant <;> (
      rw [hsv] at hout
      obtain ⟨o0, _, hout⟩ := I1.bind_returns _ _ _ hout
      simp only [Aeneas.Std.lift, bind_ok] at hout
      obtain ⟨hanc, o1, hout⟩ := pub_bytes_fields_peel o0 _ out _ hout
      obtain ⟨hnul, o2, hout⟩ := pub_bytes_fields_peel o1 _ out _ hout
      obtain ⟨hass, o3, hout⟩ := pub_bytes_fields_peel o2 _ out _ hout
      obtain ⟨o4, _, hout⟩ := I1.bind_returns _ _ _ hout
      have hass1 : AspisRefine.CanonM31 sp.asset_id := hass sp.asset_id (by simp [Array.to_slice, Slice.from_val])
      cases hsr : sp.recipient with
      | none =>
        rw [hsr] at hout
        obtain ⟨hchg, o5, hout⟩ := pub_bytes_fields_peel o4 _ out _ hout
        obtain ⟨o6, _, hout⟩ := I1.bind_returns _ _ _ hout
        cases hsw : sp.withdrawal_amount with
        | none =>
          rw [hsw] at hout
          obtain ⟨o7, _, hout⟩ := I1.bind_returns _ _ _ hout
          obtain ⟨hfr1, o8, hout⟩ := pub_bytes_frontier_peel o7 _ out _ hout
          obtain ⟨hnr, o9, hout⟩ := pub_bytes_fields_peel o8 _ out _ hout
          obtain ⟨hfr2, _, _⟩ := pub_bytes_frontier_peel o9 _ out _ hout
          exact ⟨by simpa [Array.to_slice] using hanc, by simpa [Array.to_slice] using hnul, hass1,
            (fun v hv => by cases hv), by simpa [Array.to_slice] using hchg,
            by change (0 : Nat) < 2147483647; decide, hfr1, by simpa [Array.to_slice] using hnr, hfr2⟩
        | some amt =>
          rw [hsw] at hout
          obtain ⟨hamt, o6, hout⟩ := pub_bytes_fields_peel o6 _ out _ hout
          obtain ⟨o7, _, hout⟩ := I1.bind_returns _ _ _ hout
          obtain ⟨hfr1, o8, hout⟩ := pub_bytes_frontier_peel o7 _ out _ hout
          obtain ⟨hnr, o9, hout⟩ := pub_bytes_fields_peel o8 _ out _ hout
          obtain ⟨hfr2, _, _⟩ := pub_bytes_frontier_peel o9 _ out _ hout
          exact ⟨by simpa [Array.to_slice] using hanc, by simpa [Array.to_slice] using hnul, hass1,
            (fun v hv => by cases hv), by simpa [Array.to_slice] using hchg,
            hamt _ (by simp [Array.to_slice, Slice.from_val]), hfr1, by simpa [Array.to_slice] using hnr, hfr2⟩
      | some rec =>
        rw [hsr] at hout
        obtain ⟨hrec, o4, hout⟩ := pub_bytes_fields_peel o4 _ out _ hout
        obtain ⟨hchg, o5, hout⟩ := pub_bytes_fields_peel o4 _ out _ hout
        obtain ⟨o6, _, hout⟩ := I1.bind_returns _ _ _ hout
        cases hsw : sp.withdrawal_amount with
        | none =>
          rw [hsw] at hout
          obtain ⟨o7, _, hout⟩ := I1.bind_returns _ _ _ hout
          obtain ⟨hfr1, o8, hout⟩ := pub_bytes_frontier_peel o7 _ out _ hout
          obtain ⟨hnr, o9, hout⟩ := pub_bytes_fields_peel o8 _ out _ hout
          obtain ⟨hfr2, _, _⟩ := pub_bytes_frontier_peel o9 _ out _ hout
          exact ⟨by simpa [Array.to_slice] using hanc, by simpa [Array.to_slice] using hnul, hass1,
            (fun v hv => by cases hv; simpa [Array.to_slice] using hrec), by simpa [Array.to_slice] using hchg,
            by change (0 : Nat) < 2147483647; decide, hfr1, by simpa [Array.to_slice] using hnr, hfr2⟩
        | some amt =>
          rw [hsw] at hout
          obtain ⟨hamt, o6, hout⟩ := pub_bytes_fields_peel o6 _ out _ hout
          obtain ⟨o7, _, hout⟩ := I1.bind_returns _ _ _ hout
          obtain ⟨hfr1, o8, hout⟩ := pub_bytes_frontier_peel o7 _ out _ hout
          obtain ⟨hnr, o9, hout⟩ := pub_bytes_fields_peel o8 _ out _ hout
          obtain ⟨hfr2, _, _⟩ := pub_bytes_frontier_peel o9 _ out _ hout
          exact ⟨by simpa [Array.to_slice] using hanc, by simpa [Array.to_slice] using hnul, hass1,
            (fun v hv => by cases hv; simpa [Array.to_slice] using hrec), by simpa [Array.to_slice] using hchg,
            hamt _ (by simp [Array.to_slice, Slice.from_val]), hfr1, by simpa [Array.to_slice] using hnr, hfr2⟩)
  obtain ⟨hanc, hnul, hass1, hrec, hchg, hw_can, hfr1, hnr, hfr2⟩ := hdirect
  have hmem_at : ∀ {n : Usize} (a : Array AspisX1.aspis_core.field.M31 n) (j : Fin (UScalar.val n)),
      AspisRefine.Semantic.arrayAt a j ∈ a.val := fun {n} a j => by
    unfold AspisRefine.Semantic.arrayAt
    have hl : a.val.length = n.val := a.property
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j.val < a.val.length)]
  have hmem_fr : ∀ (fr : Array (Array AspisX1.aspis_core.field.M31 8#usize) 20#usize) (k : Fin 20),
      AspisRefine.Semantic.arrayAt fr k = fr.val[k.val]'(by rw [fr.property]; exact k.isLt) := fun fr k => by
    unfold AspisRefine.Semantic.arrayAt
    have hl : fr.val.length = 20 := fr.property
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k.val < fr.val.length)]
  refine ⟨⟨fun j => hanc _ (hmem_at _ j), fun j => hnul _ (hmem_at _ j),
    fun v hv j => hrec v hv _ (hmem_at _ j), fun j => hchg _ (hmem_at _ j),
    fun k j => by rw [hmem_fr]; exact hfr1 k _ (hmem_at _ j),
    fun j => hnr _ (hmem_at _ j),
    fun k j => by rw [hmem_fr]; exact hfr2 k _ (hmem_at _ j),
    hass1, hw_can⟩,
    hanc, hnr, hfr1, hfr2⟩

/-! ## 2. Main Stage 24 Public-Statement Preconditions (Transfer & Withdrawal) -/

/-- For any compiled private transfer (`compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 = ok (.Ok compiled)`
with `r0.Public.public_bytes = ok (.Ok out)` and `WalletHonest20`):
1. `AspisRefine.Join.PublicPre (trPublic pubPA)` holds;
2. `∀ sp, AspisX1...r0.Public.semantic (trPublic pubPA) = .ok sp → TransitionConsistent sp` holds;
3. `ProverAspis...encode_pool_v1_pair_verified_afterstate_v1 compiled.public_statement.candidate_afterstate` succeeds. -/
theorem compile_transfer_publicPre_and_consistent
    (p : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (w : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PaymentRelationContextV1)
    (s : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (hcompile : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
      p w ctx s = ok (.Ok compiled))
    (out : alloc.vec.Vec U8)
    (hout : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (I3.publicOf32 (.PrivateTransfer p) compiled) = ok (.Ok out))
    (hwh : WalletHonest20 (pubOfTransfer p compiled) (absWitnessTransfer w)) :
    let pubPA := I3.publicOf32 (.PrivateTransfer p) compiled
    AspisRefine.Join.PublicPre (CpLink.VerifyBridge.trPublic pubPA) ∧
    (∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (CpLink.VerifyBridge.trPublic pubPA) = ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp) ∧
    ∃ pre : Array U8 688#usize,
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
        compiled.public_statement.candidate_afterstate = ok (.Ok pre) := by
  intro pubPA
  obtain ⟨_, _, _, _, _, hflt, hfee, _, hpool_m, hdom_m, hnul_c, hass_c, hrec_c, hchg_c, _, hfw_can, _, hcf⟩ :=
    compile_transfer_checks p w ctx s compiled hcompile
  have hsroot_c := forest_snapshot_root_canon w.input (some w.recipient) w.change s p.asset_id hfw_can
  have ⟨hpool_eq, hdom_eq, haseq⟩ : s.pool = p.pool ∧ s.deployment_domain = p.deployment_domain ∧ p.anchor_sequence.val ≤ 1048576 := by
    have h := hcompile
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
    obtain ⟨r0, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r0 with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
    rcases r2 with ⟨⟩ | _
    swap
    · obtain ⟨r2', hr2', h⟩ := I1.bind_returns _ _ _ h
      unfold core.result.Result.map_err at hr2'
      obtain ⟨_, _, hr2'⟩ := I1.bind_returns _ _ _ hr2'
      have h2 := Result.ok_injective hr2'; subst h2
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    have haseq : p.anchor_sequence.val ≤ 1048576 := by
      unfold ProverAspis.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1 at hr2
      obtain ⟨cm, hcm, hr2⟩ := I1.bind_returns _ _ _ hr2
      obtain ⟨rc, hrc, hr2⟩ := I1.bind_returns _ _ _ hr2
      rcases rc with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr2
      unfold ProverAspis.aspis_statement.pool_v1.payment_relation.transfer_common at hcm
      have hcm_eq := Result.ok_injective hcm; subst hcm_eq
      unfold ProverAspis.aspis_statement.pool_v1.payment_relation.validate_common at hrc
      obtain ⟨b, _, hrc⟩ := I1.bind_returns _ _ _ hrc; cases b; swap; · cases Result.ok_injective hrc
      obtain ⟨b1, _, hrc⟩ := I1.bind_returns _ _ _ hrc; cases b1; swap; · cases Result.ok_injective hrc
      obtain ⟨cap, hcap, hrc⟩ := I1.bind_returns _ _ _ hrc
      have hcap_eq : cap = 1048576#u64 := Result.ok_injective (hcap.symm.trans pool_leaf_capacity_val); subst hcap_eq
      split at hrc; · cases Result.ok_injective hrc
      rename_i hngt; change ¬ (p.anchor_sequence.val > 1048576) at hngt; omega
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r4, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r4 with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h; cases b; swap; · cases Result.ok_injective h
    obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
    rw [array_u8_ne_decide s.pool p.pool] at hb
    rw [array_u8_ne_decide s.deployment_domain p.deployment_domain] at hb1
    exact ⟨by simpa [decide_eq_false_iff_not] using Result.ok_injective hb,
           by simpa [decide_eq_false_iff_not] using Result.ok_injective hb1, haseq⟩
  have ⟨hps_live, hseq_eq, hidx_lt, hnext_eq⟩ :
      compiled.public_statement.live_snapshot = s ∧
      s.sequence = s.next_pair_index ∧
      s.next_pair_index.val < 1048576 ∧
      compiled.public_statement.candidate_afterstate.next_pair_index.val = s.next_pair_index.val + 1 := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.compile_forest_from_copies at hcf
    obtain ⟨records, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b0, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b0; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨r1, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf0, hcf0, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r1 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0; subst hcf0; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0; subst hcf0
    obtain ⟨b1, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b1; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b2, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b2; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b3, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b3; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b4, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b4; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b5, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b5; swap; · cases Result.ok_injective hcf
    obtain ⟨b6, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b6; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨r3, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf1, hcf1, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r3 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    obtain ⟨op, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨r4, hr4, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf2, hcf2, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r4 with afterstate | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    obtain ⟨nc, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases nc; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b7, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b7; swap; · cases Result.ok_injective hcf
    obtain ⟨ob, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    cases ob with
    | none => cases Result.ok_injective hcf
    | some _ =>
      obtain ⟨r5, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨cf3, hcf3, hcf⟩ := I1.bind_returns _ _ _ hcf
      rcases r5 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      have hc_eq := core.result.Result.Ok.inj (Result.ok_injective hcf)
      have hps : compiled.public_statement = { live_snapshot := s, candidate_afterstate := afterstate } := by rw [← hc_eq]
      obtain ⟨hsq, hlt, hnx⟩ := late_append_index_facts records s op afterstate hr4
      rw [hps]; exact ⟨rfl, hsq, hlt, hnx⟩
  have hx1_pb : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (CpLink.VerifyBridge.trPublic pubPA) = ok (.Ok (CpLink.VerifyBridge.mapVec id out)) := by
    simpa [HasTr.tr, mapCoreResult] using (CpLink.VerifyBridge.pa_public_bytes_lift pubPA (.Ok out) hout).1
  have hpubPA : CpLink.VerifyBridge.trPublic pubPA =
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Transfer
        (CpLink.VerifyBridge.trTransferPublic p) (CpLink.VerifyBridge.trLatePublic compiled.public_statement) := rfl
  obtain ⟨sp0, hsp0, _⟩ := I1.bind_returns _ _ _ (by
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes at hx1_pb
    exact hx1_pb)
  obtain ⟨hpubCanon, hanc_c, hnr_c, hfr1_c, hfr2_c⟩ := pubCanon_of_x1_public_bytes (CpLink.VerifyBridge.trPublic pubPA) sp0 _ hsp0 hx1_pb
  have hpool_ne : p.pool ≠ Array.repeat 32#usize 0#u8 := array32_ne_zero_of_map_ne p.pool hpool_m
  have hdom_ne : p.deployment_domain ≠ Array.repeat 32#usize 0#u8 := array32_ne_zero_of_map_ne p.deployment_domain hdom_m
  have ha_pos : 0 < compiled.public_statement.candidate_afterstate.next_pair_index.val := by omega
  have ha_le : compiled.public_statement.candidate_afterstate.next_pair_index.val ≤ 1048576 := by omega
  have hsp0_tr : sp0.transition = CpLink.VerifyBridge.trLatePublic compiled.public_statement := by
    rw [hpubPA] at hsp0
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public at hsp0
    exact congrArg (fun z => z.transition) (Result.ok_injective hsp0).symm
  have hsp0_anc : sp0.anchor = p.anchor_root := by
    rw [hpubPA] at hsp0
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public at hsp0
    exact congrArg (fun z => z.anchor) (Result.ok_injective hsp0).symm
  rw [hsp0_anc] at hanc_c
  rw [hsp0_tr] at hnr_c hfr1_c hfr2_c
  have hpa_after := pa_encode_afterstate_ok_of_canon compiled.public_statement.candidate_afterstate
    ha_pos ha_le hnr_c hfr2_c
  have hpre : AspisRefine.Join.PublicPre (CpLink.VerifyBridge.trPublic pubPA) := by
    obtain ⟨lane, hlane, hlane_lt⟩ := x1_output_lane_ok_of_canon p.nullifier hnul_c
    let common : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1 := {
      master_account := p.pool
      checkpoint_account := nonZero32
      selected_lane_account := nonZero32
      output_lane := lane
      checkpoint_sequence := p.anchor_sequence
      historical_global_anchor := p.anchor_root
      lane_transition := CpLink.VerifyBridge.trLatePublic compiled.public_statement
    }
    let stmt : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1 :=
      .PrivateTransfer common (CpLink.VerifyBridge.trTransferPublic p)
    refine ⟨stmt, ?_, rfl⟩
    obtain ⟨_, hx1_enc_pay⟩ := x1_encode_transfer_public_ok (CpLink.VerifyBridge.trTransferPublic p)
      hpool_ne hdom_ne haseq hanc_c hnul_c hass_c hrec_c hchg_c hflt hfee
    have hx1_snap : AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1
        (CpLink.VerifyBridge.trLiveSnapshot compiled.public_statement.live_snapshot) = ok (.Ok ()) := by
      apply x1_validate_live_snapshot_ok
      · change compiled.public_statement.live_snapshot.pool ≠ _; rw [hps_live, hpool_eq]; exact hpool_ne
      · change compiled.public_statement.live_snapshot.deployment_domain ≠ _; rw [hps_live, hdom_eq]; exact hdom_ne
      · change compiled.public_statement.live_snapshot.sequence = _; rw [hps_live]; exact hseq_eq
      · change compiled.public_statement.live_snapshot.next_pair_index.val < 1048576; rw [hps_live]; exact hidx_lt
      · change ∀ x ∈ compiled.public_statement.live_snapshot.current_root.val, AspisRefine.CanonM31 x; rw [hps_live]; exact hsroot_c
      · exact hfr1_c
    have hx1_after := x1_encode_afterstate_ok_of_canon (CpLink.VerifyBridge.trAfterstate compiled.public_statement.candidate_afterstate)
      ha_pos ha_le hnr_c hfr2_c
    obtain ⟨_, hx1_late⟩ := x1_encode_late_statement_ok (CpLink.VerifyBridge.trLatePublic compiled.public_statement)
      (Array.to_slice (Array.repeat 1520#usize 0#u8)) (by rw [to_slice_val_len_eq]; rfl)
      (by change compiled.public_statement.candidate_afterstate.next_pair_index.val = compiled.public_statement.live_snapshot.next_pair_index.val + 1; rw [hps_live]; exact hnext_eq)
      (by change compiled.public_statement.live_snapshot.next_pair_index.val < 1048576; rw [hps_live]; exact hidx_lt)
      hx1_snap hx1_after
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
    simp only [stmt, common,
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.common,
      AspisX1.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
      array_u8_eq_decide p.pool _, decide_eq_false hpool_ne,
      array_u8_eq_decide nonZero32 _, decide_eq_false nonZero32_ne_zero,
      bind_ok, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift]
    have hlane_ge : ¬ (core.convert.num.FromUsizeU8.from lane ≥ 8#usize) := by
      simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq,
        core.convert.num.FromUsizeU8.from, UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
    rw [ite_eq_right hlane_ge, hx1_enc_pay, bind_ok]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.statement_public_common.eq_def]
    dsimp only [CpLink.VerifyBridge.trTransferPublic]
    rw [bind_statement_common]
    simp only [CpLink.VerifyBridge.trLatePublic, CpLink.VerifyBridge.trLiveSnapshot,
      hps_live, hpool_eq, hdom_eq,
      array_u8_ne_decide p.pool p.pool, array_u8_ne_decide p.deployment_domain p.deployment_domain,
      ne_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, x1_digest_ne_self,
      hlane, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hx1_late' : AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1
        (CpLink.VerifyBridge.trLatePublic compiled.public_statement) (Array.to_slice (Array.repeat 1520#usize 0#u8)) = ok (.Ok (), _) := hx1_late
    simp only [CpLink.VerifyBridge.trLatePublic, CpLink.VerifyBridge.trLiveSnapshot, hps_live, hpool_eq, hdom_eq] at hx1_late'
    exact late_tail_ok _ _ hx1_late' _ (by simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok])
  have hcons : ∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (CpLink.VerifyBridge.trPublic pubPA) = ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp := by
    intro sp hsp
    have hsp_eq : sp = sp0 := Result.ok_injective (hsp.symm.trans hsp0)
    rw [hsp_eq]
    apply AspisBlitzRustConvW15.transitionConsistent_of_validate_transition sp0
    have hprov : AspisRefine.TransitionW11.SourceTransitionProvenance sp0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hpubPA] at hsp0
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
          AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public at hsp0
        have := Result.ok_injective hsp0; rw [← this]; change compiled.public_statement.live_snapshot.pool = p.pool
        rw [hps_live]; exact hpool_eq
      · rw [hpubPA] at hsp0
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
          AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public at hsp0
        have := Result.ok_injective hsp0; rw [← this]; change compiled.public_statement.live_snapshot.deployment_domain = p.deployment_domain
        rw [hps_live]; exact hdom_eq
      · rw [hsp0_tr]; change compiled.public_statement.live_snapshot.sequence = compiled.public_statement.live_snapshot.next_pair_index
        rw [hps_live]; exact hseq_eq
      · rw [hsp0_tr]; change compiled.public_statement.live_snapshot.next_pair_index.val < 2 ^ 20
        rw [hps_live]; exact hidx_lt
      · rw [hsp0_tr]; change compiled.public_statement.candidate_afterstate.next_pair_index.val = compiled.public_statement.live_snapshot.next_pair_index.val + 1
        rw [hps_live]; exact hnext_eq
    have hpub_map : AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed (AspisRefine.Semantic.semanticPublic sp0) =
        AspisRefine.WideW1X.pubE (pubOfTransfer p compiled) := by
      rw [hpubPA] at hsp0
      unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public at hsp0
      have hsp_v := Result.ok_injective hsp0; rw [← hsp_v]; rfl
    exact AspisRefine.TransitionW11.validate_transition_ok_of_nonCarry sp0
      (pubOfTransfer p compiled) hpub_map hpubCanon hprov hwh.1.2
  exact ⟨hpre, hcons, hpa_after⟩

/-- Same three Stage 24 public-statement preconditions for any compiled withdrawal. -/
theorem compile_withdrawal_publicPre_and_consistent
    (p : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (w : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestWithdrawalWitnessV1)
    (ctx : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PaymentRelationContextV1)
    (s : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (hcompile : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1
      p w ctx s = ok (.Ok compiled))
    (out : alloc.vec.Vec U8)
    (hout : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (I3.publicOf32 (.Withdrawal p) compiled) = ok (.Ok out))
    (hwh : WalletHonest20 (pubOfWithdrawal p compiled) (absWitnessWithdrawal p w)) :
    let pubPA := I3.publicOf32 (.Withdrawal p) compiled
    AspisRefine.Join.PublicPre (CpLink.VerifyBridge.trPublic pubPA) ∧
    (∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (CpLink.VerifyBridge.trPublic pubPA) = ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp) ∧
    ∃ pre : Array U8 688#usize,
      ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
        compiled.public_statement.candidate_afterstate = ok (.Ok pre) := by
  intro pubPA
  obtain ⟨_, _, hamt0, hamtlt, _, hflt, hfee, _, hpool_m, hdom_m, hdest_m, hnul_c, hass_c, hchg_c, _, hfw_can, _, hcf⟩ :=
    compile_withdrawal_checks p w ctx s compiled hcompile
  have hsroot_c := forest_snapshot_root_canon w.input none w.change s p.asset_id hfw_can
  have ⟨hpool_eq, hdom_eq, haseq⟩ : s.pool = p.pool ∧ s.deployment_domain = p.deployment_domain ∧ p.anchor_sequence.val ≤ 1048576 := by
    have h := hcompile
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
    obtain ⟨r0, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r0 with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
    rcases r2 with ⟨⟩ | _
    swap
    · obtain ⟨r2', hr2', h⟩ := I1.bind_returns _ _ _ h
      unfold core.result.Result.map_err at hr2'
      obtain ⟨_, _, hr2'⟩ := I1.bind_returns _ _ _ hr2'
      have h2 := Result.ok_injective hr2'; subst h2
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    have haseq : p.anchor_sequence.val ≤ 1048576 := by
      unfold ProverAspis.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 at hr2
      obtain ⟨cm, hcm, hr2⟩ := I1.bind_returns _ _ _ hr2
      obtain ⟨rc, hrc, hr2⟩ := I1.bind_returns _ _ _ hr2
      rcases rc with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr2
      unfold ProverAspis.aspis_statement.pool_v1.payment_relation.withdrawal_common at hcm
      have hcm_eq := Result.ok_injective hcm; subst hcm_eq
      unfold ProverAspis.aspis_statement.pool_v1.payment_relation.validate_common at hrc
      obtain ⟨b, _, hrc⟩ := I1.bind_returns _ _ _ hrc; cases b; swap; · cases Result.ok_injective hrc
      obtain ⟨b1, _, hrc⟩ := I1.bind_returns _ _ _ hrc; cases b1; swap; · cases Result.ok_injective hrc
      obtain ⟨cap, hcap, hrc⟩ := I1.bind_returns _ _ _ hrc
      have hcap_eq : cap = 1048576#u64 := Result.ok_injective (hcap.symm.trans pool_leaf_capacity_val); subst hcap_eq
      split at hrc; · cases Result.ok_injective hrc
      rename_i hngt; change ¬ (p.anchor_sequence.val > 1048576) at hngt; omega
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r4, _, h⟩ := I1.bind_returns _ _ _ h
    rcases r4 with ⟨⟩ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h; cases b; swap; · cases Result.ok_injective h
    obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
    rw [array_u8_ne_decide s.pool p.pool] at hb
    rw [array_u8_ne_decide s.deployment_domain p.deployment_domain] at hb1
    exact ⟨by simpa [decide_eq_false_iff_not] using Result.ok_injective hb,
           by simpa [decide_eq_false_iff_not] using Result.ok_injective hb1, haseq⟩
  have ⟨hps_live, hseq_eq, hidx_lt, hnext_eq⟩ :
      compiled.public_statement.live_snapshot = s ∧
      s.sequence = s.next_pair_index ∧
      s.next_pair_index.val < 1048576 ∧
      compiled.public_statement.candidate_afterstate.next_pair_index.val = s.next_pair_index.val + 1 := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_trace.compile_forest_from_copies at hcf
    obtain ⟨records, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b0, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b0; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨r1, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf0, hcf0, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r1 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0; subst hcf0; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf0; subst hcf0
    obtain ⟨b1, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b1; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b2, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b2; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b3, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b3; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b4, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b4; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b5, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b5; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨r3, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf1, hcf1, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r3 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    obtain ⟨op, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨r4, hr4, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨cf2, hcf2, hcf⟩ := I1.bind_returns _ _ _ hcf
    rcases r4 with afterstate | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    obtain ⟨nc, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases nc; swap; · cases Result.ok_injective hcf
    obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    obtain ⟨b7, _, hcf⟩ := I1.bind_returns _ _ _ hcf; cases b7; swap; · cases Result.ok_injective hcf
    obtain ⟨ob, _, hcf⟩ := I1.bind_returns _ _ _ hcf
    cases ob with
    | none => cases Result.ok_injective hcf
    | some _ =>
      obtain ⟨r5, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨cf3, hcf3, hcf⟩ := I1.bind_returns _ _ _ hcf
      rcases r5 with _ | _; swap; · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hcf
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf; obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      obtain ⟨_, _, hcf⟩ := I1.bind_returns _ _ _ hcf
      have hc_eq := core.result.Result.Ok.inj (Result.ok_injective hcf)
      have hps : compiled.public_statement = { live_snapshot := s, candidate_afterstate := afterstate } := by rw [← hc_eq]
      obtain ⟨hsq, hlt, hnx⟩ := late_append_index_facts records s op afterstate hr4
      rw [hps]; exact ⟨rfl, hsq, hlt, hnx⟩
  have hx1_pb : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (CpLink.VerifyBridge.trPublic pubPA) = ok (.Ok (CpLink.VerifyBridge.mapVec id out)) := by
    simpa [HasTr.tr, mapCoreResult] using (CpLink.VerifyBridge.pa_public_bytes_lift pubPA (.Ok out) hout).1
  have hpubPA : CpLink.VerifyBridge.trPublic pubPA =
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Withdrawal
        (CpLink.VerifyBridge.trWithdrawalPublic p) (CpLink.VerifyBridge.trLatePublic compiled.public_statement) := rfl
  obtain ⟨sp0, hsp0, _⟩ := I1.bind_returns _ _ _ (by
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes at hx1_pb
    exact hx1_pb)
  obtain ⟨hpubCanon, hanc_c, hnr_c, hfr1_c, hfr2_c⟩ := pubCanon_of_x1_public_bytes (CpLink.VerifyBridge.trPublic pubPA) sp0 _ hsp0 hx1_pb
  have hpool_ne : p.pool ≠ Array.repeat 32#usize 0#u8 := array32_ne_zero_of_map_ne p.pool hpool_m
  have hdom_ne : p.deployment_domain ≠ Array.repeat 32#usize 0#u8 := array32_ne_zero_of_map_ne p.deployment_domain hdom_m
  have hdest_ne : p.destination_token_account ≠ Array.repeat 32#usize 0#u8 :=
    array32_ne_zero_of_map_ne p.destination_token_account hdest_m
  have ha_pos : 0 < compiled.public_statement.candidate_afterstate.next_pair_index.val := by omega
  have ha_le : compiled.public_statement.candidate_afterstate.next_pair_index.val ≤ 1048576 := by omega
  have hsp0_tr : sp0.transition = CpLink.VerifyBridge.trLatePublic compiled.public_statement := by
    rw [hpubPA] at hsp0
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public at hsp0
    exact congrArg (fun z => z.transition) (Result.ok_injective hsp0).symm
  have hsp0_anc : sp0.anchor = p.anchor_root := by
    rw [hpubPA] at hsp0
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public at hsp0
    exact congrArg (fun z => z.anchor) (Result.ok_injective hsp0).symm
  rw [hsp0_anc] at hanc_c
  rw [hsp0_tr] at hnr_c hfr1_c hfr2_c
  have hpa_after := pa_encode_afterstate_ok_of_canon compiled.public_statement.candidate_afterstate
    ha_pos ha_le hnr_c hfr2_c
  have hpre : AspisRefine.Join.PublicPre (CpLink.VerifyBridge.trPublic pubPA) := by
    obtain ⟨lane, hlane, hlane_lt⟩ := x1_output_lane_ok_of_canon p.nullifier hnul_c
    let common : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1 := {
      master_account := p.pool
      checkpoint_account := nonZero32
      selected_lane_account := nonZero32
      output_lane := lane
      checkpoint_sequence := p.anchor_sequence
      historical_global_anchor := p.anchor_root
      lane_transition := CpLink.VerifyBridge.trLatePublic compiled.public_statement
    }
    let stmt : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1 :=
      .Withdrawal common (CpLink.VerifyBridge.trWithdrawalPublic p)
    refine ⟨stmt, ?_, rfl⟩
    obtain ⟨_, hx1_enc_pay⟩ := x1_encode_withdrawal_public_ok (CpLink.VerifyBridge.trWithdrawalPublic p)
      hpool_ne hdom_ne haseq hanc_c hnul_c hass_c hamt0 hamtlt hdest_ne hchg_c hflt hfee
    have hx1_snap : AspisX1.aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1
        (CpLink.VerifyBridge.trLiveSnapshot compiled.public_statement.live_snapshot) = ok (.Ok ()) := by
      apply x1_validate_live_snapshot_ok
      · change compiled.public_statement.live_snapshot.pool ≠ _; rw [hps_live, hpool_eq]; exact hpool_ne
      · change compiled.public_statement.live_snapshot.deployment_domain ≠ _; rw [hps_live, hdom_eq]; exact hdom_ne
      · change compiled.public_statement.live_snapshot.sequence = _; rw [hps_live]; exact hseq_eq
      · change compiled.public_statement.live_snapshot.next_pair_index.val < 1048576; rw [hps_live]; exact hidx_lt
      · change ∀ x ∈ compiled.public_statement.live_snapshot.current_root.val, AspisRefine.CanonM31 x; rw [hps_live]; exact hsroot_c
      · exact hfr1_c
    have hx1_after := x1_encode_afterstate_ok_of_canon (CpLink.VerifyBridge.trAfterstate compiled.public_statement.candidate_afterstate)
      ha_pos ha_le hnr_c hfr2_c
    obtain ⟨_, hx1_late⟩ := x1_encode_late_statement_ok (CpLink.VerifyBridge.trLatePublic compiled.public_statement)
      (Array.to_slice (Array.repeat 1520#usize 0#u8)) (by rw [to_slice_val_len_eq]; rfl)
      (by change compiled.public_statement.candidate_afterstate.next_pair_index.val = compiled.public_statement.live_snapshot.next_pair_index.val + 1; rw [hps_live]; exact hnext_eq)
      (by change compiled.public_statement.live_snapshot.next_pair_index.val < 1048576; rw [hps_live]; exact hidx_lt)
      hx1_snap hx1_after
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
    simp only [stmt, common,
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.common,
      AspisX1.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
      array_u8_eq_decide p.pool _, decide_eq_false hpool_ne,
      array_u8_eq_decide nonZero32 _, decide_eq_false nonZero32_ne_zero,
      bind_ok, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift]
    have hlane_ge : ¬ (core.convert.num.FromUsizeU8.from lane ≥ 8#usize) := by
      simp only [ge_iff_le, UScalar.le_equiv, UScalar.ofNatCore_val_eq,
        core.convert.num.FromUsizeU8.from, UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
    rw [ite_eq_right hlane_ge, hx1_enc_pay, bind_ok]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.statement_public_common.eq_def]
    dsimp only [CpLink.VerifyBridge.trWithdrawalPublic]
    rw [bind_statement_common]
    simp only [CpLink.VerifyBridge.trLatePublic, CpLink.VerifyBridge.trLiveSnapshot,
      hps_live, hpool_eq, hdom_eq,
      array_u8_ne_decide p.pool p.pool, array_u8_ne_decide p.deployment_domain p.deployment_domain,
      ne_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, x1_digest_ne_self,
      hlane, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hx1_late' : AspisX1.aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1
        (CpLink.VerifyBridge.trLatePublic compiled.public_statement) (Array.to_slice (Array.repeat 1520#usize 0#u8)) = ok (.Ok (), _) := hx1_late
    simp only [CpLink.VerifyBridge.trLatePublic, CpLink.VerifyBridge.trLiveSnapshot, hps_live, hpool_eq, hdom_eq] at hx1_late'
    exact late_tail_ok _ _ hx1_late' _ (by simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok])
  have hcons : ∀ sp, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (CpLink.VerifyBridge.trPublic pubPA) = ok sp →
      AspisBlitzRustConvW14.TransitionConsistent sp := by
    intro sp hsp
    have hsp_eq : sp = sp0 := Result.ok_injective (hsp.symm.trans hsp0)
    rw [hsp_eq]
    apply AspisBlitzRustConvW15.transitionConsistent_of_validate_transition sp0
    have hprov : AspisRefine.TransitionW11.SourceTransitionProvenance sp0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hpubPA] at hsp0
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
          AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public at hsp0
        have := Result.ok_injective hsp0; rw [← this]; change compiled.public_statement.live_snapshot.pool = p.pool
        rw [hps_live]; exact hpool_eq
      · rw [hpubPA] at hsp0
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
          AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public at hsp0
        have := Result.ok_injective hsp0; rw [← this]; change compiled.public_statement.live_snapshot.deployment_domain = p.deployment_domain
        rw [hps_live]; exact hdom_eq
      · rw [hsp0_tr]; change compiled.public_statement.live_snapshot.sequence = compiled.public_statement.live_snapshot.next_pair_index
        rw [hps_live]; exact hseq_eq
      · rw [hsp0_tr]; change compiled.public_statement.live_snapshot.next_pair_index.val < 2 ^ 20
        rw [hps_live]; exact hidx_lt
      · rw [hsp0_tr]; change compiled.public_statement.candidate_afterstate.next_pair_index.val = compiled.public_statement.live_snapshot.next_pair_index.val + 1
        rw [hps_live]; exact hnext_eq
    have hpub_map : AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed (AspisRefine.Semantic.semanticPublic sp0) =
        AspisRefine.WideW1X.pubE (pubOfWithdrawal p compiled) := by
      rw [hpubPA] at hsp0
      unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public at hsp0
      have hsp_v := Result.ok_injective hsp0; rw [← hsp_v]; rfl
    exact AspisRefine.TransitionW11.validate_transition_ok_of_nonCarry sp0
      (pubOfWithdrawal p compiled) hpub_map hpubCanon hprov hwh.1.2
  exact ⟨hpre, hcons, hpa_after⟩

/-! ## 3. `absPublic` Bridge from `ProverAspis.r0.Public.public_bytes` -/

theorem absPublic_trPublic_of_public_bytes
    (pubPA : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (out : alloc.vec.Vec U8) (pub : AspisRR.Public)
    (hout : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pubPA = ok (.Ok out))
    (hpubOf : AspisRefine.Semantic.publicOfBytes (out.val.map AspisRefine.Semantic.byteAbs) = some pub) :
    AspisRefine.Semantic.absPublic (CpLink.VerifyBridge.trPublic pubPA) = ok (some pub) := by
  have hx1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (CpLink.VerifyBridge.trPublic pubPA) = ok (.Ok (CpLink.VerifyBridge.mapVec id out)) := by
    simpa [HasTr.tr, mapCoreResult] using (CpLink.VerifyBridge.pa_public_bytes_lift pubPA (.Ok out) hout).1
  unfold AspisRefine.Semantic.absPublic
  rw [hx1, bind_ok]
  dsimp only
  congr 1
  have hmv : (CpLink.VerifyBridge.mapVec id out).val = out.val := by
    rw [CpLink.VerifyBridge.mapVec, alloc.vec.Vec.from_val, List.map_id]
  rw [hmv]
  have hba : (fun b : U8 => (⟨b.val, b.hBounds⟩ : Fin 256)) = AspisRefine.Semantic.byteAbs := by
    funext b; apply Fin.ext; simp [AspisRefine.Semantic.byteAbs, Nat.mod_eq_of_lt b.hBounds]
  simpa [hba] using hpubOf

end CpAlign
end
