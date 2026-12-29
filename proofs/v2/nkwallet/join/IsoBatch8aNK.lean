import nkwallet.join.IsoEngine8NK

noncomputable section
open Lean Elab Command Aeneas Aeneas.Std Result V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8 V2.ClientProof.Iso8NK.Engine

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Pre-prove `build_pool_v1_pair_forest_copy_row_schedule_v1` subcalls, then discharge
-- its single `Vec::try_reserve_exact` call via `TryReserveAllocations.copy_links_{client,prover}`.
run_cmd liftTermElabM do
  let preRoots := [
    ``AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1,
    ``AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths,
    ``AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0,
    ``AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1,
    ``AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts
  ]
  let mut st : IsoState := {}
  for r in preRoots do
    let (thm, st') ← (proveDecl r).run st
    st := st'
    logInfo m!"PRE OK {thm}"

namespace V2.ClientProof.Iso8NK.ScheduleHelpers

private theorem admissible_eq_ok {B : Type} (v : B) (P : Prop) :
    Lean.Order.admissible (fun r : Result B => r = ok v → P) := by
  intro c hc hAll hEq
  unfold Result at c hc hAll hEq
  exact hAll _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc hEq) rfl

private theorem ok_bind_elim {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (Std.bind x f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | div =>
    rw [bind_div] at h
    have hm := congrArg Result.match h
    simp [Result.match.div, Result.match.ok] at hm
  | vis e k =>
    rw [bind_vis] at h
    have hm := congrArg Result.match h
    simp [Result.match.vis, Result.match.ok] at hm
  | ret a =>
    rw [bind_ok] at h
    exact ⟨a, rfl, h⟩

private theorem ok_cf_elim {α β : Type} {x : Result (ControlFlow α β)}
    {f : α → Result β} {b : β}
    (h : (Std.bind x (fun | .cont a => f a | .done r => ok r)) = ok b) :
    (∃ a, x = ok (.cont a) ∧ f a = ok b) ∨ x = ok (.done b) := by
  obtain ⟨cf, hcf, hf⟩ := ok_bind_elim h
  cases cf with
  | cont a => exact Or.inl ⟨a, hcf, hf⟩
  | done r =>
    have hr := Result.ok_injective hf
    subst hr
    exact Or.inr hcf

private theorem copy_schedule_v1_len_le_127 :
    ∀ val,
      AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 =
        ok (core.result.Result.Ok val) →
      val.val.length ≤ 127 := by
  intro val h
  unfold AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 at h
  have hloop : ∀ (iter : core.ops.range.Range Usize)
      (links : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1),
      AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1
        iter links = ok (core.result.Result.Ok val) → val.val.length ≤ 127 := by
    have hind := @loop.fixpoint_induct
      (core.ops.range.Range Usize × alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
      (core.result.Result (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
        AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
      (fun p => AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1.body p.1 p.2)
      (fun f => ∀ p, f p = ok (core.result.Result.Ok val) → val.val.length ≤ 127)
    intro iter links hl
    refine hind ?_ ?_ (iter, links) hl
    · exact Lean.Order.admissible_pi_apply
        (fun _ r => r = ok (core.result.Result.Ok val) → val.val.length ≤ 127)
        (fun _ => admissible_eq_ok (core.result.Result.Ok val) (val.val.length ≤ 127))
    · intro f ih p hp
      dsimp only at hp
      rcases ok_cf_elim hp with ⟨q, hbody, hfq⟩ | hbody
      · exact ih q hfq
      · unfold AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1.body at hbody
        obtain ⟨⟨opt, iter1⟩, _, hbody⟩ := ok_bind_elim hbody
        cases opt with
        | some level =>
          obtain ⟨o1, _, hbody⟩ := ok_bind_elim hbody
          cases o1 with
          | none =>
            have hc := ControlFlow.done.inj (Result.ok_injective hbody)
            cases hc
          | some row =>
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            cases Result.ok_injective hbody
        | none =>
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨o1, _, hbody⟩ := ok_bind_elim hbody
          cases o1 with
          | none =>
            have hc := ControlFlow.done.inj (Result.ok_injective hbody)
            cases hc
          | some row =>
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨links12, _, hbody⟩ := ok_bind_elim hbody
            by_cases hne : alloc.vec.Vec.len links12 ≠ AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1
            · have hb : (alloc.vec.Vec.len links12 != AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1) = true :=
                bne_iff_ne.mpr hne
              simp only [hb, ↓reduceIte] at hbody
              have hc := ControlFlow.done.inj (Result.ok_injective hbody)
              cases hc
            · push Not at hne
              have hb : (alloc.vec.Vec.len links12 != AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1) = false := by
                simp [hne]
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbody
              obtain ⟨r, _, hbody⟩ := ok_bind_elim hbody
              obtain ⟨cf, hcf, hbody⟩ := ok_bind_elim hbody
              cases r with
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
                have hcf' := Result.ok_injective hcf
                subst hcf'
                have heq := core.result.Result.Ok.inj (ControlFlow.done.inj (Result.ok_injective hbody))
                subst heq
                have hval : links12.val.length = 127 := by
                  have hv := congrArg UScalar.val hne
                  unfold AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1 at hv
                  simpa [alloc.vec.Vec.len] using hv
                omega
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
                have hcf' := Result.ok_injective hcf
                subst hcf'
                obtain ⟨r1, hr1, hbody⟩ := ok_bind_elim hbody
                simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, bind_tc_ok] at hr1
                have hr1' := Result.ok_injective hr1
                subst hr1'
                have hc := ControlFlow.done.inj (Result.ok_injective hbody)
                cases hc
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  exact hloop _ _ h

private theorem vec_push_len {α : Type} (v v' : alloc.vec.Vec α) (x : α)
    (h : alloc.vec.Vec.push v x = ok v') : v'.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have heq := Result.ok_injective h; subst heq; simp
  · have hm := congrArg Result.match h
    simp [Result.fail, Result.match.vis, Result.match.ok] at hm

private theorem links_without_private_paths_len_le
    (s : Slice AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (out : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (h : AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths s = ok out) :
    out.val.length ≤ s.val.length := by
  have hloop : ∀ (links : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
      (idx : Usize),
      AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop s links idx = ok out →
      links.val.length ≤ idx.val → idx.val ≤ s.val.length → out.val.length ≤ s.val.length := by
    have hind := @loop.fixpoint_induct
      (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 × Usize)
      (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
      (fun p => AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body s p.1 p.2)
      (fun f => ∀ p, f p = ok out → p.1.val.length ≤ p.2.val → p.2.val ≤ s.val.length → out.val.length ≤ s.val.length)
    intro links idx hl h1 h2
    refine hind ?_ ?_ (links, idx) hl h1 h2
    · exact Lean.Order.admissible_pi_apply
        (fun (p : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 × Usize) r =>
          r = ok out → p.1.val.length ≤ p.2.val → p.2.val ≤ s.val.length → out.val.length ≤ s.val.length)
        (fun p => admissible_eq_ok out (p.1.val.length ≤ p.2.val → p.2.val ≤ s.val.length → out.val.length ≤ s.val.length))
    · intro f ih p hp hle1 hle2
      dsimp only at hp
      rcases ok_cf_elim hp with ⟨q, hbody, hfq⟩ | hbody
      · unfold AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body at hbody
        by_cases hlt : p.2 < Slice.len s
        · simp only [hlt, ↓reduceIte] at hbody
          obtain ⟨link, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨⟨kind, b⟩, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨links1, hlinks1, hbody⟩ := ok_bind_elim hbody
          obtain ⟨idx1, hidx1, hbody⟩ := ok_bind_elim hbody
          have hq := ControlFlow.cont.inj (Result.ok_injective hbody)
          subst hq
          have hidx1_val : idx1.val = p.2.val + 1 := by
            have heq := Result.ok_injective hidx1
            subst heq
            have hlt_v : p.2.val < s.val.length := hlt
            have hs_lt : s.val.length ≤ Usize.max := s.property
            have hlt2 : p.2.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have hmax : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
                rcases System.Platform.numBits_eq with hnb' | hnb' <;>
                  simp [Usize.max, Usize.numBits, UScalarTy.numBits, hnb']
              omega
            change (UScalar.wrapping_add p.2 1#usize).val = p.2.val + 1
            rw [UScalar.wrapping_add_val_eq]
            exact Nat.mod_eq_of_lt (by simpa [UScalar.size, Usize.size, Usize.numBits] using hlt2)
          have hlinks1_le : links1.val.length ≤ p.1.val.length + 1 := by
            cases b with
            | true =>
              simp only [↓reduceIte] at hlinks1
              have heq := Result.ok_injective hlinks1; subst heq; omega
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hlinks1
              have hp_len := vec_push_len p.1 links1 _ hlinks1
              omega
          have hlt_v : p.2.val < s.val.length := hlt
          exact ih (links1, idx1) hfq (by dsimp only; omega) (by dsimp only; omega)
        · simp only [hlt, ↓reduceIte] at hbody
          cases Result.ok_injective hbody
      · unfold AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body at hbody
        by_cases hlt : p.2 < Slice.len s
        · simp only [hlt, ↓reduceIte] at hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          cases Result.ok_injective hbody
        · simp only [hlt, ↓reduceIte] at hbody
          have heq := ControlFlow.done.inj (Result.ok_injective hbody)
          subst heq
          omega
  exact hloop (alloc.vec.Vec.new _) 0#usize h (by simp [alloc.vec.Vec.new]) (Nat.zero_le _)

private theorem vec_index_mut_preserves_len {α : Type}
    (v : alloc.vec.Vec α) (k : Usize) (x : α) (bk : α → alloc.vec.Vec α)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v k = ok (x, bk)) :
    ∀ y, (bk y).val.length = v.val.length := by
  intro y
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice at h
  dsimp only [core.slice.index.SliceIndex.index_mut] at h
  obtain ⟨⟨el, s_bk⟩, him, hret⟩ := ok_bind_elim h
  unfold core.slice.index.Usize.index_mut Slice.index_mut_usize at him
  obtain ⟨_, _, hset⟩ := ok_bind_elim him
  have h1 := Result.ok_injective hset
  cases h1
  have h2 := Result.ok_injective hret
  cases h2
  simp [Slice.set, Slice.setAtNat, alloc.vec.Vec.val]

private theorem forest_schedule_loop0_len_eq
    (links out : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (idx : Usize)
    (h : AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0
      links idx = ok out) :
    out.val.length = links.val.length := by
  have hind := @loop.fixpoint_induct
    (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 × Usize)
    (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (fun p => AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body p.1 p.2)
    (fun f => ∀ p, f p = ok out → out.val.length = p.1.val.length)
  refine hind ?_ ?_ (links, idx) h
  · exact Lean.Order.admissible_pi_apply
      (fun (p : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 × Usize) r =>
        r = ok out → out.val.length = p.1.val.length)
      (fun p => admissible_eq_ok out (out.val.length = p.1.val.length))
  · intro f ih p hp
    dsimp only at hp
    rcases ok_cf_elim hp with ⟨q, hbody, hfq⟩ | hbody
    · unfold AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body at hbody
      by_cases hlt : p.2 < alloc.vec.Vec.len p.1
      · simp only [hlt, ↓reduceIte] at hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨ls1, hls1, hbody⟩ := ok_bind_elim hbody
        have hlen1 : ls1.val.length = p.1.val.length := by
          split at hls1
          · obtain ⟨_, _, hls1⟩ := ok_bind_elim hls1
            obtain ⟨_, _, hls1⟩ := ok_bind_elim hls1
            obtain ⟨⟨x, bk⟩, hmut, hls1⟩ := ok_bind_elim hls1
            obtain ⟨_, _, hls1⟩ := ok_bind_elim hls1
            have heq := Result.ok_injective hls1; subst heq
            exact vec_index_mut_preserves_len p.1 p.2 x bk hmut _
          · have heq := Result.ok_injective hls1; subst heq; rfl
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨ls2, hls2, hbody⟩ := ok_bind_elim hbody
        have hlen2 : ls2.val.length = ls1.val.length := by
          split at hls2
          · obtain ⟨_, _, hls2⟩ := ok_bind_elim hls2
            obtain ⟨_, _, hls2⟩ := ok_bind_elim hls2
            obtain ⟨⟨x, bk⟩, hmut, hls2⟩ := ok_bind_elim hls2
            obtain ⟨_, _, hls2⟩ := ok_bind_elim hls2
            have heq := Result.ok_injective hls2; subst heq
            exact vec_index_mut_preserves_len ls1 p.2 x bk hmut _
          · have heq := Result.ok_injective hls2; subst heq; rfl
        obtain ⟨idx1, _, hbody⟩ := ok_bind_elim hbody
        have hq := ControlFlow.cont.inj (Result.ok_injective hbody)
        subst hq
        rw [ih (ls2, idx1) hfq, hlen2, hlen1]
      · simp only [hlt, ↓reduceIte] at hbody
        cases Result.ok_injective hbody
    · unfold AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body at hbody
      by_cases hlt : p.2 < alloc.vec.Vec.len p.1
      · simp only [hlt, ↓reduceIte] at hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        cases Result.ok_injective hbody
      · simp only [hlt, ↓reduceIte] at hbody
        have heq := ControlFlow.done.inj (Result.ok_injective hbody)
        subst heq; rfl

end V2.ClientProof.Iso8NK.ScheduleHelpers

namespace V2.ClientProof.Iso8NK.GenThm8NK

private theorem usize_wrapping_mul_3_24 : Std.Usize.wrapping_mul 3#usize 24#usize = 72#usize := by
  apply UScalar.val_eq_imp
  change (UScalar.wrapping_mul 3#usize 24#usize).val = (72#usize).val
  rw [UScalar.wrapping_mul_val_eq]
  rcases System.Platform.numBits_eq with hnb | hnb <;>
    simp [Usize.size, Usize.numBits, hnb]

theorem AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1
    (halloc : TryReserveAllocations) :
    RelResult
      (RelCoreResult
        (RelVec GenRel8NK.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
        GenRel8NK.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
      _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1
      _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 := by
  unfold _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1
         _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1
  have hsched := GenThm8NK.AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 halloc
  cases hc0 : _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 with
  | div =>
    rw [hc0] at hsched
    cases hp0 : _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 with
    | div => simp [bind_div, RelResult, Result.match.div]
    | _ => rw [hp0] at hsched; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hsched
  | vis e k =>
    rw [hc0] at hsched
    cases hp0 : _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 with
    | vis e2 k2 =>
      rw [hp0] at hsched; simp only [RelResult, Result.match.vis] at hsched; subst hsched
      simp [bind_vis, RelResult, Result.match.vis]
    | _ => rw [hp0] at hsched; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hsched
  | ret r1 =>
    rw [hc0] at hsched
    cases hp0 : _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 with
    | div => rw [hp0] at hsched; simp [RelResult, Result.match.div, Result.match.ok] at hsched
    | vis _ _ => rw [hp0] at hsched; simp [RelResult, Result.match.vis, Result.match.ok] at hsched
    | ret r2 =>
      rw [hp0] at hsched; simp only [RelResult, Result.match.ok] at hsched
      simp only [bind_ok]
      cases r1 with
      | Err e1 =>
        cases r2 with
        | Ok _ => exact False.elim hsched
        | Err e2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          exact relResult_ok hsched
      | Ok val1 =>
        cases r2 with
        | Err _ => exact False.elim hsched
        | Ok val2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hval1_len : val1.val.length ≤ 127 := ScheduleHelpers.copy_schedule_v1_len_le_127 val1 hc0
          have hsched_slice : RelSlice GenRel8NK.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1
              (alloc.vec.Vec.deref val1) (alloc.vec.Vec.deref val2) := by
            simpa [RelCoreResult, RelVec, RelSlice, alloc.vec.Vec.deref] using hsched
          have hfilt := GenThm8NK.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths halloc
            (alloc.vec.Vec.deref val1) (alloc.vec.Vec.deref val2) hsched_slice
          cases hf1 : _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths (alloc.vec.Vec.deref val1) with
          | div =>
            rw [hf1] at hfilt
            cases hf2 : _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths (alloc.vec.Vec.deref val2) with
            | div => simp [bind_div, RelResult, Result.match.div]
            | _ => rw [hf2] at hfilt; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hfilt
          | vis _ _ =>
            rw [hf1] at hfilt
            cases hf2 : _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths (alloc.vec.Vec.deref val2) with
            | vis _ _ =>
              rw [hf2] at hfilt; simp only [RelResult, Result.match.vis] at hfilt; subst hfilt
              simp [bind_vis, RelResult, Result.match.vis]
            | _ => rw [hf2] at hfilt; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hfilt
          | ret ls1 =>
            rw [hf1] at hfilt
            cases hf2 : _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths (alloc.vec.Vec.deref val2) with
            | div => rw [hf2] at hfilt; simp [RelResult, Result.match.div, Result.match.ok] at hfilt
            | vis _ _ => rw [hf2] at hfilt; simp [RelResult, Result.match.vis, Result.match.ok] at hfilt
            | ret ls2 =>
              rw [hf2] at hfilt; simp only [RelResult, Result.match.ok] at hfilt
              simp only [bind_ok]
              have hls1_len : ls1.val.length ≤ 127 :=
                le_trans (ScheduleHelpers.links_without_private_paths_len_le _ _ hf1) (by simpa [alloc.vec.Vec.deref] using hval1_len)
              have hlp0 := GenThm8NK.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0
                halloc ls1 ls2 hfilt 0#usize 0#usize rfl
              cases hl1 : _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 ls1 0#usize with
              | div =>
                rw [hl1] at hlp0
                cases hl2 : _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 ls2 0#usize with
                | div => simp [bind_div, RelResult, Result.match.div]
                | _ => rw [hl2] at hlp0; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hlp0
              | vis _ _ =>
                rw [hl1] at hlp0
                cases hl2 : _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 ls2 0#usize with
                | vis _ _ =>
                  rw [hl2] at hlp0; simp only [RelResult, Result.match.vis] at hlp0; subst hlp0
                  simp [bind_vis, RelResult, Result.match.vis]
                | _ => rw [hl2] at hlp0; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hlp0
              | ret links1_c =>
                rw [hl1] at hlp0
                cases hl2 : _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 ls2 0#usize with
                | div => rw [hl2] at hlp0; simp [RelResult, Result.match.div, Result.match.ok] at hlp0
                | vis _ _ => rw [hl2] at hlp0; simp [RelResult, Result.match.vis, Result.match.ok] at hlp0
                | ret links1_p =>
                  rw [hl2] at hlp0; simp only [RelResult, Result.match.ok] at hlp0
                  simp only [bind_ok, lift]
                  have hlinks1_len : links1_c.val.length ≤ 127 := by
                    rw [ScheduleHelpers.forest_schedule_loop0_len_eq ls1 links1_c 0#usize hl1]; exact hls1_len
                  have h72_c : Std.Usize.wrapping_mul 3#usize
                      _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 72#usize := by
                    unfold _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1
                    exact usize_wrapping_mul_3_24
                  have h72_p : Std.Usize.wrapping_mul 3#usize
                      _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 72#usize := by
                    unfold _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1
                    exact usize_wrapping_mul_3_24
                  rw [h72_c, h72_p]
                  apply relResult_bind (alloc_try_reserve_copy_links halloc _ links1_c links1_p hlp0 hlinks1_len)
                  intro pr1 pr2 hpr
                  rcases pr1 with ⟨rc1, links2_c⟩
                  rcases pr2 with ⟨rc2, links2_p⟩
                  rcases hpr with ⟨hrc, hlinks2⟩
                  cases rc1 with
                  | Err _ => cases rc2 with | Ok _ => exact False.elim hrc | Err _ => exact relResult_ok trivial
                  | Ok _ =>
                    cases rc2 with
                    | Err _ => exact False.elim hrc
                    | Ok _ =>
                      apply relResult_bind
                        (GenThm8NK.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1
                          halloc links2_c links2_p hlinks2 none none trivial 0#usize 0#usize rfl)
                      intro p1 p2 hp
                      rcases p1 with ⟨links3_c, fail_c⟩
                      rcases p2 with ⟨links3_p, fail_p⟩
                      rcases hp with ⟨hlinks3, hfail⟩
                      cases fail_c with
                      | some ef1 =>
                        cases fail_p with
                        | none => exact False.elim hfail
                        | some ef2 => exact relResult_ok hfail
                      | none =>
                        cases fail_p with
                        | some _ => exact False.elim hfail
                        | none =>
                          have hlen_eq : alloc.vec.Vec.len links3_c = alloc.vec.Vec.len links3_p := by
                            apply UScalar.val_eq_imp
                            simpa [alloc.vec.Vec.len] using hlinks3.length_eq
                          have hconst : _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 =
                              _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 := by
                            unfold _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1
                                   _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1
                            rfl
                          have hbranch :
                              RelResult
                                (RelCoreResult
                                  (RelVec GenRel8NK.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
                                  GenRel8NK.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
                                (if (alloc.vec.Vec.len links3_c != _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = true then
                                  ok (core.result.Result.Err _root_.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1.Shape)
                                else do
                                  let r2 ← _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts links3_c.deref
                                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
                                  match cf1 with
                                  | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok links3_c)
                                  | core.ops.control_flow.ControlFlow.Break residual =>
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                      (alloc.vec.Vec _root_.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
                                      (core.convert.FromSame _root_.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
                                      residual)
                                (if (alloc.vec.Vec.len links3_p != _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = true then
                                  ok (core.result.Result.Err _root_.AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1.Shape)
                                else do
                                  let r2 ← _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts links3_p.deref
                                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
                                  match cf1 with
                                  | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok links3_p)
                                  | core.ops.control_flow.ControlFlow.Break residual =>
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                      (alloc.vec.Vec _root_.AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
                                      (core.convert.FromSame _root_.AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
                                      residual) := by
                            by_cases hne : alloc.vec.Vec.len links3_c ≠ _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1
                            · have hne_p : alloc.vec.Vec.len links3_p ≠ _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 := by
                                rw [← hlen_eq, ← hconst]; exact hne
                              have h1 : (alloc.vec.Vec.len links3_c != _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = true :=
                                bne_iff_ne.mpr hne
                              have h2 : (alloc.vec.Vec.len links3_p != _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = true :=
                                bne_iff_ne.mpr hne_p
                              simp only [h1, h2, ↓reduceIte]
                              exact relResult_ok trivial
                            · push Not at hne
                              have heq_p : alloc.vec.Vec.len links3_p = _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 := by
                                rw [← hlen_eq, ← hconst]; exact hne
                              have h1 : (alloc.vec.Vec.len links3_c != _root_.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = false := by
                                simp [hne]
                              have h2 : (alloc.vec.Vec.len links3_p != _root_.AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = false := by
                                simp [heq_p]
                              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
                              have hlinks3_slice : RelSlice GenRel8NK.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1
                                  (alloc.vec.Vec.deref links3_c) (alloc.vec.Vec.deref links3_p) := by
                                simpa [RelVec, RelSlice, alloc.vec.Vec.deref] using hlinks3
                              apply relResult_bind
                                (GenThm8NK.AspisV2ClientPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts halloc
                                  (alloc.vec.Vec.deref links3_c) (alloc.vec.Vec.deref links3_p) hlinks3_slice)
                              intro ec1 ec2 hec
                              cases ec1 <;> cases ec2
                              · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                exact relResult_ok hlinks3
                              · exact False.elim hec
                              · exact False.elim hec
                              · simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                  core.convert.FromSame.from, bind_ok, bind_tc_ok]
                                exact relResult_ok hec
                          exact hbranch

end V2.ClientProof.Iso8NK.GenThm8NK

-- Pre-seed `transport.Variant.Insts.CoreCmpPartialEqVariant.eq` (uses `read_discriminant`)
run_cmd liftTermElabM do
  let mut st : IsoState := {}
  let (thm, st') ← (proveDecl ``AspisV2ClientPin8.transport.Variant.tag).run st
  st := st'
  logInfo m!"PRE OK {thm}"

namespace V2.ClientProof.Iso8NK.GenThm8NK

theorem AspisV2ClientPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
    (_agree : TryReserveAllocations)
    (a1 : _root_.AspisV2Client.transport.Variant)
    (a2 : _root_.AspisV2Prover.transport.Variant)
    (ha : GenRel8NK.AspisV2Client.transport.Variant a1 a2)
    (b1 : _root_.AspisV2Client.transport.Variant)
    (b2 : _root_.AspisV2Prover.transport.Variant)
    (hb : GenRel8NK.AspisV2Client.transport.Variant b1 b2) :
    RelResult Eq
      (_root_.AspisV2ClientPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq a1 b1)
      (_root_.AspisV2ProverPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first
    | exact False.elim ha
    | exact False.elim hb
    | (unfold _root_.AspisV2ClientPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
         _root_.AspisV2ProverPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq;
       exact relResult_ok rfl)

end V2.ClientProof.Iso8NK.GenThm8NK

-- Phase 1a: prep functions and `sample_mask_h1_padding_row` (needed by the single `partial_fixpoint`)
run_cmd liftTermElabM do
  let roots := [
    ``AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new,
    ``AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt_loop,
    ``AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24,
    ``AspisV2ClientPin8.f5w24_prover.derive_balanced_d,
    ``AspisV2ClientPin8.f5w24_prover.derive_balanced_h_padding,
    ``AspisV2ClientPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_row,
    ``AspisV2ClientPin8.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  ]
  let mut st : IsoState := {}
  for r in roots do
    let (thm, st') ← (proveDecl r).run st
    st := st'
    logInfo m!"OK {thm} (total={st.proved.toList.length}, indRels={st.indRels.toList.length})"

-- Phase 1b: the unique `partial_fixpoint` function in the entire prover crate
namespace V2.ClientProof.Iso8NK.GenThm8NK

private theorem usize_numBits_gt_10 : 10 < UScalarTy.Usize.numBits := by
  have h := System.Platform.numBits_eq
  change 10 < System.Platform.numBits
  rcases h with h | h <;> omega

private theorem usize_two_pow_gt_1024 : 1024 < 2 ^ UScalarTy.Usize.numBits := by
  have h := System.Platform.numBits_eq
  change 1024 < 2 ^ System.Platform.numBits
  rcases h with h | h <;> rw [h] <;> decide

private theorem state_only_poseidon_trace_rows_client :
    _root_.AspisV2ClientPin8.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize := by
  unfold _root_.AspisV2ClientPin8.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  change UScalar.shiftLeft_IScalar 1#usize 10#i32 = ok 1024#usize
  unfold UScalar.shiftLeft_IScalar
  have hc1 : (0 : Int) ≤ (10#i32).val := by decide
  simp only [hc1, ↓reduceIte]
  unfold UScalar.shiftLeft
  have h10 : (10#i32).toNat = 10 := by decide
  rw [h10]
  have hlt : 10 < UScalarTy.Usize.numBits := usize_numBits_gt_10
  simp only [hlt, ↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  have h1 : (1#usize).val = 1 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  change ((1#usize).bv <<< 10).toNat = (1024#usize).val
  rw [BitVec.toNat_shiftLeft, h1024]
  change (1#usize).val <<< 10 % 2 ^ UScalarTy.Usize.numBits = 1024
  rw [h1]
  exact Nat.mod_eq_of_lt usize_two_pow_gt_1024

private theorem state_only_poseidon_trace_rows_prover (agree : TryReserveAllocations) :
    _root_.AspisV2ProverPin8.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize := by
  have h := GenThm8NK.AspisV2ClientPin8.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS agree
  rw [state_only_poseidon_trace_rows_client] at h
  cases hp : _root_.AspisV2ProverPin8.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS with
  | ret v =>
    rw [hp] at h
    simp only [RelResult, Result.match.ok] at h
    subst h; rfl
  | div => rw [hp] at h; simp [RelResult, Result.match.ok, Result.match.div] at h
  | vis e k => rw [hp] at h; simp [RelResult, Result.match.ok, Result.match.vis] at h

private theorem sample_mask_h1_padding_from_aux
    (agree : TryReserveAllocations)
    (H1 H2 : Type) (RH : H1 → H2 → Prop)
    (d1 : _root_.AspisV2Client.aspis_core.digest.Digest32 H1)
    (d2 : _root_.AspisV2Prover.aspis_core.digest.Digest32 H2)
    (hd : GenRel8NK.AspisV2Client.aspis_core.digest.Digest32 H1 H2 RH d1 d2)
    (a1 a2 : Std.Array Bool 1024#usize) (ha : RelArray Eq a1 a2)
    (dep : Usize) :
    ∀ (k : Nat) (row : Usize)
      (e1 : _root_.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1)
      (e2 : _root_.AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander H2)
      (_ : GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1 H2 RH e1 e2)
      (v1 : alloc.vec.Vec _root_.AspisV2Client.aspis_core.field.QM31)
      (v2 : alloc.vec.Vec _root_.AspisV2Prover.aspis_core.field.QM31)
      (_ : RelVec GenRel8NK.AspisV2Client.aspis_core.field.QM31 v1 v2),
      1024 - row.val ≤ k →
      RelResult
        (RelProd
          (RelCoreResult (RelVec GenRel8NK.AspisV2Client.aspis_core.field.QM31)
            GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.StateOnlyMaskBuildError)
          (GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1 H2 RH))
        (_root_.AspisV2ClientPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from d1 e1 v1 row a1 dep)
        (_root_.AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from d2 e2 v2 row a2 dep)
  | 0, row, e1, e2, he, v1, v2, hv, hk => by
    rw [_root_.AspisV2ClientPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from.eq_1,
        _root_.AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from.eq_1,
        state_only_poseidon_trace_rows_client, state_only_poseidon_trace_rows_prover agree,
        bind_ok, bind_ok]
    have hge : row ≥ 1024#usize := by
      change 1024 ≤ row.val
      omega
    simp only [hge, ↓reduceIte]
    exact relResult_ok ⟨hv, he⟩
  | k + 1, row, e1, e2, he, v1, v2, hv, hk => by
    rw [_root_.AspisV2ClientPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from.eq_1,
        _root_.AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from.eq_1,
        state_only_poseidon_trace_rows_client, state_only_poseidon_trace_rows_prover agree,
        bind_ok, bind_ok]
    by_cases hge : row ≥ 1024#usize
    · simp only [hge, ↓reduceIte]
      exact relResult_ok ⟨hv, he⟩
    · simp only [hge, ↓reduceIte]
      have hlt : row.val < 1024 := by
        have : ¬ (1024 ≤ row.val) := hge
        omega
      apply relResult_bind (rel_Array_index_usize Bool Bool Eq 1024#usize 1024#usize rfl a1 a2 ha row row rfl)
      intro b1 b2 hb
      apply relResult_bind
        (GenThm8NK.AspisV2ClientPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_row agree
          H1 H2 RH d1 d2 hd e1 e2 he row row rfl b1 b2 hb dep dep rfl)
      rintro ⟨r1, e1'⟩ ⟨r2, e2'⟩ ⟨hr, he'⟩
      dsimp only [uncurry]
      apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r1 r2 hr)
      intro cf1 cf2 hcf
      cases cf1 with
      | Continue val1 =>
        cases cf2 with
        | Break _ => cases hcf
        | Continue val2 =>
          apply relResult_bind (rel_Vec_push _ _ _ v1 v2 hv val1 val2 hcf)
          intro v1' v2' hv'
          simp only [lift, bind_ok]
          have hstep : (Std.Usize.wrapping_add row 1#usize).val = row.val + 1 := by
            have hmax : (1024 : Nat) < 2 ^ UScalarTy.Usize.numBits := usize_two_pow_gt_1024
            have h1 : (1#usize).val = 1 := rfl
            have hadd : (Std.Usize.wrapping_add row 1#usize).val =
                (row.val + (1#usize).val) % 2 ^ UScalarTy.Usize.numBits := by
              unfold Std.Usize.wrapping_add UScalar.wrapping_add UScalar.val
              exact BitVec.toNat_add row.bv (1#usize).bv
            rw [hadd, h1]
            exact Nat.mod_eq_of_lt (by omega)
          have hk' : 1024 - (Std.Usize.wrapping_add row 1#usize).val ≤ k := by omega
          exact sample_mask_h1_padding_from_aux agree H1 H2 RH d1 d2 hd a1 a2 ha dep
            k (Std.Usize.wrapping_add row 1#usize) e1' e2' he' v1' v2' hv' hk'
      | Break res1 =>
        cases cf2 with
        | Continue _ => cases hcf
        | Break res2 =>
          apply relResult_bind
            (rel_Result_from_residual _ _ _ _ _ _ _ _ _
              (core.convert.FromSame _) (core.convert.FromSame _)
              (rel_FromSame _ _ _) res1 res2 hcf)
          intro r1' r2' hr'
          exact relResult_ok ⟨hr', he'⟩

theorem AspisV2ClientPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from
    (agree : TryReserveAllocations)
    (H1 H2 : Type) (RH : H1 → H2 → Prop)
    (d1 : _root_.AspisV2Client.aspis_core.digest.Digest32 H1)
    (d2 : _root_.AspisV2Prover.aspis_core.digest.Digest32 H2)
    (hd : GenRel8NK.AspisV2Client.aspis_core.digest.Digest32 H1 H2 RH d1 d2)
    (e1 : _root_.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1)
    (e2 : _root_.AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander H2)
    (he : GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1 H2 RH e1 e2)
    (v1 : alloc.vec.Vec _root_.AspisV2Client.aspis_core.field.QM31)
    (v2 : alloc.vec.Vec _root_.AspisV2Prover.aspis_core.field.QM31)
    (hv : RelVec GenRel8NK.AspisV2Client.aspis_core.field.QM31 v1 v2)
    (row1 row2 : Usize) (hrow : row1 = row2)
    (a1 a2 : Std.Array Bool 1024#usize) (ha : RelArray Eq a1 a2)
    (dep1 dep2 : Usize) (hdep : dep1 = dep2) :
    RelResult
      (RelProd
        (RelCoreResult (RelVec GenRel8NK.AspisV2Client.aspis_core.field.QM31)
          GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.StateOnlyMaskBuildError)
        (GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1 H2 RH))
      (_root_.AspisV2ClientPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from d1 e1 v1 row1 a1 dep1)
      (_root_.AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_from d2 e2 v2 row2 a2 dep2) := by
  subst hrow; subst hdep
  exact sample_mask_h1_padding_from_aux agree H1 H2 RH d1 d2 hd a1 a2 ha dep1
    (1024 - row1.val) row1 e1 e2 he v1 v2 hv (Nat.le_refl _)

end V2.ClientProof.Iso8NK.GenThm8NK

-- Phase 1c: all remaining pre-commit roots + `commit_c1_f5`
run_cmd liftTermElabM do
  let roots := [
    ``AspisV2ClientPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    ``AspisV2ClientPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default,
    ``AspisV2ClientPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore,
    ``AspisV2ClientPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest,
    ``AspisV2ClientPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest,
    ``AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone,
    ``AspisV2ClientPin8.f5w24_prover.derive_salt_seed,
    ``AspisV2ClientPin8.aspis_core.field.M31.ZERO,
    ``AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCloneClone,
    ``AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreFmtDebug,
    ``AspisV2ClientPin8.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy,
    ``AspisV2ClientPin8.transport.Variant.coefficients,
    ``AspisV2ClientPin8.aspis_core.r0.merkle.C1_TAG,
    ``AspisV2ClientPin8.aspis_core.r0.merkle.C2_TAG,
    ``ClientHashNK.AspisV2ClientPin8.f5w24_prover.commit_c1_f5
  ]
  let mut st : IsoState := {}
  for r in roots do
    let (thm, st') ← (proveDecl r).run st
    st := st'
    logInfo m!"OK {thm} (new={st.proved.toList.length}, indRels={st.indRels.toList.length})"

#print axioms V2.ClientProof.Iso8NK.GenThm8NK.ClientHashNK.AspisV2ClientPin8.f5w24_prover.commit_c1_f5
