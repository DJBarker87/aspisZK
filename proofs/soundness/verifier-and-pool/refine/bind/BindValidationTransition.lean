import BindValidationPayment
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic.BindValidation
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1
open AspisRefine.Relation (bind_ok_inv)

/-- Shared control flow of the two pinned frontier-validation loops. The error
value is a parameter because the source validators use different error enums. -/
def frontierCheck {β : Type} (bad : β) (a : FrontierArray) (level : Usize) :
    Result (core.result.Result Unit β) :=
  loop (fun level => do
    let s ← lift (Array.to_slice a)
    let i := Slice.len s
    if level < i then
      let a1 ← Array.index_usize a level
      let b ← pair_tree_profile.digest_is_canonical a1
      if b then
        let next ← lift (Usize.wrapping_add level 1#usize)
        Result.ok (ControlFlow.cont next)
      else Result.ok (ControlFlow.done (.Err bad))
    else Result.ok (ControlFlow.done (.Ok ()))) level

theorem frontier_suffix {β : Type} (bad : β) (a : FrontierArray)
    (n : Nat) (i : Usize) (hi : i.val + n = 20)
    (h : frontierCheck bad a i = .ok (.Ok ())) :
    ∀ j : Fin 20, i.val ≤ j.val → ∀ x ∈ (arrayAt a j).val, CanonM31 x := by
  induction n generalizing i with
  | zero => intro j hj; omega
  | succ n ih =>
    have hb : i.val < 20 := by omega
    have hidx := array_index_at a i hb
    have hlen : Slice.len (Array.to_slice a) = 20#usize := by
      apply UScalar.val_eq_imp
      simpa using a.property
    have hg : i < 20#usize := by change i.val < 20; exact hb
    unfold frontierCheck at h
    rw [loop.eq_1] at h
    simp only [bind_lift, hlen, hg, ↓reduceIte,
      hidx, bind_ok] at h
    rw [Aeneas.Std.bind_assoc] at h
    obtain ⟨b,hb',h⟩ := bind_ok_inv _ _ _ h
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_lift, bind_ok] at h
    · simp at h
    · have hc := tree_digest_canonical _ hb'
      have hn := small_increment i hb
      have ht : frontierCheck bad a (Usize.wrapping_add i 1#usize) = .ok (.Ok ()) := by
        simpa only [frontierCheck, bind_lift, bind_ok, hlen] using h
      have tail := ih (Usize.wrapping_add i 1#usize) (by omega) ht
      intro j hj
      by_cases he : j.val = i.val
      · have : j = ⟨i.val,hb⟩ := Fin.ext he
        simpa only [this] using hc
      · exact tail j (by omega)

theorem snapshot_frontier
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (h : pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 s = .ok (.Ok ())) :
    ∀ i, ∀ x ∈ (arrayAt s.frontier i).val, CanonM31 x := by
  have hs : pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop s.frontier 0#usize = .ok (.Ok ()) := by
    unfold pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 at h
    trace_success h
    all_goals (subst_vars; assumption)
  have hs' : frontierCheck pair_tree_profile.PoolV1PairLiveSnapshotErrorV1.NonCanonicalDigest s.frontier 0#usize = .ok (.Ok ()) := by
    simpa only [pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop,
      pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1_loop.body, frontierCheck] using hs
  exact fun i => frontier_suffix _ s.frontier 20 0#usize (by decide) hs' i (by change 0 ≤ i.val; omega)

theorem afterstate_canonical
    (s : pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (h : pair_terminal.validate_verified_afterstate s = .ok (.Ok ())) :
    (∀ x ∈ s.next_root.val, CanonM31 x) ∧
    (∀ i, ∀ x ∈ (arrayAt s.next_frontier i).val, CanonM31 x) := by
  unfold pair_terminal.validate_verified_afterstate at h
  split at h
  · simp at h
  · obtain ⟨i,_,h⟩ := bind_ok_inv _ _ _ h
    split at h
    · simp at h
    · obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · simp at h
      · have hs : frontierCheck pair_terminal.PoolV1PairVerifierTransportErrorV1.NonCanonicalAfterstate s.next_frontier 0#usize = .ok (.Ok ()) := by
          simpa only [pair_terminal.validate_verified_afterstate_loop,
            pair_terminal.validate_verified_afterstate_loop.body, frontierCheck] using h
        exact ⟨tree_digest_canonical _ hb,
          fun i => frontier_suffix _ s.next_frontier 20 0#usize (by decide) hs i (by change 0 ≤ i.val; omega)⟩

theorem snapshot_encoder_validated
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1) (out out' : Slice U8)
    (h : pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1 s out = .ok (.Ok (),out')) :
    pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 s = .ok (.Ok ()) := by
  unfold pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1 at h
  trace_success h
  all_goals (subst_vars; assumption)

theorem afterstate_encoder_validated
    (s : pair_terminal.PoolV1PairVerifiedAfterstateV1) (out : Array U8 688#usize)
    (h : pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 s = .ok (.Ok out)) :
    pair_terminal.validate_verified_afterstate s = .ok (.Ok ()) := by
  unfold pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 at h
  trace_success h
  all_goals (subst_vars; assumption)

theorem transition_canonical (t : Transition) (out out' : Slice U8)
    (h : pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 t out = .ok (.Ok (),out')) :
    CanonTransitionBytes t := by
  have hs : ∃ input output,
      pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1 t.live_snapshot input = .ok (.Ok (),output) := by
    unfold pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 at h
    trace_success h
    all_goals (subst_vars; exact ⟨_, _, by assumption⟩)
  have ha : ∃ output,
      pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 t.candidate_afterstate = .ok (.Ok output) := by
    unfold pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 at h
    trace_success h
    all_goals
      cases (‹Option U64›) <;>
        simp only [Result.ok.injEq, Prod.mk.injEq] at * <;>
        (try rcases ‹_ ∧ _› with ⟨rfl, rfl⟩) <;>
        exact ⟨_, by assumption⟩
  obtain ⟨input,output,hs⟩ := hs
  obtain ⟨output',ha⟩ := ha
  exact ⟨snapshot_frontier _ (snapshot_encoder_validated _ _ _ hs),
    afterstate_canonical _ (afterstate_encoder_validated _ _ ha)⟩

#print axioms snapshot_encoder_validated
#print axioms afterstate_encoder_validated
#print axioms transition_canonical
#print axioms frontier_suffix
#print axioms snapshot_frontier
#print axioms afterstate_canonical
end AspisRefine.Semantic.BindValidation
