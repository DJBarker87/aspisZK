import CompilerRowPoseidonStmtRounds29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem sbox_loop2_eq29 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0 =
      aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 := by
  funext iter state constants
  rfl

theorem int_loop_val29 (platform : I1.PlatformWord64) (state res : Array U32 16#usize)
    (hcan : ∀ j, j < 16 → (state[j]!).val < pM25)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop1 { start := 0#usize, «end» := 14#usize } state = ok res) :
    ∀ j, j < 16 → (res[j]!).val = iterR29 (st25 state) 4 14 j := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1 at h
  have hloop := I1.loop_return_invariant
    (fun p : core.ops.range.Range Usize × Array U32 16#usize =>
      aspis_statement.poseidon2.permute_optimized_untraced_loop1.body p.1 p.2)
    (fun p => p.1.end.val = 14 ∧ p.1.start.val ≤ 14 ∧
      (∀ j, j < 16 → (p.2[j]!).val < pM25) ∧
      (∀ j, j < 16 → (p.2[j]!).val = iterR29 (st25 state) 4 p.1.start.val j))
    (fun b => ∀ j, j < 16 → (b[j]!).val = iterR29 (st25 state) 4 14 j) ?_
  · exact hloop ({ start := 0#usize, «end» := 14#usize }, state)
      ⟨rfl, by change (0:Nat) ≤ 14; omega, hcan, fun j _ => rfl⟩ res h
  · rintro ⟨iter, st⟩ ⟨he, hs, hcs, hval⟩ r hr
    dsimp only at he hs hcs hval
    have stp := int_body_step29 platform iter st r he hs hcs hr
    cases r with
    | cont p =>
      obtain ⟨iter1, a⟩ := p
      obtain ⟨he1, hs1, hlt, hav⟩ := stp
      show iter1.end.val = 14 ∧ iter1.start.val ≤ 14 ∧ (∀ j, j < 16 → (a[j]!).val < pM25) ∧
        (∀ j, j < 16 → (a[j]!).val = iterR29 (st25 state) 4 iter1.start.val j)
      have hn : ∀ j, j < 16 → (a[j]!).val = iterR29 (st25 state) 4 (iter.start.val + 1) j := by
        intro j hj
        rw [hav j hj, iterR_succ29 _ _ _ _ hj]
        exact applyRound_congr25 _ _ (fun k hk => hval k hk) _ j hj
      rw [hs1]
      refine ⟨he1, by omega, ?_, hn⟩
      intro j hj
      rw [hn j hj]
      exact iterR_lt29 _ _ _ (by omega) j hj
    | done b =>
      obtain ⟨hst, hb⟩ := stp
      show ∀ j, j < 16 → (b[j]!).val = _
      intro j hj
      rw [hb, hval j hj, hst]

theorem ext_final_body_step29 (platform : I1.PlatformWord64) (iter : core.ops.range.Range Usize)
    (state : Array U32 16#usize)
    (r' : ControlFlow (core.ops.range.Range Usize × Array U32 16#usize) (Array U32 16#usize))
    (he : iter.end.val = 4) (hs : iter.start.val ≤ 4) (hcan : ∀ j, j < 16 → (state[j]!).val < pM25)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body iter state = ok r') :
    match r' with
    | .cont (iter1, a) =>
        iter1.end.val = 4 ∧ iter1.start.val = iter.start.val + 1 ∧ iter.start.val < 4 ∧
        ∀ i : Nat, i < 16 → (a[i]!).val = applyRound25 (st25 state) (18 + iter.start.val) i
    | .done b => iter.start.val = 4 ∧ b = state := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2.body at h
  rw [sbox_loop2_eq29] at h
  obtain ⟨⟨o, iter'⟩, hn, h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none =>
    have hst := range_none29 platform 4 (by omega) iter iter' he hs hn
    have h' := Result.ok_injective h
    subst h'
    exact ⟨hst, rfl⟩
  | some rd =>
    obtain ⟨hl, hst', hend, hlt⟩ := range_some29 platform 4 (by omega) iter iter' rd he hs hn
    obtain ⟨cs, hcs, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨s1, hs1, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨s2, hs2, h⟩ := I1.bind_returns _ _ _ h
    have h' := Result.ok_injective h
    subst h'
    subst hl
    have rc := index_read _ _ _ hcs
    have hcc : ∀ j, j < 16 → (cs[j]!).val < pM25 := by
      intro j hj
      rw [rc]
      exact ext_final_canon29 _ hlt j hj
    have vs := sbox_loop_val29 platform state cs s1 hcan hcc hs1
    have ve := ext_lazy_val29 s1 s2 hs2
    refine ⟨by rw [hend]; exact he, hst', hlt, ?_⟩
    intro i hi
    rw [ve i hi, full_round_final29 _ _ (by omega), Nat.add_sub_cancel_left, ← rc]
    unfold fullRound25
    exact extLin_congr25 _ _ (fun j hj => vs j hj) i hi

theorem ext_final_loop_val29 (platform : I1.PlatformWord64) (state res : Array U32 16#usize)
    (hcan : ∀ j, j < 16 → (state[j]!).val < pM25)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop2 { start := 0#usize, «end» := 4#usize } state = ok res) :
    ∀ j, j < 16 → (res[j]!).val = iterR29 (st25 state) 18 4 j := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2 at h
  have hloop := I1.loop_return_invariant
    (fun p : core.ops.range.Range Usize × Array U32 16#usize =>
      aspis_statement.poseidon2.permute_optimized_untraced_loop2.body p.1 p.2)
    (fun p => p.1.end.val = 4 ∧ p.1.start.val ≤ 4 ∧
      (∀ j, j < 16 → (p.2[j]!).val < pM25) ∧
      (∀ j, j < 16 → (p.2[j]!).val = iterR29 (st25 state) 18 p.1.start.val j))
    (fun b => ∀ j, j < 16 → (b[j]!).val = iterR29 (st25 state) 18 4 j) ?_
  · exact hloop ({ start := 0#usize, «end» := 4#usize }, state)
      ⟨rfl, by change (0:Nat) ≤ 4; omega, hcan, fun j _ => rfl⟩ res h
  · rintro ⟨iter, st⟩ ⟨he, hs, hcs, hval⟩ r hr
    dsimp only at he hs hcs hval
    have stp := ext_final_body_step29 platform iter st r he hs hcs hr
    cases r with
    | cont p =>
      obtain ⟨iter1, a⟩ := p
      obtain ⟨he1, hs1, hlt, hav⟩ := stp
      show iter1.end.val = 4 ∧ iter1.start.val ≤ 4 ∧ (∀ j, j < 16 → (a[j]!).val < pM25) ∧
        (∀ j, j < 16 → (a[j]!).val = iterR29 (st25 state) 18 iter1.start.val j)
      have hn : ∀ j, j < 16 → (a[j]!).val = iterR29 (st25 state) 18 (iter.start.val + 1) j := by
        intro j hj
        rw [hav j hj, iterR_succ29 _ _ _ _ hj]
        exact applyRound_congr25 _ _ (fun k hk => hval k hk) _ j hj
      rw [hs1]
      refine ⟨he1, by omega, ?_, hn⟩
      intro j hj
      rw [hn j hj]
      exact iterR_lt29 _ _ _ (by omega) j hj
    | done b =>
      obtain ⟨hst, hb⟩ := stp
      show ∀ j, j < 16 → (b[j]!).val = _
      intro j hj
      rw [hb, hval j hj, hst]

/-- The pure model of the statement-side permutation on lane values. -/
def permModel29 (s : Nat → Nat) : Nat → Nat :=
  iterR29 (iterR29 (iterR29 (extLin25 s) 0 4) 4 14) 18 4

theorem len_ext_init29 : Slice.len (Array.to_slice aspis_statement.poseidon2.EXTERNAL_INITIAL) = 4#usize := by
  apply UScalar.val_eq_imp
  rw [Slice.len_val, Array.length_to_slice]

theorem len_internal29 : Slice.len (Array.to_slice aspis_statement.poseidon2.INTERNAL) = 14#usize := by
  apply UScalar.val_eq_imp
  rw [Slice.len_val, Array.length_to_slice]

theorem len_ext_final29 : Slice.len (Array.to_slice aspis_statement.poseidon2.EXTERNAL_FINAL) = 4#usize := by
  apply UScalar.val_eq_imp
  rw [Slice.len_val, Array.length_to_slice]

/-- VALUE REFINEMENT of the emitted statement-side permutation, round by round, for every input state
(no canonicity hypothesis: the first emitted linear layer reduces any `u32` lanes). -/
theorem permute_untraced_val29 (platform : I1.PlatformWord64) (state out : Array U32 16#usize)
    (h : aspis_statement.poseidon2.permute_optimized_untraced state = ok out) :
    ∀ j, j < 16 → (out[j]!).val = permModel29 (st25 state) j ∧ (out[j]!).val < pM25 := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced at h
  simp only [lift, bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := I1.bind_returns _ _ _ h
  rw [len_ext_init29] at h
  obtain ⟨s2, hs2, h⟩ := I1.bind_returns _ _ _ h
  rw [len_internal29] at h
  obtain ⟨s3, hs3, h⟩ := I1.bind_returns _ _ _ h
  rw [len_ext_final29] at h
  have v1 := ext_lazy_val29 _ _ hs1
  have c1 : ∀ j, j < 16 → (s1[j]!).val < pM25 := by
    intro j hj; rw [v1 j hj]; unfold extLin25; exact Nat.mod_lt _ (by decide)
  have v2 := ext_init_loop_val29 platform _ _ c1 hs2
  have c2 : ∀ j, j < 16 → (s2[j]!).val < pM25 := by
    intro j hj; rw [v2 j hj]; exact iterR_lt29 _ _ _ (by omega) j hj
  have v3 := int_loop_val29 platform _ _ c2 hs3
  have c3 : ∀ j, j < 16 → (s3[j]!).val < pM25 := by
    intro j hj; rw [v3 j hj]; exact iterR_lt29 _ _ _ (by omega) j hj
  have v4 := ext_final_loop_val29 platform _ _ c3 h
  intro j hj
  refine ⟨?_, ?_⟩
  · rw [v4 j hj]
    unfold permModel29
    apply iterR_congr29 _ _ _ 18 4 j hj
    intro k hk
    unfold st25
    rw [v3 k hk]
    apply iterR_congr29 _ _ _ 4 14 k hk
    intro l hl
    unfold st25
    rw [v2 l hl]
    apply iterR_congr29 _ _ _ 0 4 l hl
    intro m hm
    unfold st25
    rw [v1 m hm]
    rfl
  · rw [v4 j hj]; exact iterR_lt29 _ _ _ (by omega) j hj

#print axioms permute_untraced_val29
end I2
