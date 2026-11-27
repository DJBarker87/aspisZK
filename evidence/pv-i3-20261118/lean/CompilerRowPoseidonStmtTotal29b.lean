import CompilerRowPoseidonStmtTotal29a
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem range_next_ex29 (platform : I1.PlatformWord64) (n : Nat) (hn : n ≤ 1000)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = n) (hs : iter.start.val ≤ n) :
    ∃ o iter1, core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter1) := by
  have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
    simp only [UScalar.max, UScalarTy.numBits, Usize.numBits, platform]
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, he]
  split <;> exact ⟨_, _, rfl⟩

/-- The S-box layer body returns, with the iteration facts of `sbox_body_step29`. -/
theorem sbox_body_ex29 (platform : I1.PlatformWord64) (c state : Array U32 16#usize)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = 16) (hs : iter.start.val ≤ 16) :
    ∃ r, aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body c iter state = ok r ∧
      match r with
      | .cont (iter1, _) => iter1.end.val = 16 ∧ iter1.start.val = iter.start.val + 1 ∧ iter.start.val < 16
      | .done _ => iter.start.val = 16 := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body
  obtain ⟨o, iter', hn⟩ := range_next_ex29 platform 16 (by omega) iter he hs
  simp only [hn, bind_ok]
  cases o with
  | none =>
    exact ⟨_, rfl, range_none29 platform 16 (by omega) iter iter' he hs hn⟩
  | some idx =>
    obtain ⟨hl, hst', hend, hlt⟩ := range_some29 platform 16 (by omega) iter iter' idx he hs hn
    have hi : idx.val < (16#usize).val := by rw [hl]; exact hlt
    show ∃ r, (Std.bind (state.index_usize idx) fun m => _) = ok r ∧ _
    obtain ⟨m, hm⟩ := idx_ex29 state idx hi
    rw [hm, bind_ok]
    obtain ⟨i, hi'⟩ := idx_ex29 c idx hi
    rw [hi', bind_ok]
    obtain ⟨m1, hm1⟩ := add_ex29 m i
    rw [hm1, bind_ok]
    obtain ⟨m2, hm2⟩ := pow5_ex29 m1
    rw [hm2, bind_ok]
    obtain ⟨a, ha⟩ := upd_ex29 state idx m2 hi
    rw [ha, bind_ok]
    exact ⟨_, rfl, by rw [hend]; exact he, hst', hlt⟩

/-- The emitted S-box layer loop never fails, from any state and constants. -/
theorem sbox_loop_ex29 (platform : I1.PlatformWord64) (state c : Array U32 16#usize) :
    ∃ res, aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 { start := 0#usize, «end» := 16#usize }
      state c = ok res := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
  have hspec := loop.spec_decr_nat
    (fun p : core.ops.range.Range Usize × Array U32 16#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end.val = 16 ∧ p.1.start.val ≤ 16)
    (fun _ => True)
    (fun p => aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body c p.1 p.2)
    ({ start := 0#usize, «end» := 16#usize }, state) ?_
    ⟨rfl, by change (0:Nat) ≤ 16; omega⟩
  · obtain ⟨y, hy, _⟩ := spec_to_ok29 hspec
    exact ⟨y, hy⟩
  · rintro ⟨iter, st⟩ ⟨he, hs⟩
    dsimp only at he hs
    obtain ⟨r, hr, hf⟩ := sbox_body_ex29 platform c st iter he hs
    show WP.spec _ _
    rw [hr]
    refine (WP.spec_ok r).mpr ?_
    cases r with
    | cont p =>
      obtain ⟨iter1, a⟩ := p
      obtain ⟨he1, hs1, hlt⟩ := hf
      show (iter1.end.val = 16 ∧ iter1.start.val ≤ 16) ∧ iter1.end.val - iter1.start.val < iter.end.val - iter.start.val
      exact ⟨⟨he1, by omega⟩, by omega⟩
    | done b => trivial

theorem ext_init_body_ex29 (platform : I1.PlatformWord64) (iter : core.ops.range.Range Usize)
    (state : Array U32 16#usize) (he : iter.end.val = 4) (hs : iter.start.val ≤ 4) :
    ∃ r, aspis_statement.poseidon2.permute_optimized_untraced_loop0.body iter state = ok r ∧
      match r with
      | .cont (iter1, _) => iter1.end.val = 4 ∧ iter1.start.val = iter.start.val + 1 ∧ iter.start.val < 4
      | .done _ => iter.start.val = 4 := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0.body
  obtain ⟨o, iter', hn⟩ := range_next_ex29 platform 4 (by omega) iter he hs
  simp only [hn, bind_ok]
  cases o with
  | none =>
    exact ⟨_, rfl, range_none29 platform 4 (by omega) iter iter' he hs hn⟩
  | some rd =>
    obtain ⟨hl, hst', hend, hlt⟩ := range_some29 platform 4 (by omega) iter iter' rd he hs hn
    have hi : rd.val < (4#usize).val := by rw [hl]; exact hlt
    show ∃ r, (Std.bind (aspis_statement.poseidon2.EXTERNAL_INITIAL.index_usize rd) fun m => _) = ok r ∧ _
    obtain ⟨cs, hcs⟩ := idx_ex29 aspis_statement.poseidon2.EXTERNAL_INITIAL rd hi
    rw [hcs, bind_ok]
    obtain ⟨s1, hs1⟩ := sbox_loop_ex29 platform state cs
    rw [hs1, bind_ok]
    obtain ⟨s2, hs2⟩ := ext_ex29 s1
    rw [hs2, bind_ok]
    exact ⟨_, rfl, by rw [hend]; exact he, hst', hlt⟩

theorem ext_init_loop_ex29 (platform : I1.PlatformWord64) (state : Array U32 16#usize) :
    ∃ res, aspis_statement.poseidon2.permute_optimized_untraced_loop0 { start := 0#usize, «end» := 4#usize }
      state = ok res := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0
  have hspec := loop.spec_decr_nat
    (fun p : core.ops.range.Range Usize × Array U32 16#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end.val = 4 ∧ p.1.start.val ≤ 4)
    (fun _ => True)
    (fun p => aspis_statement.poseidon2.permute_optimized_untraced_loop0.body p.1 p.2)
    ({ start := 0#usize, «end» := 4#usize }, state) ?_
    ⟨rfl, by change (0:Nat) ≤ 4; omega⟩
  · obtain ⟨y, hy, _⟩ := spec_to_ok29 hspec
    exact ⟨y, hy⟩
  · rintro ⟨iter, st⟩ ⟨he, hs⟩
    dsimp only at he hs
    obtain ⟨r, hr, hf⟩ := ext_init_body_ex29 platform iter st he hs
    show WP.spec _ _
    rw [hr]
    refine (WP.spec_ok r).mpr ?_
    cases r with
    | cont p =>
      obtain ⟨iter1, a⟩ := p
      obtain ⟨he1, hs1, hlt⟩ := hf
      show (iter1.end.val = 4 ∧ iter1.start.val ≤ 4) ∧ iter1.end.val - iter1.start.val < iter.end.val - iter.start.val
      exact ⟨⟨he1, by omega⟩, by omega⟩
    | done b => trivial

theorem int_body_ex29 (platform : I1.PlatformWord64) (iter : core.ops.range.Range Usize)
    (state : Array U32 16#usize) (he : iter.end.val = 14) (hs : iter.start.val ≤ 14) :
    ∃ r, aspis_statement.poseidon2.permute_optimized_untraced_loop1.body iter state = ok r ∧
      match r with
      | .cont (iter1, _) => iter1.end.val = 14 ∧ iter1.start.val = iter.start.val + 1 ∧ iter.start.val < 14
      | .done _ => iter.start.val = 14 := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1.body
  obtain ⟨o, iter', hn⟩ := range_next_ex29 platform 14 (by omega) iter he hs
  simp only [hn, bind_ok]
  cases o with
  | none =>
    exact ⟨_, rfl, range_none29 platform 14 (by omega) iter iter' he hs hn⟩
  | some rd =>
    obtain ⟨hl, hst', hend, hlt⟩ := range_some29 platform 14 (by omega) iter iter' rd he hs hn
    have hi : rd.val < (14#usize).val := by rw [hl]; exact hlt
    show ∃ r, (Std.bind (state.index_usize 0#usize) fun m => _) = ok r ∧ _
    obtain ⟨m, hm⟩ := idx_ex29 state 0#usize (by decide)
    rw [hm, bind_ok]
    obtain ⟨cc, hcc⟩ := idx_ex29 aspis_statement.poseidon2.INTERNAL rd hi
    rw [hcc, bind_ok]
    obtain ⟨m1, hm1⟩ := add_ex29 m cc
    rw [hm1, bind_ok]
    obtain ⟨m2, hm2⟩ := pow5_ex29 m1
    rw [hm2, bind_ok]
    obtain ⟨s1, hs1⟩ := upd_ex29 state 0#usize m2 (by decide)
    rw [hs1, bind_ok]
    obtain ⟨s2, hs2⟩ := int_ex29 s1
    rw [hs2, bind_ok]
    exact ⟨_, rfl, by rw [hend]; exact he, hst', hlt⟩

theorem int_loop_ex29 (platform : I1.PlatformWord64) (state : Array U32 16#usize) :
    ∃ res, aspis_statement.poseidon2.permute_optimized_untraced_loop1 { start := 0#usize, «end» := 14#usize }
      state = ok res := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1
  have hspec := loop.spec_decr_nat
    (fun p : core.ops.range.Range Usize × Array U32 16#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end.val = 14 ∧ p.1.start.val ≤ 14)
    (fun _ => True)
    (fun p => aspis_statement.poseidon2.permute_optimized_untraced_loop1.body p.1 p.2)
    ({ start := 0#usize, «end» := 14#usize }, state) ?_
    ⟨rfl, by change (0:Nat) ≤ 14; omega⟩
  · obtain ⟨y, hy, _⟩ := spec_to_ok29 hspec
    exact ⟨y, hy⟩
  · rintro ⟨iter, st⟩ ⟨he, hs⟩
    dsimp only at he hs
    obtain ⟨r, hr, hf⟩ := int_body_ex29 platform iter st he hs
    show WP.spec _ _
    rw [hr]
    refine (WP.spec_ok r).mpr ?_
    cases r with
    | cont p =>
      obtain ⟨iter1, a⟩ := p
      obtain ⟨he1, hs1, hlt⟩ := hf
      show (iter1.end.val = 14 ∧ iter1.start.val ≤ 14) ∧ iter1.end.val - iter1.start.val < iter.end.val - iter.start.val
      exact ⟨⟨he1, by omega⟩, by omega⟩
    | done b => trivial

theorem ext_final_body_ex29 (platform : I1.PlatformWord64) (iter : core.ops.range.Range Usize)
    (state : Array U32 16#usize) (he : iter.end.val = 4) (hs : iter.start.val ≤ 4) :
    ∃ r, aspis_statement.poseidon2.permute_optimized_untraced_loop2.body iter state = ok r ∧
      match r with
      | .cont (iter1, _) => iter1.end.val = 4 ∧ iter1.start.val = iter.start.val + 1 ∧ iter.start.val < 4
      | .done _ => iter.start.val = 4 := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2.body
  rw [sbox_loop2_eq29]
  obtain ⟨o, iter', hn⟩ := range_next_ex29 platform 4 (by omega) iter he hs
  simp only [hn, bind_ok]
  cases o with
  | none =>
    exact ⟨_, rfl, range_none29 platform 4 (by omega) iter iter' he hs hn⟩
  | some rd =>
    obtain ⟨hl, hst', hend, hlt⟩ := range_some29 platform 4 (by omega) iter iter' rd he hs hn
    have hi : rd.val < (4#usize).val := by rw [hl]; exact hlt
    show ∃ r, (Std.bind (aspis_statement.poseidon2.EXTERNAL_FINAL.index_usize rd) fun m => _) = ok r ∧ _
    obtain ⟨cs, hcs⟩ := idx_ex29 aspis_statement.poseidon2.EXTERNAL_FINAL rd hi
    rw [hcs, bind_ok]
    obtain ⟨s1, hs1⟩ := sbox_loop_ex29 platform state cs
    rw [hs1, bind_ok]
    obtain ⟨s2, hs2⟩ := ext_ex29 s1
    rw [hs2, bind_ok]
    exact ⟨_, rfl, by rw [hend]; exact he, hst', hlt⟩

theorem ext_final_loop_ex29 (platform : I1.PlatformWord64) (state : Array U32 16#usize) :
    ∃ res, aspis_statement.poseidon2.permute_optimized_untraced_loop2 { start := 0#usize, «end» := 4#usize }
      state = ok res := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2
  have hspec := loop.spec_decr_nat
    (fun p : core.ops.range.Range Usize × Array U32 16#usize => p.1.end.val - p.1.start.val)
    (fun p => p.1.end.val = 4 ∧ p.1.start.val ≤ 4)
    (fun _ => True)
    (fun p => aspis_statement.poseidon2.permute_optimized_untraced_loop2.body p.1 p.2)
    ({ start := 0#usize, «end» := 4#usize }, state) ?_
    ⟨rfl, by change (0:Nat) ≤ 4; omega⟩
  · obtain ⟨y, hy, _⟩ := spec_to_ok29 hspec
    exact ⟨y, hy⟩
  · rintro ⟨iter, st⟩ ⟨he, hs⟩
    dsimp only at he hs
    obtain ⟨r, hr, hf⟩ := ext_final_body_ex29 platform iter st he hs
    show WP.spec _ _
    rw [hr]
    refine (WP.spec_ok r).mpr ?_
    cases r with
    | cont p =>
      obtain ⟨iter1, a⟩ := p
      obtain ⟨he1, hs1, hlt⟩ := hf
      show (iter1.end.val = 4 ∧ iter1.start.val ≤ 4) ∧ iter1.end.val - iter1.start.val < iter.end.val - iter.start.val
      exact ⟨⟨he1, by omega⟩, by omega⟩
    | done b => trivial

/-- The emitted statement-side permutation returns `ok` on every state, and its output lanes are the pure
model's (`permModel29`). -/
theorem permute_ok29 (platform : I1.PlatformWord64) (state : Array U32 16#usize) :
    ∃ out, aspis_statement.poseidon2.permute_optimized_untraced state = ok out ∧
      ∀ j, j < 16 → (out[j]!).val = permModel29 (st25 state) j ∧ (out[j]!).val < pM25 := by
  have hex : ∃ out, aspis_statement.poseidon2.permute_optimized_untraced state = ok out := by
    unfold aspis_statement.poseidon2.permute_optimized_untraced
    simp only [lift, bind_ok]
    obtain ⟨s1, hs1⟩ := ext_ex29 state
    rw [hs1, bind_ok, len_ext_init29]
    obtain ⟨s2, hs2⟩ := ext_init_loop_ex29 platform s1
    rw [hs2, bind_ok, len_internal29]
    obtain ⟨s3, hs3⟩ := int_loop_ex29 platform s2
    rw [hs3, bind_ok, len_ext_final29]
    exact ext_final_loop_ex29 platform s3
  obtain ⟨out, hout⟩ := hex
  exact ⟨out, hout, permute_untraced_val29 platform state out hout⟩

#print axioms permute_ok29
end I2
