import CompilerRowPoseidonStmtLoops29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- One step of the emitted S-box layer loop, read symbolically. -/
theorem sbox_body_step29 (platform : I1.PlatformWord64) (c state : Array U32 16#usize)
    (iter : core.ops.range.Range Usize) r'
    (he : iter.end.val = 16) (hs : iter.start.val ≤ 16)
    (hcan : ∀ j, j < 16 → (state[j]!).val < pM25) (hcc : ∀ j, j < 16 → (c[j]!).val < pM25)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body c iter state = ok r') :
    match r' with
    | .cont (iter1, a) =>
        iter1.end.val = 16 ∧ iter1.start.val = iter.start.val + 1 ∧ iter.start.val < 16 ∧
        (∀ k, k ≠ iter.start.val → a[k]! = state[k]!) ∧
        (a[iter.start.val]!).val = pow5Nat25 (((state[iter.start.val]!).val + (c[iter.start.val]!).val) % pM25)
    | .done b => iter.start.val = 16 ∧ b = state := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body at h
  obtain ⟨⟨o, iter'⟩, hn, h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none =>
    have hst := range_none29 platform 16 (by omega) iter iter' he hs hn
    have h' := Result.ok_injective h
    subst h'
    exact ⟨hst, rfl⟩
  | some idx =>
    obtain ⟨hl, hst', hend, hlt⟩ := range_some29 platform 16 (by omega) iter iter' idx he hs hn
    obtain ⟨m, hm, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨m1, hm1, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨m2, hm2, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
    have h' := Result.ok_injective h
    subst h'
    subst hl
    have rm := index_read _ _ _ hm
    have ri := index_read _ _ _ hi
    have va := stmt_add_val29 m i m1 (by rw [rm]; exact hcan _ hlt) (by rw [ri]; exact hcc _ hlt) hm1
    have vp := stmt_pow5_val29 m1 m2 hm2
    have uu := upd_val25 _ _ _ _ ha
    refine ⟨by rw [hend]; exact he, hst', hlt, ?_, ?_⟩
    · intro k hk
      rw [uu, if_neg hk]
    · rw [uu, if_pos rfl, vp.1, va.1, rm, ri]

theorem sbox_loop_val29 (platform : I1.PlatformWord64) (state c res : Array U32 16#usize)
    (hcan : ∀ j, j < 16 → (state[j]!).val < pM25) (hcc : ∀ j, j < 16 → (c[j]!).val < pM25)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 { start := 0#usize, «end» := 16#usize }
      state c = ok res) :
    ∀ j, j < 16 → (res[j]!).val = sboxIn25 (st25 state) (st25 c) j := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 at h
  have hloop := I1.loop_return_invariant
    (fun p : core.ops.range.Range Usize × Array U32 16#usize =>
      aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body c p.1 p.2)
    (fun p => p.1.end.val = 16 ∧ p.1.start.val ≤ 16 ∧
      (∀ j, j < 16 → (p.2[j]!).val < pM25) ∧
      (∀ k, k < p.1.start.val → (p.2[k]!).val = sboxIn25 (st25 state) (st25 c) k) ∧
      (∀ k, p.1.start.val ≤ k → p.2[k]! = state[k]!))
    (fun b => ∀ j, j < 16 → (b[j]!).val = sboxIn25 (st25 state) (st25 c) j) ?_
  · exact hloop ({ start := 0#usize, «end» := 16#usize }, state)
      ⟨rfl, by change (0:Nat) ≤ 16; omega, hcan, fun k hk => by change k < 0 at hk; omega, fun k _ => rfl⟩ res h
  · rintro ⟨iter, st⟩ ⟨he, hs, hcs, hdone, hrest⟩ r hr
    dsimp only at he hs hcs hdone hrest
    have stp := sbox_body_step29 platform c st iter r he hs hcs hcc hr
    cases r with
    | cont p =>
      obtain ⟨iter1, a⟩ := p
      obtain ⟨he1, hs1, hlt, hfr, hval⟩ := stp
      show iter1.end.val = 16 ∧ iter1.start.val ≤ 16 ∧ (∀ j, j < 16 → (a[j]!).val < pM25) ∧
        (∀ k, k < iter1.start.val → (a[k]!).val = _) ∧ (∀ k, iter1.start.val ≤ k → a[k]! = state[k]!)
      have hsv : st[iter.start.val]! = state[iter.start.val]! := hrest _ le_rfl
      rw [hsv] at hval
      refine ⟨he1, by omega, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjs : j = iter.start.val
        · subst hjs
          rw [hval]; exact pow5Nat_lt25 _
        · rw [hfr j hjs]; exact hcs j hj
      · intro k hk
        by_cases hks : k = iter.start.val
        · subst hks
          rw [hval]
          unfold sboxIn25 st25
          rfl
        · rw [hfr k hks]; exact hdone k (by omega)
      · intro k hk
        rw [hfr k (by omega)]; exact hrest k (by omega)
    | done b =>
      obtain ⟨hst, hb⟩ := stp
      show ∀ j, j < 16 → (b[j]!).val = _
      intro j hj
      rw [hb]
      exact hdone j (by omega)

#print axioms sbox_loop_val29
end I2
