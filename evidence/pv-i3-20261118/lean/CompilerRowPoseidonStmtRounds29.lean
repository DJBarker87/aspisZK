import CompilerRowPoseidonStmtSbox29
import CompilerRowPoseidonTables25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- Rounds `a`, `a+1`, ..., `a+n-1` of the permutation applied to the lane function `s`
(lane functions are only meaningful below 16). -/
def iterR29 (s : Nat → Nat) (a : Nat) : Nat → Nat → Nat
  | 0 => s
  | n + 1 => fun i => if i < 16 then applyRound25 (iterR29 s a n) (a + n) i else 0

theorem iterR_succ29 (s : Nat → Nat) (a n i : Nat) (hi : i < 16) :
    iterR29 s a (n + 1) i = applyRound25 (iterR29 s a n) (a + n) i := by
  simp only [iterR29, if_pos hi]

theorem intLin_congr29 (t u : Nat → Nat) (h : ∀ j, j < 16 → t j = u j) (sh : Nat → Nat) (i : Nat) (hi : i < 16) :
    intLin25 t sh i = intLin25 u sh i := by
  unfold intLin25 intFull25 intPart25
  have h15 : sumFrom25 t 15 = sumFrom25 u 15 := by
    apply sumFrom_congr25
    intro j h1 h2
    exact h j (by omega)
  rw [h15, h 0 (by omega), h i hi]

theorem applyRound_lt29 (s : Nat → Nat) (r i : Nat) : applyRound25 s r i < pM25 := by
  unfold applyRound25
  split_ifs
  · unfold fullRound25 extLin25; exact Nat.mod_lt _ (by decide)
  · unfold intRound25 intLin25; split_ifs <;> exact Nat.mod_lt _ (by decide)
  · unfold fullRound25 extLin25; exact Nat.mod_lt _ (by decide)

theorem iterR_congr29 (s t : Nat → Nat) (h : ∀ j, j < 16 → s j = t j) (a : Nat) :
    ∀ n j, j < 16 → iterR29 s a n j = iterR29 t a n j := by
  intro n
  induction n with
  | zero => intro j hj; exact h j hj
  | succ n ih =>
    intro j hj
    rw [iterR_succ29 _ _ _ _ hj, iterR_succ29 _ _ _ _ hj]
    exact applyRound_congr25 _ _ ih _ j hj

theorem iterR_lt29 (s : Nat → Nat) (a n : Nat) (hn : 1 ≤ n) (j : Nat) (hj : j < 16) :
    iterR29 s a n j < pM25 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [iterR_succ29 _ _ _ _ hj]
  exact applyRound_lt29 _ _ _

/-- The two sides of a full-round step agree: constants of the statement table equal the writer's. -/
theorem full_round_step29 (s : Nat → Nat) (r : Nat) (hr : r < 4) (i : Nat) :
    applyRound25 s r i = fullRound25 s (st25 (aspis_statement.poseidon2.EXTERNAL_INITIAL[r]!)) i := by
  unfold applyRound25
  rw [if_pos hr, external_initial_agree25]

theorem full_round_final29 (s : Nat → Nat) (r : Nat) (hr : 18 ≤ r) (i : Nat) :
    applyRound25 s r i = fullRound25 s (st25 (aspis_statement.poseidon2.EXTERNAL_FINAL[r - 18]!)) i := by
  unfold applyRound25
  rw [if_neg (by omega), if_neg (by omega), external_final_agree25]

theorem internal_round_step29 (s : Nat → Nat) (r : Nat) (hr4 : 4 ≤ r) (hr : r < 18) (i : Nat) :
    applyRound25 s r i = intRound25 s ((aspis_statement.poseidon2.INTERNAL[r - 4]!).val)
      (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) i := by
  unfold applyRound25
  rw [if_neg (by omega), if_pos hr, internal_agree25]

/-- The statement's table `EXTERNAL_FINAL` has four rows, as the loop bound uses. -/
theorem ext_init_body_step29 (platform : I1.PlatformWord64) (iter : core.ops.range.Range Usize)
    (state : Array U32 16#usize)
    (r' : ControlFlow (core.ops.range.Range Usize × Array U32 16#usize) (Array U32 16#usize))
    (he : iter.end.val = 4) (hs : iter.start.val ≤ 4) (hcan : ∀ j, j < 16 → (state[j]!).val < pM25)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body iter state = ok r') :
    match r' with
    | .cont (iter1, a) =>
        iter1.end.val = 4 ∧ iter1.start.val = iter.start.val + 1 ∧ iter.start.val < 4 ∧
        ∀ i : Nat, i < 16 → (a[i]!).val = applyRound25 (st25 state) iter.start.val i
    | .done b => iter.start.val = 4 ∧ b = state := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0.body at h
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
      exact ext_init_canon29 _ hlt j hj
    have vs := sbox_loop_val29 platform state cs s1 hcan hcc hs1
    have ve := ext_lazy_val29 s1 s2 hs2
    refine ⟨by rw [hend]; exact he, hst', hlt, ?_⟩
    intro i hi
    rw [ve i hi, full_round_step29 _ _ hlt, ← rc]
    unfold fullRound25
    exact extLin_congr25 _ _ (fun j hj => vs j hj) i hi

theorem ext_init_loop_val29 (platform : I1.PlatformWord64) (state res : Array U32 16#usize)
    (hcan : ∀ j, j < 16 → (state[j]!).val < pM25)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop0 { start := 0#usize, «end» := 4#usize } state = ok res) :
    ∀ j, j < 16 → (res[j]!).val = iterR29 (st25 state) 0 4 j := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0 at h
  have hloop := I1.loop_return_invariant
    (fun p : core.ops.range.Range Usize × Array U32 16#usize =>
      aspis_statement.poseidon2.permute_optimized_untraced_loop0.body p.1 p.2)
    (fun p => p.1.end.val = 4 ∧ p.1.start.val ≤ 4 ∧
      (∀ j, j < 16 → (p.2[j]!).val < pM25) ∧
      (∀ j, j < 16 → (p.2[j]!).val = iterR29 (st25 state) 0 p.1.start.val j))
    (fun b => ∀ j, j < 16 → (b[j]!).val = iterR29 (st25 state) 0 4 j) ?_
  · exact hloop ({ start := 0#usize, «end» := 4#usize }, state)
      ⟨rfl, by change (0:Nat) ≤ 4; omega, hcan, fun j _ => rfl⟩ res h
  · rintro ⟨iter, st⟩ ⟨he, hs, hcs, hval⟩ r hr
    dsimp only at he hs hcs hval
    have stp := ext_init_body_step29 platform iter st r he hs hcs hr
    cases r with
    | cont p =>
      obtain ⟨iter1, a⟩ := p
      obtain ⟨he1, hs1, hlt, hav⟩ := stp
      show iter1.end.val = 4 ∧ iter1.start.val ≤ 4 ∧ (∀ j, j < 16 → (a[j]!).val < pM25) ∧
        (∀ j, j < 16 → (a[j]!).val = iterR29 (st25 state) 0 iter1.start.val j)
      have hn : ∀ j, j < 16 → (a[j]!).val = iterR29 (st25 state) 0 (iter.start.val + 1) j := by
        intro j hj
        rw [hav j hj, iterR_succ29 _ _ _ _ hj]
        simp only [Nat.zero_add]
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


theorem intLin_zero29 (t sh : Nat → Nat) : intLin25 t sh 0 = (intPart25 t + pM25 - t 0) % pM25 := by
  simp [intLin25]

theorem intLin_succ29 (t sh : Nat → Nat) (i : Nat) (hi : i ≠ 0) :
    intLin25 t sh i = (intFull25 t + t i * 2 ^ sh (i - 1)) % pM25 := by
  simp [intLin25, hi]

/-- One step of the fourteen internal rounds. -/
theorem int_body_step29 (platform : I1.PlatformWord64) (iter : core.ops.range.Range Usize)
    (state : Array U32 16#usize)
    (r' : ControlFlow (core.ops.range.Range Usize × Array U32 16#usize) (Array U32 16#usize))
    (he : iter.end.val = 14) (hs : iter.start.val ≤ 14) (hcan : ∀ j, j < 16 → (state[j]!).val < pM25)
    (h : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body iter state = ok r') :
    match r' with
    | .cont (iter1, a) =>
        iter1.end.val = 14 ∧ iter1.start.val = iter.start.val + 1 ∧ iter.start.val < 14 ∧
        ∀ i : Nat, i < 16 → (a[i]!).val = applyRound25 (st25 state) (4 + iter.start.val) i
    | .done b => iter.start.val = 14 ∧ b = state := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1.body at h
  obtain ⟨⟨o, iter'⟩, hn, h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none =>
    have hst := range_none29 platform 14 (by omega) iter iter' he hs hn
    have h' := Result.ok_injective h
    subst h'
    exact ⟨hst, rfl⟩
  | some rd =>
    obtain ⟨hl, hst', hend, hlt⟩ := range_some29 platform 14 (by omega) iter iter' rd he hs hn
    obtain ⟨m, hm, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cc, hcc, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨m1, hm1, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨m2, hm2, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨s1, hs1, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨s2, hs2, h⟩ := I1.bind_returns _ _ _ h
    have h' := Result.ok_injective h
    subst h'
    subst hl
    have rm := index_read _ _ _ hm
    have rc := index_read _ _ _ hcc
    simp only [show (0#usize).val = 0 from rfl] at rm
    have hc0 : (cc).val < pM25 := by rw [rc]; exact internal_canon29 _ hlt
    have va := stmt_add_val29 m cc m1 (by rw [rm]; exact hcan 0 (by omega)) hc0 hm1
    have vp := stmt_pow5_val29 m1 m2 hm2
    have uu := upd_val25 _ _ _ _ hs1
    have hs0 : (s1[0]!).val < pM25 := by
      have := uu 0
      simp only [show (0#usize).val = 0 from rfl, if_pos] at this
      rw [this]; exact vp.2
    have vi := int_lazy_val29 s1 s2 hs0 hs2
    refine ⟨by rw [hend]; exact he, hst', hlt, ?_⟩
    intro i hi
    rw [internal_round_step29 _ _ (by omega) (by omega) i]
    have e4 : 4 + iter.start.val - 4 = iter.start.val := by omega
    rw [e4, ← rc]
    unfold intRound25
    have hlanes : ∀ j, j < 16 → st25 s1 j = (fun j => if j = 0 then pow5Nat25 ((st25 state 0 + cc.val) % pM25) else st25 state j) j := by
      intro j hj
      unfold st25
      rw [uu j]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [show (0#usize).val = 0 from rfl, if_pos, if_true]
        rw [vp.1, va.1, rm]
      · simp only [show (0#usize).val = 0 from rfl, if_neg hj0]
    by_cases hi0 : i = 0
    · subst hi0
      exact (vi.1.trans (intLin_zero29 (st25 s1) _).symm).trans (intLin_congr29 _ _ hlanes _ 0 hi)
    · exact ((vi.2 i (by omega) hi).trans (intLin_succ29 (st25 s1) (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) i hi0).symm).trans (intLin_congr29 _ _ hlanes _ i hi)

#print axioms ext_init_loop_val29
#print axioms int_body_step29
end I2
