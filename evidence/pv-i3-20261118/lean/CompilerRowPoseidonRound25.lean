import CompilerRowPoseidonInt2_25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem pow5Nat_lt25 (x : Nat) : pow5Nat25 x < pM25 := Nat.mod_lt _ (by decide)

/-- Lane values of a full round S-box layer. -/
def sboxIn25 (s c : Nat → Nat) (j : Nat) : Nat := pow5Nat25 ((s j + c j) % pM25)

theorem sbox_step25 (platform : I1.PlatformWord64) (state c out : Array U32 16#usize) (i : Usize) r'
    (hl : i.val < 16)
    (hh : aspis_r0_poseidon_copy.sbox_full_loop.body state c out i = ok r') :
    ∃ r, r' = .cont r ∧ r.2 = Usize.wrapping_add i 1#usize ∧ (∀ k, k ≠ i.val → r.1[k]! = out[k]!) ∧
      (r.1[i.val]!).val = sboxIn25 (st25 state) (st25 c) i.val := by
  unfold aspis_r0_poseidon_copy.sbox_full_loop.body at hh
  simp only [show i < 16#usize from hl, ↓reduceIte, lift, bind_ok] at hh
  obtain ⟨x1, hx1, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x2, hx2, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x3, hx3, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x4, hx4, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨o1, ho1, hh⟩ := I1.bind_returns _ _ _ hh
  have hr : r' = .cont (o1, Usize.wrapping_add i 1#usize) := (Result.ok_injective hh).symm
  have r1 := index_read _ _ _ hx1
  have r2 := index_read _ _ _ hx2
  have v3 := poseidon_add_val25 _ _ _ hx3
  have v4 := pow5_val25 _ _ hx4
  have u1 := upd_val25 _ _ _ _ ho1
  subst hr
  refine ⟨(o1, Usize.wrapping_add i 1#usize), rfl, rfl, ?_, ?_⟩
  · intro k hk
    dsimp only
    rw [u1, if_neg hk]
  · dsimp only
    rw [u1, if_pos rfl, v4, v3, r1, r2]
    rfl

theorem sbox_done25 (state c out : Array U32 16#usize) (i : Usize) r
    (hl : ¬ i.val < 16)
    (hh : aspis_r0_poseidon_copy.sbox_full_loop.body state c out i = ok r) : r = .done out := by
  unfold aspis_r0_poseidon_copy.sbox_full_loop.body at hh
  have hn : ¬ i < 16#usize := hl
  simp only [hn, ↓reduceIte] at hh
  exact (Result.ok_injective hh).symm

theorem sbox_loop_val25 (platform : I1.PlatformWord64) (state c out res : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.sbox_full_loop state c out 0#usize = ok res) :
    ∀ i, i < 16 → (res[i]!).val = sboxIn25 (st25 state) (st25 c) i := by
  apply writer_read_invariant
    (fun p => aspis_r0_poseidon_copy.sbox_full_loop.body state c p.1 p.2)
    (fun p => p.2.val ≤ 16 ∧ ∀ k, k < p.2.val → (p.1[k]!).val = sboxIn25 (st25 state) (st25 c) k)
    (fun b => ∀ k, k < 16 → (b[k]!).val = sboxIn25 (st25 state) (st25 c) k)
    ?_ out 0#usize res ⟨by change (0:Nat) ≤ 16; decide, by intro i hi; simp at hi⟩ h
  intro a i r hi hh
  dsimp only at hi
  by_cases hl : i.val < 16
  · obtain ⟨q, hq, h2, h3, h4⟩ := sbox_step25 platform state c a i r hl hh
    subst hq
    show q.2.val ≤ 16 ∧ ∀ k, k < q.2.val → (q.1[k]!).val = _
    have hn : q.2.val = i.val + 1 := by
      rw [h2, wrap_add_small platform i 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)]; rfl
    rw [hn]
    refine ⟨by omega, ?_⟩
    intro k hk
    by_cases he : k = i.val
    · subst he; exact h4
    · rw [h3 k he]; exact hi.2 k (by omega)
  · have := sbox_done25 state c a i r hl hh
    subst this
    show ∀ k, k < 16 → (a[k]!).val = _
    have : i.val = 16 := by omega
    intro k hk
    exact hi.2 k (by omega)

theorem extLin_congr25 (s t : Nat → Nat) (h : ∀ j, j < 16 → s j = t j) (i : Nat) (hi : i < 16) :
    extLin25 s i = extLin25 t i := by
  unfold extLin25 extS25 extG25
  simp (disch := omega) only [h]

/-- Full round on values. -/
def fullRound25 (s c : Nat → Nat) (i : Nat) : Nat := extLin25 (sboxIn25 s c) i

theorem fullRound_congr25 (s t c : Nat → Nat) (h : ∀ j, j < 16 → s j = t j) (i : Nat) (hi : i < 16) :
    fullRound25 s c i = fullRound25 t c i := by
  unfold fullRound25
  apply extLin_congr25 _ _ _ i hi
  intro j hj
  unfold sboxIn25
  rw [h j hj]

theorem full_round_val25 (platform : I1.PlatformWord64) (state c res : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.full_round state c = ok res) :
    ∀ i, i < 16 → (res[i]!).val = fullRound25 (st25 state) (st25 c) i := by
  unfold aspis_r0_poseidon_copy.full_round at h
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  have vs := sbox_loop_val25 platform state c _ a ha
  have ve := external_linear_val25 platform a res h
  intro i hi
  rw [ve i hi]
  unfold fullRound25
  apply extLin_congr25 _ _ _ i hi
  intro j hj
  exact vs j hj

/-- Internal linear layer and round on lane values. -/
def intLin25 (t : Nat → Nat) (sh : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then (intPart25 t + pM25 - t 0) % pM25 else (intFull25 t + t i * 2 ^ sh (i - 1)) % pM25

def intRound25 (s : Nat → Nat) (c0 : Nat) (sh : Nat → Nat) (i : Nat) : Nat :=
  intLin25 (fun j => if j = 0 then pow5Nat25 ((s 0 + c0) % pM25) else s j) sh i

theorem internal_round_val25 (platform : I1.PlatformWord64) (state : Array U32 16#usize) (c0 : U32)
    (shifts : Array U32 15#usize) (res : Array U32 16#usize)
    (hsh : ∀ k, k < 15 → (shifts[k]!).val ≤ 16)
    (h : aspis_r0_poseidon_copy.internal_round state c0 shifts = ok res) :
    ∀ i, i < 16 → (res[i]!).val = intRound25 (st25 state) c0.val (fun k => (shifts[k]!).val) i := by
  unfold aspis_r0_poseidon_copy.internal_round at h
  obtain ⟨x, hx, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨x1, hx1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨x2, hx2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨st1, hst1, h⟩ := I1.bind_returns _ _ _ h
  have rx := index_read _ _ _ hx
  simp only [show (0#usize).val = 0 from rfl] at rx
  have v1 := poseidon_add_val25 _ _ _ hx1
  have v2 := pow5_val25 _ _ hx2
  have u1 := upd_val25 _ _ _ _ hst1
  simp only [show (0#usize).val = 0 from rfl] at u1
  have hs0 : (st1[0]!).val < pM25 := by
    rw [u1 0, if_pos rfl, v2]; exact pow5Nat_lt25 _
  have il := internal_linear_val25 platform st1 shifts res hs0 hsh h
  have ht : st25 st1 = fun j => if j = 0 then pow5Nat25 ((st25 state 0 + c0.val) % pM25) else st25 state j := by
    funext j
    unfold st25
    rw [u1 j]
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl, if_pos rfl, v2, v1, rx]
    · rw [if_neg hj, if_neg hj]
  intro i hi
  unfold intRound25 intLin25
  rw [← ht]
  by_cases hi0 : i = 0
  · subst hi0
    rw [if_pos rfl]
    exact il.1
  · rw [if_neg hi0]
    exact il.2 i (by omega) hi

theorem absorb_step25 (platform : I1.PlatformWord64) (pre ab out : Array U32 16#usize) (i : Usize) r'
    (hl : i.val < 8)
    (hh : aspis_r0_poseidon_copy.absorb_into_loop.body pre ab out i = ok r') :
    ∃ r, r' = .cont r ∧ r.2 = Usize.wrapping_add i 1#usize ∧ (∀ k, k ≠ i.val → r.1[k]! = out[k]!) ∧
      (r.1[i.val]!).val = (st25 pre i.val + st25 ab i.val) % pM25 := by
  unfold aspis_r0_poseidon_copy.absorb_into_loop.body at hh
  simp only [show i < 8#usize from hl, ↓reduceIte, lift, bind_ok] at hh
  obtain ⟨x1, hx1, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x2, hx2, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨x3, hx3, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨o1, ho1, hh⟩ := I1.bind_returns _ _ _ hh
  have hr : r' = .cont (o1, Usize.wrapping_add i 1#usize) := (Result.ok_injective hh).symm
  have r1 := index_read _ _ _ hx1
  have r2 := index_read _ _ _ hx2
  have v3 := poseidon_add_val25 _ _ _ hx3
  have u1 := upd_val25 _ _ _ _ ho1
  subst hr
  refine ⟨(o1, Usize.wrapping_add i 1#usize), rfl, rfl, ?_, ?_⟩
  · intro k hk
    dsimp only
    rw [u1, if_neg hk]
  · dsimp only
    rw [u1, if_pos rfl, v3, r1, r2]
    rfl

theorem absorb_done25 (pre ab out : Array U32 16#usize) (i : Usize) r
    (hl : ¬ i.val < 8)
    (hh : aspis_r0_poseidon_copy.absorb_into_loop.body pre ab out i = ok r) : r = .done out := by
  unfold aspis_r0_poseidon_copy.absorb_into_loop.body at hh
  have hn : ¬ i < 8#usize := hl
  simp only [hn, ↓reduceIte] at hh
  exact (Result.ok_injective hh).symm

theorem absorb_loop_val25 (platform : I1.PlatformWord64) (pre ab out res : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.absorb_into_loop pre ab out 0#usize = ok res) :
    (∀ k, k < 8 → (res[k]!).val = (st25 pre k + st25 ab k) % pM25) ∧ ∀ k, 8 ≤ k → res[k]! = out[k]! := by
  apply writer_read_invariant
    (fun p => aspis_r0_poseidon_copy.absorb_into_loop.body pre ab p.1 p.2)
    (fun p => p.2.val ≤ 8 ∧ (∀ k, k < p.2.val → (p.1[k]!).val = (st25 pre k + st25 ab k) % pM25) ∧
      ∀ k, 8 ≤ k → p.1[k]! = out[k]!)
    (fun b => (∀ k, k < 8 → (b[k]!).val = (st25 pre k + st25 ab k) % pM25) ∧ ∀ k, 8 ≤ k → b[k]! = out[k]!)
    ?_ out 0#usize res ⟨by change (0:Nat) ≤ 8; decide, by intro i hi; simp at hi, fun _ _ => rfl⟩ h
  intro a i r hi hh
  dsimp only at hi
  by_cases hl : i.val < 8
  · obtain ⟨q, hq, h2, h3, h4⟩ := absorb_step25 platform pre ab a i r hl hh
    subst hq
    show q.2.val ≤ 8 ∧ (∀ k, k < q.2.val → (q.1[k]!).val = _) ∧ ∀ k, 8 ≤ k → q.1[k]! = out[k]!
    have hn : q.2.val = i.val + 1 := by
      rw [h2, wrap_add_small platform i 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)]; rfl
    rw [hn]
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk
      by_cases he : k = i.val
      · subst he; exact h4
      · rw [h3 k he]; exact hi.2.1 k (by omega)
    · intro k hk
      rw [h3 k (by omega)]; exact hi.2.2 k hk
  · have := absorb_done25 pre ab a i r hl hh
    subst this
    show (∀ k, k < 8 → (a[k]!).val = _) ∧ ∀ k, 8 ≤ k → a[k]! = out[k]!
    have : i.val = 8 := by omega
    exact ⟨fun k hk => hi.2.1 k (by omega), hi.2.2⟩

/-- The first absorbed state: pre plus the absorb lanes in the rate. -/
def absIn25 (pre ab : Nat → Nat) (j : Nat) : Nat := if j < 8 then (pre j + ab j) % pM25 else pre j

theorem absorb_into_val25 (platform : I1.PlatformWord64) (pre ab res : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.absorb_into pre ab = ok res) :
    ∀ j, j < 16 → (res[j]!).val = absIn25 (st25 pre) (st25 ab) j := by
  have := absorb_loop_val25 platform pre ab pre res h
  intro j hj
  unfold absIn25
  by_cases h8 : j < 8
  · rw [if_pos h8]; exact this.1 j h8
  · rw [if_neg h8, this.2 j (by omega)]; rfl

end I2
