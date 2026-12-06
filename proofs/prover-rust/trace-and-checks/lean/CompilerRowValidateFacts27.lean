import CompilerRowValidate27
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_profile
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

abbrev LeafR27 := core.result.Result Unit PoolV1PairLeafErrorV1

theorem chk27 (a b c : aspis_core.field.M31) (ha : a.val < 2147483647) (hb : b.val < 2147483647)
    (E : PoolV1PairLeafErrorV1) (K : Result LeafR27)
    (h : (do
      let m ← aspis_core.field.M31.mul a b
      let bb ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m c
      if bb then ok (core.result.Result.Err E) else K) = ok (core.result.Result.Ok ())) :
    a.val * b.val % 2147483647 = c.val ∧ K = ok (core.result.Result.Ok ()) := by
  obtain ⟨m, hm, h⟩ := I1.bind_returns _ _ _ h
  have vm := m31_mul_val27 a b m ha hb hm
  obtain ⟨bb, hbb, h⟩ := I1.bind_returns _ _ _ h
  have iff := ne_trait27 m c bb hbb
  cases bb
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨?_, h⟩
    have : m = c := by
      by_contra hne
      exact absurd (iff.2 hne) (by simp)
    rw [← vm, this]
  · simp only [↓reduceIte] at h
    cases Result.ok_injective h

theorem idx_chk27 (sc : Array aspis_core.field.M31 8#usize) (k : Usize) (hk : k.val < 8)
    (can : ∀ j, j < 8 → (sc[j]!).val < 2147483647) (omo : aspis_core.field.M31) (homo : omo.val < 2147483647)
    (E : PoolV1PairLeafErrorV1) (K : Result LeafR27)
    (h : (do
      let m5 ← Array.index_usize sc k
      let m6 ← aspis_core.field.M31.mul omo m5
      let b5 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m6
        aspis_core.field.M31.ZERO
      if b5 then ok (core.result.Result.Err E) else K) = ok (core.result.Result.Ok ())) :
    omo.val * (sc[k.val]!).val % 2147483647 = 0 ∧ K = ok (core.result.Result.Ok ()) := by
  obtain ⟨m5, hm5, h⟩ := I1.bind_returns _ _ _ h
  have e5 := index_read _ _ _ hm5
  have c5 : m5.val < 2147483647 := by rw [e5]; exact can _ hk
  obtain ⟨z, h⟩ := chk27 omo m5 aspis_core.field.M31.ZERO homo c5 E K h
  rw [e5] at z
  rw [z, m31_zero_val27]
  exact ⟨rfl, h⟩

theorem last27 (occ m2 : aspis_core.field.M31)
    (h : (do
      let b13 ← aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq occ aspis_core.field.M31.ONE
      if b13 then
        do
        let b14 ← aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq m2 aspis_core.field.M31.ZERO
        if b14 then ok (core.result.Result.Err PoolV1PairLeafErrorV1.OccupiedSentinelZero)
        else ok (core.result.Result.Ok ())
      else ok (core.result.Result.Ok ())) = ok (core.result.Result.Ok ())) :
    occ.val = 1 → m2.val ≠ 0 := by
  intro ho1
  obtain ⟨b13, hb13, h⟩ := I1.bind_returns _ _ _ h
  have i13 := eq_m31_27 _ _ _ hb13
  have e1 : occ = aspis_core.field.M31.ONE := by
    apply UScalar.eq_of_val_eq; rw [ho1, m31_one_val27]
  cases b13
  · exact absurd (i13.2 e1) (by simp)
  · simp only [↓reduceIte] at h
    obtain ⟨b14, hb14, h⟩ := I1.bind_returns _ _ _ h
    have i14 := eq_m31_27 _ _ _ hb14
    cases b14
    · intro hz
      have : m2 = aspis_core.field.M31.ZERO := by
        apply UScalar.eq_of_val_eq; rw [hz, m31_zero_val27]
      exact absurd (i14.2 this) (by simp)
    · simp only [↓reduceIte] at h
      cases Result.ok_injective h

def LeafFacts27 (l : PoolV1PairLeafWitnessV1) : Prop :=
  l.second_occupied.val < 2147483647 ∧ l.second_occupancy_inverse.val < 2147483647 ∧
  (∀ k, k < 8 → (l.second_commitment[k]!).val < 2147483647) ∧
  (l.second_occupied.val = 0 ∨ l.second_occupied.val = 1) ∧
  (l.second_commitment[7]!).val * l.second_occupancy_inverse.val % 2147483647 = l.second_occupied.val ∧
  (l.second_occupied.val = 0 → l.second_occupancy_inverse.val = 0) ∧
  (l.second_occupied.val = 0 → ∀ k, k < 8 → (l.second_commitment[k]!).val = 0) ∧
  (l.second_occupied.val = 1 → (l.second_commitment[7]!).val ≠ 0)

theorem validate_facts27 (platform : I1.PlatformWord64) (l : PoolV1PairLeafWitnessV1)
    (h : PoolV1PairLeafWitnessV1.validate l = ok (core.result.Result.Ok ())) : LeafFacts27 l := by
  unfold PoolV1PairLeafWitnessV1.validate at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  have can2 := canon_loop27 platform l.second_commitment 0#usize (by simp) (by simp) true
    (by unfold digest_is_canonical at hb1; exact hb1) rfl
  by_cases hg1 : l.second_occupied ≥ aspis_core.field.P
  · simp only [hg1, ↓reduceIte] at h
    cases Result.ok_injective h
  simp only [hg1, ↓reduceIte] at h
  have hocc : l.second_occupied.val < 2147483647 := by simpa [aspis_core.field.P, UScalar.le_equiv] using hg1
  by_cases hg2 : l.second_occupancy_inverse ≥ aspis_core.field.P
  · simp only [hg2, ↓reduceIte] at h
    cases Result.ok_injective h
  simp only [hg2, ↓reduceIte] at h
  have hinv : l.second_occupancy_inverse.val < 2147483647 := by simpa [aspis_core.field.P, UScalar.le_equiv] using hg2
  obtain ⟨omo, homo, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m, hm, h⟩ := I1.bind_returns _ _ _ h
  have one_lt : aspis_core.field.M31.ONE.val < 2147483647 := by rw [m31_one_val27]; omega
  have vomo := m31_sub_val27 _ _ _ one_lt hocc homo
  have vm := m31_sub_val27 _ _ _ hocc one_lt hm
  rw [m31_one_val27] at vomo vm
  have omo_lt : omo.val < 2147483647 := by rw [vomo]; exact Nat.mod_lt _ (by omega)
  have m_lt : m.val < 2147483647 := by rw [vm]; exact Nat.mod_lt _ (by omega)
  obtain ⟨e1, h⟩ := chk27 _ _ aspis_core.field.M31.ZERO hocc m_lt _ _ h
  rw [m31_zero_val27, vm] at e1
  have hbool := bool27 _ hocc e1
  obtain ⟨m2, hm2, h⟩ := I1.bind_returns _ _ _ h
  unfold PoolV1PairLeafWitnessV1.second_sentinel POOL_V1_PAIR_SECOND_SENTINEL_LANE at hm2
  have em2 := index_read _ _ _ hm2
  have m2_lt : m2.val < 2147483647 := by rw [em2]; exact can2 7 (by omega)
  obtain ⟨e3, h⟩ := chk27 m2 l.second_occupancy_inverse l.second_occupied m2_lt hinv _ _ h
  obtain ⟨e4, h⟩ := chk27 omo l.second_occupancy_inverse aspis_core.field.M31.ZERO omo_lt hinv _ _ h
  rw [m31_zero_val27] at e4
  obtain ⟨z0, h⟩ := idx_chk27 _ 0#usize (by decide) can2 omo omo_lt _ _ h
  obtain ⟨z1, h⟩ := idx_chk27 _ 1#usize (by decide) can2 omo omo_lt _ _ h
  obtain ⟨z2, h⟩ := idx_chk27 _ 2#usize (by decide) can2 omo omo_lt _ _ h
  obtain ⟨z3, h⟩ := idx_chk27 _ 3#usize (by decide) can2 omo omo_lt _ _ h
  obtain ⟨z4, h⟩ := idx_chk27 _ 4#usize (by decide) can2 omo omo_lt _ _ h
  obtain ⟨z5, h⟩ := idx_chk27 _ 5#usize (by decide) can2 omo omo_lt _ _ h
  obtain ⟨z6, h⟩ := idx_chk27 _ 6#usize (by decide) can2 omo omo_lt _ _ h
  obtain ⟨z7, h⟩ := idx_chk27 _ 7#usize (by decide) can2 omo omo_lt _ _ h
  have hlast := last27 l.second_occupied m2 h
  have z0' : omo.val * (l.second_commitment[0]!).val % 2147483647 = 0 := z0
  have z1' : omo.val * (l.second_commitment[1]!).val % 2147483647 = 0 := z1
  have z2' : omo.val * (l.second_commitment[2]!).val % 2147483647 = 0 := z2
  have z3' : omo.val * (l.second_commitment[3]!).val % 2147483647 = 0 := z3
  have z4' : omo.val * (l.second_commitment[4]!).val % 2147483647 = 0 := z4
  have z5' : omo.val * (l.second_commitment[5]!).val % 2147483647 = 0 := z5
  have z6' : omo.val * (l.second_commitment[6]!).val % 2147483647 = 0 := z6
  have z7' : omo.val * (l.second_commitment[7]!).val % 2147483647 = 0 := z7
  have em2' : m2.val = (l.second_commitment[7]!).val := by rw [em2]; rfl
  refine ⟨hocc, hinv, can2, hbool, ?_, ?_, ?_, ?_⟩
  · rw [← em2']; exact e3
  · intro h0
    have : omo.val = 1 := by rw [vomo, h0]
    rw [this] at e4
    have := Nat.mod_eq_of_lt (a := l.second_occupancy_inverse.val) (b := 2147483647) hinv
    omega
  · intro h0 k hk
    have ho : omo.val = 1 := by rw [vomo, h0]
    rw [ho] at z0' z1' z2' z3' z4' z5' z6' z7'
    have c := can2 k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := Nat.mod_eq_of_lt (a := (l.second_commitment[0]!).val) (b := 2147483647) c; omega
    · have := Nat.mod_eq_of_lt (a := (l.second_commitment[1]!).val) (b := 2147483647) c; omega
    · have := Nat.mod_eq_of_lt (a := (l.second_commitment[2]!).val) (b := 2147483647) c; omega
    · have := Nat.mod_eq_of_lt (a := (l.second_commitment[3]!).val) (b := 2147483647) c; omega
    · have := Nat.mod_eq_of_lt (a := (l.second_commitment[4]!).val) (b := 2147483647) c; omega
    · have := Nat.mod_eq_of_lt (a := (l.second_commitment[5]!).val) (b := 2147483647) c; omega
    · have := Nat.mod_eq_of_lt (a := (l.second_commitment[6]!).val) (b := 2147483647) c; omega
    · have := Nat.mod_eq_of_lt (a := (l.second_commitment[7]!).val) (b := 2147483647) c; omega
  · intro h1
    have := hlast h1
    rwa [em2'] at this

#print axioms validate_facts27
end I2
