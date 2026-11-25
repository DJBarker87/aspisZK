import Scan
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.pair_tree_profile
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem nested0_scan (platform : PlatformWord64) (a : PoolV1MembershipWitnessV1) (initial : Bool) :
    forest_witness_canonical_loop0 a initial 0#usize
      ⦃ out => out = true → initial = true ∧ ∀ d ∈ a.siblings.val, CanonDigest d ⦄ := by
  unfold forest_witness_canonical_loop0
  have hd : a.siblings.val.length = 20 := by simpa using a.siblings.hSize
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => 20 - p.2.val)
    (fun p => p.2.val ≤ 20 ∧ (p.1 = true → initial = true ∧
      ∀ j (hj : j < a.siblings.val.length), j < p.2.val → CanonDigest a.siblings.val[j]))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb ⊢
    unfold forest_witness_canonical_loop0.body
    simp only [lift, bind_ok]
    by_cases hlt : i < Slice.len (Array.to_slice a.siblings)
    · have hn : i.val < 20 := by simpa [UScalar.lt_equiv] using hlt
      have hindex : Array.index_usize a.siblings i = ok a.siblings.val[i.val] := by
        simp [Array.index_usize, List.getElem?_eq_getElem (by omega : i.val < a.siblings.val.length)]
      have hs := succ_val platform i (by omega)
      cases b
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true, lift, bind_ok, spec_ok]
        exact ⟨⟨by omega, by simp⟩, by omega⟩
      · simp only [hlt, ↓reduceIte, hindex, bind_ok]
        apply spec_bind (digest_scan platform a.siblings.val[i.val] true 0#usize (by simp) (by simp))
        intro valid hv
        simp only [lift, bind_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro ht
        refine ⟨(hb rfl).1, ?_⟩
        intro j hj hjpre
        by_cases he : j < i.val
        · exact (hb rfl).2 j hj he
        · have heq : j = i.val := by omega
          subst j
          exact hv ht
    · have hn : ¬ i.val < 20 := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt, ↓reduceIte, spec_ok]
      intro ht
      refine ⟨(hb ht).1, ?_⟩
      intro d hm
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
      subst d
      exact (hb ht).2 j hj (by omega)
  · exact ⟨by simp, fun ht => ⟨ht, by simp⟩⟩
#print axioms nested0_scan

theorem nested1_scan (platform : PlatformWord64) (a : Array (Array M31 8#usize) 3#usize) (initial : Bool) :
    forest_witness_canonical_loop1 a initial 0#usize
      ⦃ out => out = true → initial = true ∧ ∀ d ∈ a.val, CanonDigest d ⦄ := by
  unfold forest_witness_canonical_loop1
  have hd : a.val.length = 3 := by simpa using a.hSize
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ (p.1 = true → initial = true ∧
      ∀ j (hj : j < a.val.length), j < p.2.val → CanonDigest a.val[j]))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb ⊢
    unfold forest_witness_canonical_loop1.body
    simp only [lift, bind_ok]
    by_cases hlt : i < Slice.len (Array.to_slice a)
    · have hn : i.val < 3 := by simpa [UScalar.lt_equiv] using hlt
      have hindex : Array.index_usize a i = ok a.val[i.val] := by
        simp [Array.index_usize, List.getElem?_eq_getElem (by omega : i.val < a.val.length)]
      have hs := succ_val platform i (by omega)
      cases b
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true, lift, bind_ok, spec_ok]
        exact ⟨⟨by omega, by simp⟩, by omega⟩
      · simp only [hlt, ↓reduceIte, hindex, bind_ok]
        apply spec_bind (digest_scan platform a.val[i.val] true 0#usize (by simp) (by simp))
        intro valid hv
        simp only [lift, bind_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro ht
        refine ⟨(hb rfl).1, ?_⟩
        intro j hj hjpre
        by_cases he : j < i.val
        · exact (hb rfl).2 j hj he
        · have heq : j = i.val := by omega
          subst j
          exact hv ht
    · have hn : ¬ i.val < 3 := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt, ↓reduceIte, spec_ok]
      intro ht
      refine ⟨(hb ht).1, ?_⟩
      intro d hm
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
      subst d
      exact (hb ht).2 j hj (by omega)
  · exact ⟨by simp, fun ht => ⟨ht, by simp⟩⟩
#print axioms nested1_scan

theorem nested2_scan (platform : PlatformWord64) (a : PoolV1PairLiveSnapshotV1) (initial : Bool) :
    forest_witness_canonical_loop2 a initial 0#usize
      ⦃ out => out = true → initial = true ∧ ∀ d ∈ a.frontier.val, CanonDigest d ⦄ := by
  unfold forest_witness_canonical_loop2
  have hd : a.frontier.val.length = 20 := by simpa using a.frontier.hSize
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => 20 - p.2.val)
    (fun p => p.2.val ≤ 20 ∧ (p.1 = true → initial = true ∧
      ∀ j (hj : j < a.frontier.val.length), j < p.2.val → CanonDigest a.frontier.val[j]))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb ⊢
    unfold forest_witness_canonical_loop2.body
    simp only [lift, bind_ok]
    by_cases hlt : i < Slice.len (Array.to_slice a.frontier)
    · have hn : i.val < 20 := by simpa [UScalar.lt_equiv] using hlt
      have hindex : Array.index_usize a.frontier i = ok a.frontier.val[i.val] := by
        simp [Array.index_usize, List.getElem?_eq_getElem (by omega : i.val < a.frontier.val.length)]
      have hs := succ_val platform i (by omega)
      cases b
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true, lift, bind_ok, spec_ok]
        exact ⟨⟨by omega, by simp⟩, by omega⟩
      · simp only [hlt, ↓reduceIte, hindex, bind_ok]
        apply spec_bind (digest_scan platform a.frontier.val[i.val] true 0#usize (by simp) (by simp))
        intro valid hv
        simp only [lift, bind_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro ht
        refine ⟨(hb rfl).1, ?_⟩
        intro j hj hjpre
        by_cases he : j < i.val
        · exact (hb rfl).2 j hj he
        · have heq : j = i.val := by omega
          subst j
          exact hv ht
    · have hn : ¬ i.val < 20 := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt, ↓reduceIte, spec_ok]
      intro ht
      refine ⟨(hb ht).1, ?_⟩
      intro d hm
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
      subst d
      exact (hb ht).2 j hj (by omega)
  · exact ⟨by simp, fun ht => ⟨ht, by simp⟩⟩
#print axioms nested2_scan
end I1

