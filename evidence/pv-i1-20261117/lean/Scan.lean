import ProverAspis.Funs
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_forest_trace
abbrev PlatformWord64 : Prop := System.Platform.numBits = 64
abbrev M31 := aspis_core.field.M31
def CanonM (x : M31) : Prop := x.val < 2147483647
def CanonDigest (d : Array M31 8#usize) : Prop := ∀ x ∈ d.val, CanonM x
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] UScalar.cMax
set_option maxRecDepth 2048

theorem succ_val (platform : PlatformWord64) (i : Usize) (hi : i.val < 65536) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  simp [Usize.size, Usize.numBits, platform, PlatformWord64] at *
  omega

theorem digest_scan (platform : PlatformWord64) (d : Array M31 8#usize)
    (b : Bool) (i : Usize) (hi : i.val ≤ 8)
    (hb : b = true → ∀ j (hj : j < d.val.length), j < i.val → CanonM d.val[j]) :
    forest_digest_canonical_loop d b i ⦃ out => out = true → CanonDigest d ⦄ := by
  unfold forest_digest_canonical_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧ (p.1 = true → ∀ j (hj : j < d.val.length), j < p.2.val → CanonM d.val[j]))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb ⊢
    unfold forest_digest_canonical_loop.body
    simp only [lift, bind_ok]
    by_cases hlt : i < Slice.len (Array.to_slice d)
    · have hn : i.val < 8 := by simpa [UScalar.lt_equiv] using hlt
      have hd : d.val.length = 8 := by simpa using d.hSize
      have hindex : Array.index_usize d i = ok d.val[i.val] := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem (by omega : i.val < d.val.length)]
      have hs := succ_val platform i (by omega)
      cases b <;> simp only [hlt, ↓reduceIte, Bool.false_eq_true, Bool.true_eq, hindex, bind_ok, lift, spec_ok]
      · exact ⟨⟨by omega, by simp⟩, by omega⟩
      · refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hc j hj hjpre
        by_cases he : j < i.val
        · exact hb rfl j hj he
        · have heq : j = i.val := by omega
          subst j
          simpa [CanonM, aspis_core.field.P, UScalar.lt_equiv] using hc
    · have hn : ¬ i.val < 8 := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt, ↓reduceIte, spec_ok]
      intro ht x hx
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem hx
      subst x
      apply hb ht j hj
      have hd : d.val.length = 8 := by simpa using d.hSize
      omega
  · exact ⟨hi, hb⟩

theorem digest_return_canonical (platform : PlatformWord64) (d : Array M31 8#usize)
    (h : forest_digest_canonical d = ok true) : CanonDigest d := by
  have hs := digest_scan platform d true 0#usize (by simp) (by simp)
  change forest_digest_canonical d ⦃ out => out = true → CanonDigest d ⦄ at hs
  rw [h] at hs
  exact (spec_ok _ |>.mp hs) rfl
#print axioms digest_return_canonical
end I1

