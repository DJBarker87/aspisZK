import RecordArrays
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.payment_relation
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private def RecordInv (p : core.ops.range.Range U32 × PoolV1MembershipWitnessV1 ×
    Array U32 24#usize × Array (Array U32 8#usize) 24#usize) : Prop :=
  (∀ d ∈ p.2.1.siblings.val, CanonDigest d) ∧
  (∀ b ∈ p.2.2.1.val, b.val ≤ 1) ∧ (∀ d ∈ p.2.2.2.val, CanonArray d)

theorem records_loop_return (rawClosed : RawConversionClosure)
    (iter : core.ops.range.Range U32) (a : Array (Array M31 8#usize) 3#usize)
    (dirs : Array Bool 3#usize) (selected : Bool) (membership : PoolV1MembershipWitnessV1)
    (other : Array M31 8#usize) (bits : Array U32 24#usize)
    (sibs : Array (Array U32 8#usize) 24#usize) out
    (ha : ∀ d ∈ a.val, CanonDigest d)
    (hm : ∀ d ∈ membership.siblings.val, CanonDigest d)
    (ho : CanonDigest other)
    (hb : ∀ b ∈ bits.val, b.val ≤ 1)
    (hs : ∀ d ∈ sibs.val, CanonArray d)
    (h : records_loop iter a dirs selected membership other bits sibs = ok out) :
    (∀ b ∈ out.1.val, b.val ≤ 1) ∧ (∀ d ∈ out.2.val, CanonArray d) := by
  apply loop_return_invariant
    (fun p => records_loop.body a dirs selected other p.1 p.2.1 p.2.2.1 p.2.2.2)
    RecordInv (fun out => (∀ b ∈ out.1.val, b.val ≤ 1) ∧
      (∀ d ∈ out.2.val, CanonArray d)) ?_ (iter, membership, bits, sibs) ⟨hm, hb, hs⟩ out h
  rintro ⟨iter, membership, bits, sibs⟩ ⟨hm, hb, hs⟩ r hr
  unfold records_loop.body at hr
  obtain ⟨⟨o, iter'⟩, _, hr⟩ := bind_returns _ _ _ hr
  cases o with
  | none =>
    have he := Result.ok_injective hr
    subst r
    exact ⟨hb, hs⟩
  | some level =>
    simp only [lift, bind_ok] at hr
    obtain ⟨⟨m', it', bit, sib⟩, hsel, hr⟩ := bind_returns _ _ _ hr
    have hsel' : (∀ d ∈ m'.siblings.val, CanonDigest d) ∧ bit.val ≤ 1 ∧ CanonDigest sib := by
      split at hsel
      · have he := Result.ok_injective hsel
        cases he
        exact ⟨hm, bool_conversion_bound _, ho⟩
      · obtain ⟨⟨m2, bit2, sib2⟩, hinner, hsel⟩ := bind_returns _ _ _ hsel
        have hi : (∀ d ∈ m2.siblings.val, CanonDigest d) ∧ bit2.val ≤ 1 ∧ CanonDigest sib2 := by
          split at hinner
          · obtain ⟨d, hd, hinner⟩ := bind_returns _ _ _ hinner
            have cd := array_index_preserves CanonDigest _ hm _ _ hd
            have he := Result.ok_injective hinner
            cases he
            exact ⟨hm, masked32_bound _, cd⟩
          · obtain ⟨b, _, hinner⟩ := bind_returns _ _ _ hinner
            obtain ⟨d, hd, hinner⟩ := bind_returns _ _ _ hinner
            have cd := array_index_preserves CanonDigest _ ha _ _ hd
            have he := Result.ok_injective hinner
            cases he
            exact ⟨hm, bool_conversion_bound _, cd⟩
        have he := Result.ok_injective hsel
        cases he
        exact hi
    obtain ⟨bits', hbits, hr⟩ := bind_returns _ _ _ hr
    have hb' := array_update_preserves (fun x : U32 => x.val ≤ 1) _ hb _ _ hsel'.2.1 _ hbits
    obtain ⟨d, hd, hr⟩ := bind_returns _ _ _ hr
    have cd := rawClosed _ _ hsel'.2.2 hd
    obtain ⟨sibs', hsibs, hr⟩ := bind_returns _ _ _ hr
    have hs' := array_update_preserves CanonArray _ hs _ _ cd _ hsibs
    have he := Result.ok_injective hr
    subst r
    exact ⟨hsel'.1, hb', hs'⟩

#print axioms records_loop_return
end I1
