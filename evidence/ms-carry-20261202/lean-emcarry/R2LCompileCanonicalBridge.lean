import R2LCompileBankCanonical

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Match I1's integer predicate to the serializer's exact scalar comparison. -/
theorem canon_word_iff (v : aspis_core.field.M31) :
    I1.CanonM v ↔ v < aspis_core.field.P := by
  simp only [I1.CanonM, UScalar.lt_equiv, I2.P_val27]

theorem digest_tail_i1 (d : Array aspis_core.field.M31 8#usize)
    (h : DigestTail d 0) : I1.CanonDigest d := by
  intro v hv
  exact (canon_word_iff v).mpr (digest_tail_words d h v hv)

theorem i1_digest_tail (d : Array aspis_core.field.M31 8#usize)
    (h : I1.CanonDigest d) : DigestTail d 0 := by
  intro k _ hk
  have hm : d[k]! ∈ d.val := by
    rw [Array.getElem!_Nat_eq, getElem!_pos d.val k (by have hl : d.val.length = 8 := d.property; omega)]
    exact List.getElem_mem _
  exact (canon_word_iff _).mp (h _ hm)

theorem digests_tail_i1 {n : Usize} (d : Array (Array aspis_core.field.M31 8#usize) n)
    (h : DigestsTail d 0) : ∀ a ∈ d.val, I1.CanonDigest a := by
  intro a ha
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp ha
  have hn : k < n.val := by have := d.property; omega
  have ht := digest_tail_i1 d[k]! (h k (Nat.zero_le _) hn)
  rw [Array.getElem!_Nat_eq, getElem!_pos d.val k hk, he] at ht
  exact ht

theorem i1_frontier_words (d : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (h : ∀ a ∈ d.val, I1.CanonDigest a) :
    ∀ row ∈ frontierWords d, ∀ v ∈ row, v < aspis_core.field.P := by
  apply frontier_tail_words
  intro k _ hk
  change k < 20 at hk
  apply i1_digest_tail
  have hm : d[k]! ∈ d.val := by
    rw [Array.getElem!_Nat_eq, getElem!_pos d.val k (by have hl : d.val.length = 20 := d.property; omega)]
    exact List.getElem_mem _
  exact h _ hm

/-- I1's existing exact withdrawal validator/entry transport supplies the sixth
remaining word family. Transfer's absent amount is vacuous. -/
theorem compile_amount_canonical (platform : I1.PlatformWord64)
    (p : I3.Payment32) (c : I1.Compilation) (returned : I3.CompileReturn32 p c) :
    ∀ v, (semanticView (I3.publicOf32 p c)).withdrawal_amount = some v →
      v < aspis_core.field.P := by
  cases p with
  | PrivateTransfer p =>
    intro v he
    cases he
  | Withdrawal p =>
    obtain ⟨w,ctx,s,h⟩ := returned
    have hv := (I1.withdrawal_value_bounds platform p w ctx s c h).2.1
    intro v he
    have he' : some p.amount = some v := he
    cases Option.some.inj he'
    exact (canon_word_iff _).mp hv

#print axioms digest_tail_i1
#print axioms i1_digest_tail
#print axioms digests_tail_i1
#print axioms i1_frontier_words
#print axioms compile_amount_canonical
end PTOP.R2L.Compile
