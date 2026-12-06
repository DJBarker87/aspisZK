import R2LCompileRawDigests
import R2LCompileCanonicalWords

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Canonicality of the exact raw bank word, with either selected bank. -/
theorem bank_word_canonical (c : I1.Compilation) (hcan : I1.CanonicalCompilation c)
    (col row : Nat) (hc : col < 16) (hr : row < 1024) :
    I2.bankWord9 c col row < aspis_core.field.P := by
  have shape : I1.BankShape
      (I2.bankByKind c.trace.stable.c1 c.trace.late (I2.registryBankKind row)) := by
    cases I2.registryBankKind row
    · exact hcan.1
    · exact hcan.2.1
  have h := I3.bank_cell_canon25 _ shape col row hc hr
  simpa only [I2.bankWord9, I1.CanonM, UScalar.lt_equiv, I2.P_val27] using h

/-- Turn a raw digest readback into word canonicality. -/
theorem digest_words_of_bank (c : I1.Compilation) (hcan : I1.CanonicalCompilation c)
    (row : Nat) (hr : row < 1024) (d : Array aspis_core.field.M31 8#usize)
    (readback : ∀ k, k < 8 → I2.bankWord9 c k row = d[k]!) :
    ∀ v ∈ d.val, v < aspis_core.field.P := by
  apply digest_tail_words
  intro k _ hk
  rw [← readback k hk]
  exact bank_word_canonical c hcan k row (by omega) hr

/-- Five remaining word families supplied for every actual compiler return.
Only the three named top rows below are retained. -/
theorem compile_five_canonical (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (p : I3.Payment32) (c : I1.Compilation) (returned : I3.CompileReturn32 p c) :
    let sp := semanticView (I3.publicOf32 p c)
    (∀ v ∈ sp.anchor.val, v < aspis_core.field.P) ∧
    (∀ v ∈ sp.nullifier.val, v < aspis_core.field.P) ∧
    (∀ r, sp.recipient = some r → ∀ v ∈ r.val, v < aspis_core.field.P) ∧
    (∀ v ∈ sp.change.val, v < aspis_core.field.P) ∧
    (∀ v ∈ sp.transition.candidate_afterstate.next_root.val, v < aspis_core.field.P) := by
  cases p with
  | PrivateTransfer p =>
    obtain ⟨w,ctx,s,h⟩ := returned
    have hcan := (I1.i1_target platform).1 p w ctx s c h
    obtain ⟨anchor,hf,_⟩ := I2.transfer_entry28 p w ctx s c h
    obtain ⟨ha,hn,hr,hc,ht⟩ := raw_digest_cells_five mapRow std platform _ _ _ _ _ _ _ c hf rfl
    exact ⟨digest_words_of_bank c hcan 907 (by decide) _ ha,
      digest_words_of_bank c hcan 427 (by decide) _ hn,
      fun r he => digest_words_of_bank c hcan 475 (by decide) r (hr r he),
      digest_words_of_bank c hcan 523 (by decide) _ hc,
      digest_words_of_bank c hcan 859 (by decide) _ ht⟩
  | Withdrawal p =>
    obtain ⟨w,ctx,s,h⟩ := returned
    have hcan := (I1.i1_target platform).2 p w ctx s c h
    obtain ⟨anchor,hf,_⟩ := I2.withdrawal_entry28 p w ctx s c h
    obtain ⟨ha,hn,hr,hc,ht⟩ := raw_digest_cells_five mapRow std platform _ _ _ _ _ _ _ c hf rfl
    exact ⟨digest_words_of_bank c hcan 907 (by decide) _ ha,
      digest_words_of_bank c hcan 427 (by decide) _ hn,
      fun r he => digest_words_of_bank c hcan 475 (by decide) r (hr r he),
      digest_words_of_bank c hcan 523 (by decide) _ hc,
      digest_words_of_bank c hcan 859 (by decide) _ ht⟩

#print axioms bank_word_canonical
#print axioms digest_words_of_bank
#print axioms compile_five_canonical
end PTOP.R2L.Compile
end
