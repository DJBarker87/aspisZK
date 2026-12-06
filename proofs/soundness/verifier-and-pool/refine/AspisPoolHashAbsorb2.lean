import AspisPoolHashTreeLoops2
import contracts.CoreSliceIteratorModel_poolChunks8_2

/-! A bounded symbolic absorption loop. This uses no Chunks contract: its
inner slice iterator and enumerate adapter have body-bearing library models. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1

abbrev WordEnum2 := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter aspis_core.field.M31)

def AbsorbInv2 (s : WordEnum2 × State) : Prop :=
  s.1.iter.slice.val.length ≤ 8 ∧ s.1.iter.i = s.1.count.val ∧
  s.1.count.val ≤ s.1.iter.slice.val.length ∧
  (∀ x ∈ s.1.iter.slice.val, Canon x) ∧ CanonicalWords11 s.2

 theorem absorb_loop (iter : WordEnum2) (state : State) (hi : AbsorbInv2 (iter,state)) :
    aspis_statement.poseidon2.hash_fields_loop0_loop0 iter state ⦃ CanonicalWords11 ⦄ := by
  unfold aspis_statement.poseidon2.hash_fields_loop0_loop0
  apply loop.spec_decr_nat (fun s => s.1.iter.slice.val.length - s.1.count.val)
    AbsorbInv2 CanonicalWords11
  · rintro ⟨it,st⟩ ⟨hlen,hcount,hbound,hwords,hstate⟩
    dsimp only at hlen hcount hbound hwords hstate
    unfold aspis_statement.poseidon2.hash_fields_loop0_loop0.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorSliceIter,core.slice.iter.IteratorSliceIter.next]
    split_ifs with hlt
    · have hi' : it.iter.i < it.iter.slice.val.length := by simpa using hlt
      have word : Canon (it.iter.slice.val[it.iter.i]'hi') :=
        hwords _ (List.getElem_mem _)
      simp only [bind_ok]
      step*
      all_goals first
        | scalar_tac
        | (dsimp only [AbsorbInv2]
           refine ⟨⟨hlen,?_,?_,hwords,by assumption⟩,?_⟩ <;> scalar_tac)
    · simp only [bind_ok]
      step*
  · exact hi

 theorem absorb_slice (chunk : Slice aspis_core.field.M31) (state : State)
    (hl : chunk.val.length ≤ 8) (hc : ∀ x ∈ chunk.val, Canon x)
    (hs : CanonicalWords11 state) :
    (do
      let i ← core.slice.Slice.iter chunk
      let e ← core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter aspis_core.field.M31) i
      aspis_statement.poseidon2.hash_fields_loop0_loop0 e state) ⦃ CanonicalWords11 ⦄ := by
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  apply absorb_loop
  exact ⟨hl,rfl,by scalar_tac,hc,hs⟩

#print axioms absorb_loop
#print axioms absorb_slice
end AspisRefine.PoolHash2
end
