import AspisHonestWordPacking

/-! The folded commitment tree as the Rust prover builds it (crates/aspis-r1-cost-probe/src/prover.rs:578-594,
`folded_leaves`): leaf u carries word[4u..4u+4] for u < 2^16 and the zero value, encoded as 128 zero bytes, otherwise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFoldedPadded
open AspisR1 AspisR1.FoldedLeafCodec

def foldedPadded (w : LiteralTranscript.VWord) (leaf : Nat) : Folded :=
  if leaf < 65536 then HonestWordPacking.folded w leaf else fun _ => 0

theorem foldedPadded_of_lt (w : LiteralTranscript.VWord) (leaf : Nat) (h : leaf < 65536) :
    foldedPadded w leaf = HonestWordPacking.folded w leaf := by
  simp [foldedPadded, h]

theorem foldedPadded_of_ge (w : LiteralTranscript.VWord) (leaf : Nat) (h : 65536 ≤ leaf) :
    foldedPadded w leaf = fun _ => 0 := by
  simp [foldedPadded, Nat.not_lt.mpr h]

theorem encodeFolded_zero : encodeFolded (fun _ => (0 : Wide)) = List.replicate 128 0 := by
  have hlimb : WideExactLimbCodec.pairExactEquiv.symm (0 : Wide) = (fun _ => 0, fun _ => 0) := by
    apply WideExactLimbCodec.pairExactEquiv.injective
    simp only [Equiv.apply_symm_apply, WideExactLimbCodec.pairExactEquiv_apply,
      WideExactLimbCodec.pairToExact, RetainedExactLimbCodec.qm31ExactLimbEquiv_apply,
      RetainedExactLimbCodec.limbsToQM31Exact, map_zero]
    rfl
  have hm31 : ∀ b : Fin 4, RetainedFieldByteCodec.encodeM31LE 0 b = 0 := by
    intro b; fin_cases b <;> rfl
  have hqm : ∀ j : Fin 16, RetainedFieldByteCodec.encodeQM31LE (fun _ => 0) j = 0 := fun j =>
    hm31 _
  have hwide : StrictWideByteCodec.encodeWideLE (fun _ => 0, fun _ => 0) = fun _ => 0 := by
    funext i
    unfold StrictWideByteCodec.encodeWideLE
    refine Fin.addCases (m := 16) (n := 16) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hqm j
    · rw [Fin.append_right]; exact hqm j
  have hencW : encodeWide (0 : Wide) = List.replicate 32 0 := by
    unfold encodeWide
    rw [hlimb, hwide]
    exact List.ofFn_const 32 0
  unfold encodeFolded FixedWidthDecoder.encode
  rw [List.ofFn_const, List.flatMap_replicate, hencW]
  rfl

end AspisRefine.HonestFoldedPadded
