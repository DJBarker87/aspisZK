import R0P.Poseidon

/-! Symbolic projection for the pinned oracle's final three-branch expression.
This is model algebra, not a refinement of the raw-limb round kernels. -/
set_option autoImplicit false
namespace AspisRefine.Semantic
open R0P
variable {K : Type} [Field K]

/-- Packing commutes with the three weighted successor differences, for
arbitrary extension-field inputs. No base-typing or round equation is assumed. -/
theorem pack_three_residuals {F : Subfield K} (B : PackBasis F)
    (target leading full internal : Fin 4 → K) (block l f i : K) :
    pack4 B (fun j => block * (((0 + l * (target j - leading j)) +
        f * (target j - full j)) + i * (target j - internal j))) =
      block * (((0 + l * (pack4 B target - pack4 B leading)) +
        f * (pack4 B target - pack4 B full)) +
        i * (pack4 B target - pack4 B internal)) := by
  unfold pack4
  ring

/-- Exact algebraic projection of the existing model residual, in the
pinned emitted oracle's group order. Round functions stay symbolic. -/
theorem poseidon_projection {F : Subfield K} (B : PackBasis F)
    (o : Openings K) (block : K) (low : Fin 16 → K) (group : Fin 4) :
    pack4 B (fun limb : Fin 4 => poseidonScalarResidual o block low
      ⟨4 * group.val + limb.val, by omega⟩) =
    let atGroup := fun (v : Fin 16 → K) (limb : Fin 4) =>
      v ⟨4 * group.val + limb.val, by omega⟩
    let fullLow := ([1, 9, 10] : List (Fin 16)).foldl (fun sum row => sum + low row) 0
    let internalLow := (List.ofFn (fun i : Fin 7 => low ⟨i.val + 2, by omega⟩)).foldl (· + ·) 0
    block * (((0 + low 0 * (pack4 B (atGroup o.succ) -
      pack4 B (atGroup (poseidonLeadingPair o.z o.xor12)))) +
      fullLow * (pack4 B (atGroup o.succ) -
        pack4 B (atGroup (poseidonInterpolatedFullPair o.z low)))) +
      internalLow * (pack4 B (atGroup o.succ) -
        pack4 B (atGroup (poseidonInterpolatedInternalPair o.z low)))) := by
  dsimp only [poseidonScalarResidual]
  exact pack_three_residuals B _ _ _ _ _ _ _ _

#print axioms pack_three_residuals
#print axioms poseidon_projection
end AspisRefine.Semantic
