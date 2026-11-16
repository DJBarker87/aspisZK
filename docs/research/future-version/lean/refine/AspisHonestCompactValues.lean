import AspisHonestSemanticReader
import AspisCodecParserFacts
import AspisParserChunks

/-! Symbolic compact value encoding. No full proof or large concrete field term
is evaluated: fixed-width slice and retained codec laws do the work. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCompactValues
open AspisR1 AspisR1.SemanticCoefficientCodec
open AspisR1.RetainedFieldByteCodec AspisR1.StrictWideByteCodec
open AspisR1.WideExactLimbCodec AspisR1.OraclePortCompactDraft

/-- The stored half of a low-wide value. -/
def compactLow (v : LowWide) : List (Fin 256) :=
  List.ofFn (encodeQM31LE (pairExactEquiv.symm v.val).1)

theorem compactLow_length (v : LowWide) : (compactLow v).length = 16 := by
  simp [compactLow]

theorem compactLow_canonical (v : LowWide) : canonical (compactLow v) := by
  apply (Parser.codec_qm31_canonical _ (compactLow_length v)).mp
  refine ⟨(pairExactEquiv.symm v.val).1, ?_⟩
  simp only [decodeQM31Bytes, compactLow, AspisR1.ListFieldCodec.fixedBytes?_ofFn, Option.bind_some,
    decodeQM31LE_encodeQM31LE]

theorem high_zero (v : LowWide) :
    (pairExactEquiv.symm v.val).2 = fun _ => 0 := by
  apply AspisR1.RetainedExactLimbCodec.qm31ExactLimbEquiv.injective
  have hh := congrArg (fun x : AspisWideTower.WideExact => x.im)
    (pairExactEquiv.apply_symm_apply v.val)
  change AspisR1.RetainedExactLimbCodec.qm31ExactLimbEquiv
    (pairExactEquiv.symm v.val).2 = _ at hh
  rw [v.property] at hh
  rw [hh]
  symm
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> rfl

/-- Zero padding recovers the existing full low-wide codec exactly. -/
theorem compactLow_pad (v : LowWide) :
    compactLow v ++ List.replicate 16 0 = encodeLow v := by
  have hz : List.ofFn (encodeQM31LE (fun _ => 0)) = List.replicate 16 0 := by
    change List.ofFn (fun _ : Fin 16 => (0 : Fin 256)) = _
    exact List.ofFn_const _ _
  rw [← hz]
  unfold encodeLow FoldedLeafCodec.encodeWide encodeWideLE
  rw [high_zero, List.ofFn_fin_append]
  rfl

def compactValues {n : Nat} (vs : Fin n → LowWide) : List (Fin 256) :=
  FixedWidthDecoder.encode compactLow vs

theorem compactValues_length {n : Nat} (vs : Fin n → LowWide) :
    (compactValues vs).length = 16 * n := by
  simp [compactValues, FixedWidthDecoder.encode, List.length_flatMap, Function.comp_def, compactLow_length,
    Nat.mul_comm]

theorem compactValues_slice {n : Nat} (vs : Fin n → LowWide) (i : Fin n) :
    slice (compactValues vs) (16 * i.val) 16 = compactLow (vs i) :=
  FixedWidthSlice.ofFn_flatMap_slice n compactLow 16 compactLow_length vs i

theorem compactValues_canonical {n : Nat} (vs : Fin n → LowWide) :
    canonical (compactValues vs) := by
  apply (Parser.canonical_chunks _ 4 n (by omega) (compactValues_length vs)).mpr
  intro j hj
  change canonical (slice (compactValues vs) (16*j) 16)
  rw [compactValues_slice vs ⟨j, hj⟩]
  exact compactLow_canonical _

/-- Expansion is a map over symbolic fixed-width blocks. -/
theorem compactValues_expand {n : Nat} (vs : Fin n → LowWide) :
    expand n (compactValues vs) = FixedWidthDecoder.encode encodeLow vs := by
  unfold expand
  have hr : List.range n = List.ofFn (fun i : Fin n => i.val) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [hr, List.map_ofFn]
  change (List.ofFn (fun i : Fin n =>
    slice (compactValues vs) (16*i.val) 16 ++ List.replicate 16 0)).flatten = _
  simp only [compactValues_slice, compactLow_pad]
  simp only [FixedWidthDecoder.encode, List.flatMap_def, List.map_ofFn, Function.comp_def]

#print axioms compactLow_length
#print axioms compactLow_canonical
#print axioms high_zero
#print axioms compactLow_pad
#print axioms compactValues_length
#print axioms compactValues_slice
#print axioms compactValues_canonical
#print axioms compactValues_expand
end AspisRefine.HonestCompactValues
end
