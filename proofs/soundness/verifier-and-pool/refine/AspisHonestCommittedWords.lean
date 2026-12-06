import AspisHonestEncoderMap
import AspisHonestPlacedClosure
import R1LiteralTypedWords

/-! Actual typed C1/C2 data whose word is the exact circle encoding of the
placed trace's coefficients. This is a mathematical commitment-word binding;
root authentication and a stored proof are later obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCommittedWords
open R0P AspisR1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
attribute [local instance] Classical.propDecidable

def coeffs (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024) : Fin 29 → InitialMessage M31Exact :=
  SemSource.coeffsOf pi (HonestDigestPlacement.trace d)

def baseWord (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024) : Fin 29 → InitialWord M31Exact :=
  fun c => exactInitialEncoder (coeffs d pi c)

def c1 (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024) : LiteralTypedWords.C1Word :=
  fun i => (fun c => baseWord d pi (c.castLE (by omega)) i,
    algebraMap M31Exact QM31Exact (baseWord d pi 28 i))

def c2 (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024) : LiteralTypedWords.C2Word :=
  fun i c => algebraMap M31Exact QM31Exact (baseWord d pi ⟨26+c.val, by omega⟩ i)

def word (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024) : Fin 29 → InitialWord WideExact :=
  LiteralTypedWords.word ExactBaseProjection.embed (algebraMap QM31Exact WideExact) (c1 d pi) (c2 d pi)

theorem field_comp : (algebraMap QM31Exact WideExact).comp (algebraMap M31Exact QM31Exact) =
    ExactBaseProjection.embed := Subsingleton.elim _ _

theorem word_read (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (c : Fin 29) (i : Fin 1048576) :
    word d pi c i = ExactBaseProjection.embed (baseWord d pi c i) := by
  unfold word LiteralTypedWords.word
  split_ifs with hb h26 h27
  · rfl
  · have he : c = 26 := Fin.ext h26
    subst c
    exact DFunLike.congr_fun field_comp (baseWord d pi 26 i)
  · have he : c = 27 := Fin.ext h27
    subst c
    exact DFunLike.congr_fun field_comp (baseWord d pi 27 i)
  · have he : c = 28 := Fin.ext (by have := c.isLt; omega)
    subst c
    exact DFunLike.congr_fun field_comp (baseWord d pi 28 i)

theorem word_encoded (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024) :
    word d pi = fun c => exactInitialEncoder (fun r => ExactBaseProjection.embed (coeffs d pi c r)) := by
  funext c i
  rw [word_read]
  exact (congrFun (HonestEncoderMap.encoder ExactBaseProjection.embed (coeffs d pi c)) i).symm

theorem rows_read (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024) :
    SemSource.rowsOf pi (fun c r => ExactBaseProjection.embed (coeffs d pi c r)) =
      HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d) := by
  funext c r
  simp only [SemSource.rowsOf, coeffs, SemSource.coeffsOf, Equiv.symm_apply_apply]
  rfl

#print axioms field_comp
#print axioms word_read
#print axioms word_encoded
#print axioms rows_read
end AspisRefine.HonestCommittedWords
