import AspisHonestStoredProof

set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestEncodingAppend
open AspisR1

/-- Concatenation is proved with symbolic dimensions, before using 8 or 71. -/
theorem encode_add {A B : Type} (encode : A → List B) {n m : Nat}
    (a : Fin n → A) (b : Fin m → A) :
    FixedWidthDecoder.encode encode (Fin.addCases a b) =
      FixedWidthDecoder.encode encode a ++ FixedWidthDecoder.encode encode b := by
  simp [FixedWidthDecoder.encode, List.ofFn_add, Fin.addCases, Fin.castLE]

#print axioms encode_add
end AspisRefine.HonestEncodingAppend
