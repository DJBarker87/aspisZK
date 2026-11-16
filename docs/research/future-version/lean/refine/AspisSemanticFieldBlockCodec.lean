import AspisSemanticByteCodec
import AspisSemanticFrontierBytes
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisR1

theorem arrayAt_ofFn {α : Type} {n : Usize} (a : Array α n) :
    List.ofFn (arrayAt a) = a.val := by
  apply List.ext_getElem
  · simp [a.property]
  · intro i hi hj
    simp [arrayAt]

theorem fieldBytes_model (xs : List aspis_core.field.M31)
    (hc : ∀ x ∈ xs, CanonM31 x) :
    (fieldBytes xs).map byteAbs =
      xs.flatMap (fun x => ExactLeafFieldCodec.encodeM31 (absM31 x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [fieldBytes, List.flatMap_cons, List.map_append] at *
    rw [m31_le_bytes_model x (hc x (by simp)), ih (by
      intro y hy; exact hc y (by simp [hy]))]

theorem fieldArrayBytes_model {n : Usize} (a : Array aspis_core.field.M31 n)
    (hc : ∀ x ∈ a.val, CanonM31 x) :
    (fieldBytes a.val).map byteAbs = PublicFieldBlockCodec.encodeFields
      (fun i => absM31 (arrayAt a i)) := by
  rw [fieldBytes_model a.val hc]
  unfold PublicFieldBlockCodec.encodeFields FixedWidthDecoder.encode
  have hm : List.ofFn (fun i => absM31 (arrayAt a i)) = a.val.map absM31 := by
    have h := (List.map_ofFn (f := arrayAt a) (g := absM31)).symm
    simpa only [Function.comp_def, arrayAt_ofFn] using h
  rw [hm, List.flatMap_map]

def absDigest (a : Array aspis_core.field.M31 8#usize) : PublicFieldBlockCodec.Digest :=
  fun i => absM31 (arrayAt a i)

def absFrontier (f : FrontierArray) : PublicFieldBlockCodec.Frontier :=
  fun i => absDigest (arrayAt f i)

theorem frontierByteList_model (f : FrontierArray)
    (hc : ∀ i, ∀ x ∈ (arrayAt f i).val, CanonM31 x) :
    (frontierByteList f).map byteAbs = PublicFieldBlockCodec.encodeFrontier (absFrontier f) := by
  simp only [frontierByteList, List.map_append, fieldArrayBytes_model _ (hc _)]
  simp only [PublicFieldBlockCodec.encodeFrontier, FixedWidthDecoder.encode,
    List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, absFrontier, absDigest,
    PublicFieldBlockCodec.encodeDigest]
  try dsimp only [absDigest]
  rfl

#print axioms arrayAt_ofFn
#print axioms fieldBytes_model
#print axioms fieldArrayBytes_model
#print axioms frontierByteList_model
end AspisRefine.Semantic
