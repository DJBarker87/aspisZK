import SharedBinaryRecordGrammar
import BinGrammar

/-! Equality bridge only: existing Bin proofs transport by rewriting. -/
set_option autoImplicit false
namespace AspisR1.BinSharedGrammarBridge
open BinMerkle32Path


theorem leaf_eq (tag : Byte) (packed salt : List Byte) :
    BinMerkle32Leaf.leafInput tag packed salt = AspisR1.SharedBinaryRecordGrammar.leafInput tag packed salt := rfl

theorem class_eq (c : WireBindingRecordCodec.Tx1Class) :
    c.size = AspisR1.SharedBinaryRecordGrammar.classSize c := rfl

theorem binding_eq (r : WireBindingRecordCodec.BindingRecord) :
    r.bytes = AspisR1.SharedBinaryRecordGrammar.bindingBytes r := rfl


theorem leaf_uint8_eq (tag : Byte) (packed salt : List Byte) :
    (BinMerkle32Leaf.leafInput tag packed salt).map (fun b => b.val.toUInt8) =
      AspisR1.SharedBinaryRecordGrammar.leafInput tag.val.toUInt8
        (packed.map (fun b => b.val.toUInt8)) (salt.map (fun b => b.val.toUInt8)) := by
  simp [BinMerkle32Leaf.leafInput, AspisR1.SharedBinaryRecordGrammar.leafInput]
  rfl

#print axioms leaf_uint8_eq
#print axioms leaf_eq
#print axioms class_eq
#print axioms binding_eq
end AspisR1.BinSharedGrammarBridge
