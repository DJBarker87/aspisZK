import R1PublicSourceRawEncodingSuccess

set_option autoImplicit false
namespace AspisR1.PublicSourceRawSuccess
open PublicSourceRaw

theorem decode_of_serialize (p : Public) (bytes : Bytes)
    (h : serialize p = some bytes) (hn : NonzeroWithdrawal p)
    (hd : DestinationShape p) (hf : PublicSourceRawMap.FeeShape p) :
    ∃ wire, toWire p = some wire ∧
      PublicByteCodec.decode bytes = some (SemanticPublicWire.toPublic wire) := by
  obtain ⟨wire, hw, _⟩ := toWire_of_serialize p bytes h
  exact ⟨wire, hw, PublicSourceRawMap.decode_of_serialize p _ bytes h
    ⟨wire, hw, rfl⟩ hn hd hf⟩


#print axioms decode_of_serialize
end AspisR1.PublicSourceRawSuccess
