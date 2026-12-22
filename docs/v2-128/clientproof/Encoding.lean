import Bridge
namespace V2.ClientProof
open Aeneas Aeneas.Std
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
theorem encode (s : CPublic) :
    (statement s).encode_public_bytes = s.encode_public_bytes := by
  obtain ⟨p, t⟩ := s
  cases p <;> with_unfolding_all rfl
#print axioms encode
end V2.ClientProof
