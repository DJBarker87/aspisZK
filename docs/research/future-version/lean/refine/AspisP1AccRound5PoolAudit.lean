import AspisPoolRequestWire

/-! Separate Pool audit. No AspisX1 import or verifier native object path. -/
#print axioms AspisPayout.payout_bound
#print axioms AspisContracts.CoreArraySliceOps.poolSliceArrayNe
#print axioms AspisRefine.Pool.bind_ok_inv
#print axioms AspisRefine.Pool.request_bytes
#print axioms AspisRefine.Pool.request_wrong_length
#print axioms AspisRefine.Pool.request_encode_calls
#print axioms AspisRefine.Pool.request_encode_wire_of_calls
#print axioms AspisRefine.Pool.request_encode_layout
