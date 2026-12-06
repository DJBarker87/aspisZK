import AspisDig

/-! RuntimeSha256Value: ordered request slices are hashed to H's reply.
This is a contract hypothesis, not an axiom or a claim for arbitrary H.
The binding lead ruling groups hashv and Hash.to_bytes under this composed
value contract (the external map separately labels to_bytes SdkTypeModels).
Names are resolved inside AspisX1 to survive external namespace packaging. -/
set_option autoImplicit false
namespace AspisX1
open Aeneas Aeneas.Std AspisRefine

def _root_.AspisContracts.RuntimeSha256Value.digest (H : Oracle) : Prop :=
  ∀ (parts : Parts),
    (do let h ← solana_sha256_hasher.hashv parts
        solana_hash.Hash.to_bytes h) = .ok (bytesOf (H (flatten parts)))

end AspisX1
