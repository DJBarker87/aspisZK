import Sha256

namespace V2.Prover8
open V2.ProverRefine2 V2.Sound.RO.Exchange

-- Refer to the existing private SHA-256 definitions by their full names.
-- The kernel checks the definitional equalities below against Sha256.hashBytes.
open Lean in
elab "shaInternal" n:ident : term => do
  pure (mkConst (mkPrivateNameCore `Sha256 (`V2.ProverRefine2.Sha256 ++ n.getId)))

abbrev State := Array UInt32
def compress (s : State) (b : Bytes) := (shaInternal compressBlock) s b.toArray
def process (s : State) (n : Nat) (b : Bytes) := (shaInternal processBlocksFuel) s n b
def initial : State := (shaInternal initState)
def output (s : State) : Bytes := (List.range 8).flatMap fun i => (shaInternal unBe32) (s.getD i 0)

theorem block_step {s t u : State} {b rest : Bytes} {n : ℕ} (len : b.length = 64)
    (step : compress s b = t) (tail : process t n rest = u) :
    process s (n+1) (b ++ rest) = u := by
  change process (compress s ((b ++ rest).take 64)) n ((b ++ rest).drop 64) = _
  rw [← len, List.take_left, List.drop_left, step, tail]

theorem finish {msg : Bytes} {u : State} {n : ℕ} {bs : Bytes}
    (pad : Sha256.padMessage msg = bs) (len : bs.length / 64 = n)
    (chain : process initial n bs = u) : Sha256.hashBytes msg = output u := by
  change output (process initial ((Sha256.padMessage msg).length / 64) (Sha256.padMessage msg)) = _
  rw [pad,len,chain]

#print axioms block_step
#print axioms finish
end V2.Prover8
