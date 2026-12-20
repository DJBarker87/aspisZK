import DispatchVerifier

namespace V2.Refine.Explicit
open Aeneas Aeneas.Std AspisV2
noncomputable section

scoped instance : Monad Program where
  pure a := .silent (.ok a)
  bind := Program.seq

scoped instance : MonadLift Result Program where
  monadLift := Program.silent

def hostDigest (_ : SolanaDigest) (p : Parts) := Program.digest p
def hostInto (_ : SolanaDigest) (p : Parts) (_ : Block) := Program.digest p

end
end V2.Refine.Explicit
