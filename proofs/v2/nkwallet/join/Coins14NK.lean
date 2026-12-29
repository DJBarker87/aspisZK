import nkwallet.join.WalletDriverNK

noncomputable section
namespace V2.Coupling.NK
open PMF Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy MultiRho3
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire Joint Attempted Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 230000

def coins (D : Finset Bytes) (n : ℕ) : PMF (MultiRho3.Randomness D n) :=
  (uniformOfFintype (Table D)).bind fun u =>
    (uniformOfFintype (Fin n → Digest)).bind fun s => PMF.pure (u,s)

end V2.Coupling.NK
