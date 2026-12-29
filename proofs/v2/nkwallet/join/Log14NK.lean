import nkwallet.join.ReorderNK
import nkwallet.mask.HeaderTransportNK
noncomputable section
namespace V2.Coupling.NK.R3.Stop12
open Sound Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign.Seeded.Online Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable (e : Fin orderF ≃ F) (c : Request) (w : Coins) (l : Log)
def log12 (H : MultiRho3.Hash) :=
  V2.NKWallet.Join.ReorderNK.logOfNK e (V2.NKWallet.Mask.HeaderTransport.pin8Oracle H) c w
#print axioms log12
end V2.Coupling.NK.R3.Stop12
