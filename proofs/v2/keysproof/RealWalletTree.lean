import compose.Compose
import ClientTenBound15
import ByteRunEquiv9
import RealWalletCoupling10
import keysproof.PrivacyTree

/-!
# KEYSPROOF: the real-wallet privacy headline at the key release (client R10)

`V2.ClientProof.RealWallet10.real_wallet_privacy10` bounds the statistical distance between the observable
campaign transcript of the translated wallet and the simulator by `privacyLimitWithSeed < dy 130`, with
wallet keys uniform on `Keys h` (`Experiment.law` samples `uniformOfFintype (Keys h)`).  At the key release
the wallet keys are derived from a 32-byte master through the HKDF tree of `KeyTreeModel.lean`, and the
change envelopes carry `salt24 = HKDF-Expand(tag_key, "aspis:v2:spent-tag" || input_commitment, 24)`
instead of 24 random bytes.

`real_wallet_privacy_tree10` is the headline with those two changes.  Before: `Close E.observed
E.simulated privacyLimitWithSeed`.  After: for every test within the work budget `t` (class `W t`), the
real observation (transcript, change-envelope salts) of the key-tree wallet and the simulator's
transcript with independent uniform salts differ by at most
`epsTree + εdk + epsPrf + privacyLimitWithSeed`.  The premises that are new are listed in the signature:
the HKDF assumption `hk`, the identity-key generator `dkprg`, the budget closures, injective labels,
distinct input commitments.  The premises of `real_wallet_privacy10` are unchanged.
-/

noncomputable section
namespace V2.KeysProof.RealWalletTree
open PMF V2.KeysProof
open Sound Sound.Geom Sound.IOP Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Coupling Coupling.Twelve Coupling.Fourteen Coupling.Fourteen.Adaptive
open Coupling.Fifteen AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof ByteRun9
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open V2.ClientProof.RealWallet10
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000

section
variable {I V : Type} {h m Q k : ℕ}
  (E : Experiment (Fin nMax → Digest) I V h m Q k)

/-- the observation law given the wallet keys `x` -/
def tG (x : Keys h) : PMF ((Keys h × Live.CampaignOut I V) × Execution) :=
  E.coins.bind fun r => (V2.ZK.uniformOfFintype (Words Q)).map fun y => E.reveal (x, E.out (r, x, y))

/-- `E.observed` is the mixture of `tG` over uniform keys: the keys are independent of the coins. -/
theorem observed_eq : E.observed = (V2.ZK.uniformOfFintype (Keys h)).bind (tG E) := by
  unfold Experiment.observed Experiment.law tG
  rw [PMF.map_bind]
  simp only [PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  rfl

/-- **Privacy at the key release, in terms of the transcript bound.**  `hpriv` is the conclusion of
`real_wallet_privacy10` (the same `Close E.observed E.simulated privacyLimitWithSeed`).  The conclusion
adds the change-envelope salts `tag24 tag_key (input commitment)` to the observation and replaces the
wallet keys by the images of key-tree seeds (`dkAll`): for every test in the budget class `W t`, real
and simulated observations differ by at most
`epsTree + εdk + epsPrf + privacyLimitWithSeed`. -/
theorem privacy_tree_of_close (H : Bytes → Bytes → B32) {W : Cls} {t : ℕ} {c : Fin 7 → ℕ}
    (hk : HkdfPrf W H) (l : Fin h ⊕ Unit → Bytes) (linj : Function.Injective l)
    (dkAll : (Fin h → B32) → Keys h) {n : ℕ}
    (cm : ((Keys h × Live.CampaignOut I V) × Execution) → Fin n → Bytes)
    (cA cB cC : ℕ)
    (clT : TreeClosure H l W (t + cA) c)
    (hA : ∀ k ∈ W t (((Keys h × Live.CampaignOut I V) × Execution) × Tags n),
      (fun sv : Out (Fin h ⊕ Unit) => (Psi H dkAll (tG E) cm sv.1).bind k) ∈
        W (t + cA) (Out (Fin h ⊕ Unit)))
    {εdk : ℝ}
    (dkprg : AdvLe (W (t + cB) (Keys h)) ((V2.ZK.uniformOfFintype (Fin h → B32)).map dkAll)
      (V2.ZK.uniformOfFintype (Keys h)) εdk)
    (hB : ∀ k ∈ W t (((Keys h × Live.CampaignOut I V) × Execution) × Tags n),
      (fun x => ((V2.ZK.uniformOfFintype B32).bind fun tk =>
          (tG E x).map fun v => (v, tagsOf H cm tk v)).bind k) ∈ W (t + cB) (Keys h))
    (hcm : ∀ x, ∀ v ∈ (tG E x).support, Function.Injective (cm v))
    (hC : ∀ v, ∀ k ∈ W t (((Keys h × Live.CampaignOut I V) × Execution) × Tags n),
      (fun w : Fin n → B32 => k (v, trunc24 w)) ∈ W (t + cC) (Fin n → B32))
    (hpriv : Close E.observed E.simulated privacyLimitWithSeed) :
    AdvLe (W t (((Keys h × Live.CampaignOut I V) × Execution) × Tags n))
      (realObs H l dkAll (tG E) cm) (simObs E.simulated)
      (epsTree (t + cA) c (Fintype.card (Fin h ⊕ Unit)) + εdk + epsPrf (t + cC) n +
        privacyLimitWithSeed) := by
  refine privacy_with_tags H l dkAll (tG E) cm hk linj cA cB cC clT hA dkprg hB hcm hC ?_
  rw [← observed_eq]
  exact hpriv

end

#print axioms observed_eq
#print axioms privacy_tree_of_close

end V2.KeysProof.RealWalletTree
