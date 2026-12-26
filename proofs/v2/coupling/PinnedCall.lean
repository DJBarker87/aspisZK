import Join

noncomputable section
namespace V2.Coupling
open ProverRefine2 AspisV2Prover f5w24_prover Sound.RO
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def fixedHash : MultiRho3.Hash := value ∘ sha256Real

theorem fixedBlock : block ∘ fixedHash = sha256Real := by
  funext b
  rw [Function.comp_apply,block,fixedHash,Function.comp_apply,octets_value,bytes_sha256Real]
  rfl

variable (lib : Prover11.Pinned11)

include lib in
theorem pinnedDriver (u : InputPair) (s : Digest) :
    driver fixedHash u.pub u.trace s =
      prove_f5w24_with_master_seed u.pub u.trace .S2 (block s) := by
  apply specialise
  · rw [fixedBlock]; exact lib.hashv_eq
  · rw [fixedBlock]; exact lib.sha_eq

variable {I : Type} (o : Order) (e : Fin orderF ≃ Sound.F)
  (family : I → Wire.PublicPayment) (w : ∀ j, Online.Witness (Wire.statement (family j)))
  (input : I → InputPair)

/-- Pointwise statement at SHA-256. There is no probability estimate here. -/
theorem pinnedMatch (pay : ∀ j, Payment (family j) (input j))
    (reached : Reached o e family w input lib) (j : I) (s : Digest) :
    let c := Online.request (w j)
    let b := bundle o.perm e fixedHash c s
    Matches (Wire.serialise (MultiRho3.visit e fixedHash c b 7 le_rfl))
      (prove_f5w24_with_master_seed (input j).pub (input j).trace .S2 (block s)) := by
  intro c b
  rw [← pinnedDriver lib (input j),MultiRho3.visitEq]
  exact stopped _ _ _ _ (fromAttempts o e family w input lib pay reached fixedHash s j) _
    (running _ _ _ _ _ _ (tables lib).readyLo (tables lib).readyHi)

#print axioms pinnedDriver
#print axioms pinnedMatch
end V2.Coupling
