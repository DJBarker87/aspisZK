import AspisPrivacyCertificate63_64s6

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Changing a coordinate of another attempt leaves this attempt's complete
coin input unchanged. ADDED other_added is the attempt-index inequality. -/
theorem coinsOf_update_other64 (u : J57 → State) (k : Fin 8) (cn : CoinCoord50) (z : State)
    (other_added : cn.1 ≠ k) :
    coinsOf50 (jointCoins62 (Function.update u (.inr cn) z)) k = coinsOf50 (jointCoins62 u) k := by
  have eq : (fun f => jointCoins62 (Function.update u (.inr cn) z) (k,f)) =
      (fun f => jointCoins62 u (k,f)) := by
    funext f
    apply Function.update_of_ne
    intro same_added
    exact other_added (congrArg Prod.fst (Sum.inr.inj same_added)).symm
  exact congrArg (fun q : CoinField50 → State =>
    (q .nonce,fun i : Fin 16 => (q (.root i),q (.saltSeed i)))) eq

/-- A later-attempt coordinate is arbitrarily changeable on a first-attempt
reservation stop: the complete simulator run and the actual class stay equal.
No run/class-invariance premise is retained. -/
theorem later_coin_reservation_invariant64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (sec : Secrets) (cn : CoinCoord50)
    (precheck_added : publicPrecheck21 s0 = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce)
    (later_added : cn.1 ≠ 0) (z : State) :
    sim62 s0 store publish0 (sharedHash62 s0 store x) (Function.update u (.inr cn) z) =
      sim62 s0 store publish0 (sharedHash62 s0 store x) u ∧
    classMap62 s0 store x u = classMap62 s0 store x (Function.update u (.inr cn) z) := by
  have entropy_v : getSecrets (coinsOf50 (jointCoins62 (Function.update u (.inr cn) z)) 0)
      (s0.data 0).available = .ok sec := by
    rw [coinsOf_update_other64 u 0 cn z later_added]
    exact entropy_added
  constructor
  · rw [sim_reservation64 s0 store publish0 x u sec precheck_added entropy_added reserved_added,
      sim_reservation64 s0 store publish0 x (Function.update u (.inr cn) z) sec precheck_added entropy_v reserved_added]
    simp only [Function.update_of_ne (show (Sum.inl 1 : J57) ≠ Sum.inr cn by intro h; cases h)]
  · exact classMap_reservation_congr64 s0 store x u _ sec sec entropy_added entropy_v reserved_added reserved_added

#print axioms coinsOf_update_other64
#print axioms later_coin_reservation_invariant64
end PTOP.AspisPrivacyCertificate62
