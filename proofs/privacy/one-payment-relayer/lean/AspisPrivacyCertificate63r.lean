import AspisPrivacyCertificate63l
import AspisPrivacyCertificate63q
import AspisPrivacyCertificate63s
import AspisPrivacyCertificate63i
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate55bP
open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] Finset.univ Finset.sum Fintype.card

/-- The numerical Round147 bound from the structural construction obligations.
ADDED `stable_added`, `selected_cover_added`, `address_only_added` retain exactly
those still-open code obligations. ADDED `nonkey_count_added`, `key_count_added`
name coordinate classification; ADDED `walletKeys_added` is wallet generation. -/
theorem roundBound63 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (h k : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k)
    (stable_added : StableRemaining62 s0 store actual ext)
    (selected_cover_added : SelectedCoverRemaining62 s0 store publish0 actual)
    (address_only_added : AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 actual) (selectedSlots63 actual)) :
    RoundBoundRemaining62 s0 store publish0 d nu h k := by
  have inv := inventory63 s0 store actual isKey k nonkey_count_added key_count_added
  have pu : (0 : ℚ) ≤ 1/(2 : ℚ)^256 := by positivity
  have pk : (0 : ℚ) ≤ 1/(2 : ℚ)^h := by positivity
  let bound : ℚ := ((Q2 : ℚ)+1256)*((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h)
  have nonneg : 0 ≤ bound := by dsimp [bound]; positivity
  have charge := hit_charge55 (classMap62 s0 store) 156044361
    (classMap_count62 s0 store) actual ext stable_added.1 stable_added.2
    (selectedCoins63 actual) (selectedSlots63 actual)
    (fun _ u => jointCoins62 u) (fun _ u => PTOP.AspisPrivacyCertificate58dP.tapeOf58 u)
    (sameRest63 s0 store actual) (fun b => b = s0.publicInput.pubBytes)
    (sharedHash62 s0 store) (hitCode62 s0 store publish0) address_only_added
    outputReads62 (post62 s0 store (rawObserver62 s0 store publish0 d))
    (fun j a => windows57 s0.publicInput.pubBytes.length j a) (fun _ => Q2+1256)
    selected_cover_added
    (fun x u j => window_post_budget63 s0 store (rawObserver62 s0 store publish0 d) x _ _ j)
    (jointNu62 nu) (jointNu_nonneg63 mu nu isKey h walletKeys_added)
    (jointNu_total63 mu nu isKey h walletKeys_added)
    (fun j => if keyCoord62 isKey j then 1/(2 : ℚ)^h else 1/(2 : ℚ)^256)
    (fun j => by split_ifs <;> assumption)
    (jointNu_atom63 mu nu isKey h walletKeys_added) bound nonneg (fun x u => by
      have count := inventory_two55 (keyCoord62 isKey) (actual x u) 28423472 k (Q2+1256)
        (1/(2 : ℚ)^256) (1/(2 : ℚ)^h) pu pk (inv.1 x u) (inv.2 x u)
      simpa only [bound,Nat.cast_add,Nat.cast_ofNat,mul_one,div_eq_mul_inv,one_mul] using count)
  unfold RoundBoundRemaining62
  simp only [hitCode_run62,bound,mul_assoc,Nat.cast_ofNat] at charge
  convert charge using 1
  unfold roundHitMass62 mean
  congr 1
  exact mul_assoc _ _ _

#print axioms roundBound63
end PTOP.AspisPrivacyCertificate62
