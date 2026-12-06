import HitPerTableCore
import AspisPrivacyCertificate63_69ma

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate39P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55bP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] Finset.sum

/-- The native Round147 bound at each fixed table; no mean over tables. -/
theorem roundBoundCellAt {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (h k : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k)
    (interface_added : HitInterface68 s0 store publish0 Dc actual ext) :
    ∀ x, (∑ u : J57 → State,
      if Good65 s0 store publish0 Dc x u ∧
        AspisRR.Round147.Hit (fun b => b = s0.publicInput.pubBytes)
          (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62)
          (sharedHash62 s0 store x)
          (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
          (post62 s0 store (rawObserver62 s0 store publish0 d) x
            (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2)
      then pw (jointNu62 nu) u else 0) ≤
      (156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h) := by
  intro fixedTable
  let act := fun x u => ext x (classMap62 s0 store x u) u
  have inv := inventory63 s0 store act isKey k nonkey_count_added key_count_added
  have pu : (0 : ℚ) ≤ 1/(2 : ℚ)^256 := by positivity
  have pk : (0 : ℚ) ≤ 1/(2 : ℚ)^h := by positivity
  let bound : ℚ := ((Q2 : ℚ)+1256)*((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h)
  have nonneg : 0 ≤ bound := by dsimp [bound]; positivity
  have charge := fresh_hit_cell_at (Good65 s0 store publish0 Dc) (classMap62 s0 store) 156044361
    (classMap_count62 s0 store) actual ext interface_added.stable_added.1 interface_added.stable_added.2
    (fun _ u => jointCoins62 u) (fun _ u => tapeOf58 u)
    (fun b => b = s0.publicInput.pubBytes)
    (sharedHash62 s0 store) (hitCode62 s0 store publish0)
    (by intro x u v hu hv hg cell_added
        simpa only [hitCode_run62] using interface_added.output_added x u v hu hv hg cell_added)
    (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) (outputReads62 (Pi := Pi)))
    (post62 s0 store (rawObserver62 s0 store publish0 d))
    (fun j a => windows57 s0.publicInput.pubBytes.length j a) (fun _ => Q2+1256)
    (by intro x u hu i hidden_added
        rw [hitCode_run62] at hidden_added
        exact cover_of_undetermined39 (Q := fun i => ∃ j ∈ actual x u,
          u j ∈ windows57 s0.publicInput.pubBytes.length j i)
          (fun b => b = s0.publicInput.pubBytes) (outputReads62 (Pi := Pi)) _ _
          (by
            intro a hs hc ho
            apply interface_added.cover_added x u hu a hs hc
            cases out : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 <;>
              simpa only [out] using ho) i hidden_added)
    (fun x u j => window_post_budget63 s0 store (rawObserver62 s0 store publish0 d) x _ _ j)
    (jointNu62 nu) (jointNu_nonneg63 mu nu isKey h walletKeys_added)
    (jointNu_total63 mu nu isKey h walletKeys_added)
    (fun j => if keyCoord62 isKey j then 1/(2 : ℚ)^h else 1/(2 : ℚ)^256)
    (fun j => by split_ifs <;> assumption)
    (jointNu_atom63 mu nu isKey h walletKeys_added) bound nonneg (fun x u => by
      have count := inventory_two55 (keyCoord62 isKey) (act x u) 28423472 k (Q2+1256)
        (1/(2 : ℚ)^256) (1/(2 : ℚ)^h) pu pk (inv.1 x u) (inv.2 x u)
      simpa only [act,bound,Nat.cast_add,Nat.cast_ofNat,mul_one,div_eq_mul_inv,one_mul] using count) fixedTable
  simp only [hitCode_run62,bound,mul_assoc,Nat.cast_ofNat] at charge
  convert charge using 1
  apply Finset.sum_congr rfl
  intro u _
  apply indicator_congr65
  rfl
  all_goals exact mul_assoc _ _ _

#print axioms good_complement65
#print axioms roundBoundCellAt
end PTOP.AspisPrivacyCertificate62
