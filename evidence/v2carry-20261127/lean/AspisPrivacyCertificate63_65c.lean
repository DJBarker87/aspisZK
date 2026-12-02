import AspisPrivacyCertificate63_65b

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

def roundHitMassGood65 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D)
    (store : Store) (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (nu : CoinCoord50 → State → ℚ) : ℚ :=
  mean (fun x : ↥(AD57 s0 store) → State => ∑ u : J57 → State,
    if Good65 s0 store publish0 Dc x u ∧
      AspisRR.Round147.Hit (fun b => b = s0.publicInput.pubBytes)
        (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) (outputReads62 (Pi := Pi))) (sharedHash62 s0 store x)
        (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
        (post62 s0 store d x (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2)
    then pw (jointNu62 nu) u else 0)

/-- On the conditioned support, the entire complement of G is the old
charged event. No collision event is enlarged and no mass is dropped. -/
theorem good_complement65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (distinct_added : Dc (jointCoins62 u)) :
    ¬Good65 s0 store publish0 Dc x u ↔ ChargedCollision65 s0 store publish0 x u := by
  simp only [Good65,distinct_added,and_true,not_not]

/-- Pure indicator transport avoids reducing the concrete execution. -/
theorem indicator_congr65 (p q : Prop) [Decidable p] [Decidable q]
    (same_added : p ↔ q) (a : ℚ) :
    (if p then a else 0) = (if q then a else 0) := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (same_added.mp hp)]
  · rw [if_neg hp,if_neg (fun hq => hp (same_added.mpr hq))]

/-- Same numerical Hit expression, restricted to G. ADDED named premises
are the three Good construction obligations and the existing law/counts. -/
theorem roundBoundGood65 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (h k : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k)
    (stable_good_added : StableGood65 s0 store publish0 Dc actual ext)
    (selected_cover_good_added : SelectedCoverGood65 s0 store publish0 Dc actual)
    (address_only_good_added : AddressOnlyGood65 s0 store publish0 Dc
      (selectedCoins63 actual) (selectedSlots63 actual)) :
    roundHitMassGood65 s0 store publish0 Dc (rawObserver62 s0 store publish0 d) nu ≤
      (156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h) := by
  let act := fun x u => ext x (classMap62 s0 store x u) u
  have inv := inventory63 s0 store act isKey k nonkey_count_added key_count_added
  have pu : (0 : ℚ) ≤ 1/(2 : ℚ)^256 := by positivity
  have pk : (0 : ℚ) ≤ 1/(2 : ℚ)^h := by positivity
  let bound : ℚ := ((Q2 : ℚ)+1256)*((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h)
  have nonneg : 0 ≤ bound := by dsimp [bound]; positivity
  have charge := fresh_hit_good65 (Good65 s0 store publish0 Dc) (classMap62 s0 store) 156044361
    (classMap_count62 s0 store) actual ext stable_good_added.1 stable_good_added.2
    (selectedCoins63 actual) (selectedSlots63 actual)
    (fun _ u => jointCoins62 u) (fun _ u => tapeOf58 u)
    (sameRest63 s0 store actual) (fun b => b = s0.publicInput.pubBytes)
    (sharedHash62 s0 store) (hitCode62 s0 store publish0)
    (by intro x u v hu hv hg rest
        simpa only [hitCode_run62] using (address_only_good_added.1 x u v hu hv hg rest).1)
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
            apply selected_cover_good_added x u hu a hs hc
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
      simpa only [act,bound,Nat.cast_add,Nat.cast_ofNat,mul_one,div_eq_mul_inv,one_mul] using count)
  simp only [hitCode_run62,bound,mul_assoc,Nat.cast_ofNat] at charge
  convert charge using 1
  unfold roundHitMassGood65
  apply congrArg mean
  funext x
  apply Finset.sum_congr rfl
  intro u _
  apply indicator_congr65
  rfl
  all_goals exact mul_assoc _ _ _

#print axioms good_complement65
#print axioms roundBoundGood65
end PTOP.AspisPrivacyCertificate62
