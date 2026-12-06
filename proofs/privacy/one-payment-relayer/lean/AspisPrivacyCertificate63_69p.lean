import AspisPrivacyCertificate63_69o

noncomputable section
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] nativeG063 Finset.sum

/-- The exact native real probability minus the fixed baseline at ONE coin
point, averaging only the shared table and native tape. -/
def nativeGap69 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) (c : PC50) : ℚ :=
  (∑ x : ↥(AD57 s0 store) → State, uniform x *
    mass (uniform : (Fin 28423216 → State) → ℚ)
      (fun u => nativeG063 s0 store publish0 d (x,c,u) = true)) -
  ∑ x : ↥(AD57 s0 store) → State, uniform x * baseline (x,c)

/-- Fully explicit table/coin/tape specialization of massK51. -/
theorem native_mass_tables69 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) :
    mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu)
      (fun v => nativeG063 s0 store publish0 d v = true) =
      ∑ x : ↥(AD57 s0 store) → State, uniform x *
        ∑ c, mu c * mass (uniform : (Fin 28423216 → State) → ℚ)
          (fun u => nativeG063 s0 store publish0 d (x,c,u) = true) :=
  massK51 (A := ↥(AD57 s0 store)) (B := State) (C := PC50) (N := 28423216)
    mu (fun v => nativeG063 s0 store publish0 d v = true)

/-- Identifies the signed test for real-wallet deconditioning, for EVERY
coin weight, including the original and conditioned laws. The baseline is
unchanged. No boundedness or conditioned-bound premise is introduced. -/
theorem native_gap_identity69 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) :
    mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu)
      (fun v => nativeG063 s0 store publish0 d v = true) -
      (∑ pc : (↥(AD57 s0 store) → State) × PC50,
        (uniform pc.1 * mu pc.2) * baseline pc) =
      ∑ c, mu c * nativeGap69 s0 store publish0 d baseline c := by
  rw [native_mass_tables69 s0 store publish0 d mu]
  exact product_gap69 uniform mu
    (fun pc => mass (uniform : (Fin 28423216 → State) → ℚ)
      (fun u => nativeG063 s0 store publish0 d (pc.1,pc.2,u) = true)) baseline

#print axioms native_mass_tables69
#print axioms native_gap_identity69
end PTOP.AspisPrivacyCertificate62
