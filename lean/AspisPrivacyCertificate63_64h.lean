import AspisPrivacyCertificate63_64g
import AspisPrivacyCertificate63_64e
import AspisPrivacyCertificate63t6f

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 extendedCode62 toCode58 sim62

/-- Pure bridge from the direct interpreter to the lowered fresh interpreter.
ADDED direct_added names only the equality being transported. -/
theorem memo_fresh_of_direct_eq64 {O : Type} (S : Bytes → Prop) (H : Hash)
    (U V : Nat → State) (p : AspisRR.Round146.Code Bytes State O)
    (direct_added : AspisRR.Round146.run false S H (fun _ => none) U p (fun _ => none) 0 =
      AspisRR.Round146.run false S H (fun _ => none) V p (fun _ => none) 0) :
    AspisRR.Round147.run S H U p = AspisRR.Round147.run S H V p := by
  unfold AspisRR.Round147.run
  rw [AspisRR.Round146.direct_fresh,AspisRR.Round146.direct_fresh]
  exact direct_added

/-- The actual simulator depends on its coins and consumed tape positions only.
Both named antecedents are ADDED local equality inputs, not protocol rows. -/
theorem sim_consumed_congr64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (coins_added : jointCoins62 u = jointCoins62 v)
    (consumed_added : ∀ i, tapeConsumed64 s0 store publish0 x u i → tapeOf58 v i = tapeOf58 u i) :
    sim62 s0 store publish0 (sharedHash62 s0 store x) u =
      sim62 s0 store publish0 (sharedHash62 s0 store x) v := by
  have eq := memo_consumed_congr64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
    (tapeOf58 u) (tapeOf58 v) (erase33 (extendedCode62 (withCoins50 s0 (jointCoins62 u)) store publish0))
    (fun _ => none) 0 (by
      intro i hi
      have consumed : tapeConsumed64 s0 store publish0 x u i := by
        simpa only [tapeConsumed64,hitCode_def63] using hi
      simpa only [Nat.zero_add] using consumed_added i consumed)
  rw [sim_code63,sim_code63, ← coins_added]
  exact memo_fresh_of_direct_eq64 _ _ _ _ _ eq

/-- Replace only discarded tape positions. Coins and every actually consumed
position retain their original values. -/
def eraseUnused64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (replacement : State) : J57 → State
  | .inl i => if tapeConsumed64 s0 store publish0 x u i.val then u (.inl i) else replacement
  | .inr c => u (.inr c)

/-- Full simulator equality after replacement, including cache log and output. -/
theorem sim_eraseUnused64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (replacement : State) :
    sim62 s0 store publish0 (sharedHash62 s0 store x) (eraseUnused64 s0 store publish0 x u replacement) =
      sim62 s0 store publish0 (sharedHash62 s0 store x) u := by
  symm
  apply sim_consumed_congr64 s0 store publish0 x u _
  · rfl
  · intro i consumed
    by_cases hi : i < 28427056
    · simp only [tapeOf58,dif_pos hi,eraseUnused64,if_pos consumed]
    · simp only [tapeOf58,dif_neg hi]

#print axioms memo_fresh_of_direct_eq64
#print axioms sim_consumed_congr64
#print axioms sim_eraseUnused64
end PTOP.AspisPrivacyCertificate62
