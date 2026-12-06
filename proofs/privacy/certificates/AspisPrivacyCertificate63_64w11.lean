import AspisPrivacyCertificate63_64w9
import AspisPrivacyCertificate63_64w10
import AspisPrivacyCertificate63_64x

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- One common position tape: positions 8/9 are discarded by the base call.
Position 10 is outside the base call but retained for the changed-seed test. -/
def collisionTape64 : J57 → State
  | .inr cn => collisionCoins64 cn
  | .inl t => if t.val = 2 ∨ t.val = 7 then word36s 5 else
      if t.val = 8 then firstAcceptBlock64 else rejectBlock64

def collisionLog64 (x : AspisRR.Public) (v : Fin 256) : List (Bytes × State) :=
  let a : Fin 7 → Bytes := fun i => (collisionFrame64 x v i).address
  [(a 0,word36s 7),(a 1,rejectBlock64),(a 2,word36s 5),(a 3,rejectBlock64),(a 4,rejectBlock64),
   (a 0,word36s 7),(a 5,rejectBlock64),(a 6,word36s 5),(a 3,rejectBlock64),(a 4,rejectBlock64)]

/-- Literal native answer values at every chronological position, including
both cached expansion rereads. ADDED hypotheses remain input admission and
availability; there is no new oracle-value premise. -/
theorem native_collision_explicit_log64 {C D : Type} (s0 : CallInputs21 C D)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    (eval (collisionHash64 s0.publicInput) (honestCallGuarded21 (withCoins50 s0 collisionCoins64) [])).1 =
      collisionLog64 s0.publicInput s0.variant := by
  rw [native_collision_log64 s0 precheck_added available0_added available1_added]
  have guard : sourcePublicCheck s0.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  have vals := collisionHash_values64 s0.publicInput s0.variant guard
  have pv : answer (collisionHash64 s0.publicInput) (.statement s0.publicInput.pubBytes) = word36s 7 := vals.1
  have bv : ∀ n, answer (collisionHash64 s0.publicInput)
      (.precommit s0.publicInput.pubBytes s0.variant (word36s 7) n) = rejectBlock64 := vals.2.1
  have m0 : answer (collisionHash64 s0.publicInput) (collisionMaskFrame64 (word36s 1)) = word36s 5 := vals.2.2.1
  have m1 : answer (collisionHash64 s0.publicInput) (collisionMaskFrame64 (word36s 2)) = word36s 5 := vals.2.2.2.1
  have ex : ∀ sd i, answer (collisionHash64 s0.publicInput) (.expand false sd i) = rejectBlock64 := vals.2.2.2.2
  simp only [reads,List.map_append,collisionFrames64,List.map_cons,List.map_nil,pv,bv,m0,m1,ex]
  rfl

#print axioms native_collision_explicit_log64
end PTOP.AspisPrivacyCertificate62
