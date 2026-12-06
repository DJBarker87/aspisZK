import AspisPrivacyCertificate63_68ag
import AspisPrivacyCertificate63_68ab

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Four-byte tape words have rank below the source circle subfield cut. -/
theorem rank_index_small68 (n : Nat) : Semantic.rank (indexState66 n) < 2147483647^2 := by
  norm_num [Semantic.rank,indexState66,List.range_succ]
  omega

theorem rank_zero_small68 : Semantic.rank zero < 2147483647^2 := by
  norm_num [Semantic.rank,zero,List.range_succ]

/-- Both upper limbs vanish on the low-rank words used by this fixture. -/
theorem circle_try_low68 (b : State) (low_added : Semantic.rank b < 2147483647^2) :
    circleTry4 (Semantic.sample b) = none := by
  have h2_added : Semantic.sample b 2 = 0 := by
    apply Fin.ext
    change (Semantic.rank b / 2147483647^2) % 2147483647 = 0
    rw [Nat.div_eq_of_lt low_added]
  have h3_added : Semantic.sample b 3 = 0 := by
    apply Fin.ext
    have bound_added : Semantic.rank b < 2147483647^3 := Nat.lt_trans low_added (by norm_num)
    change (Semantic.rank b / 2147483647^3) % 2147483647 = 0
    rw [Nat.div_eq_of_lt bound_added]
  unfold circleTry4
  split <;> simp [h2_added,h3_added]

def plainHash68 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (coins : PC50) : Hash :=
  sourceHash35 (withCoins50 s0 coins) store (cut38 store)
    (fun i => indexState66 i.val) (fun _ => zero)

theorem plainHash_rank68 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (coins : PC50) (a : Bytes) :
    Semantic.rank (plainHash68 s0 store coins a) < 2147483647^2 := by
  unfold plainHash68 sourceHash35
  exact firstTouchHash_pred67 _ _ _ _ _ _ _ (fun b => Semantic.rank b < 2147483647^2)
    (fun i => rank_index_small68 i.val) (fun _ => rank_zero_small68) rank_zero_small68 _

theorem plainHash_safe68 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (coins : PC50) (a : Bytes) :
    SafeBlock67 (plainHash68 s0 store coins a) := by
  unfold plainHash68 sourceHash35
  exact firstTouchHash_pred67 _ _ _ _ _ _ _ SafeBlock67
    (fun i => safe_indexState67 i) (fun _ => safe_zero67) safe_zero67 _

theorem plainHash_circle68 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (coins : PC50)
    (a : Bytes) (second : Bool) :
    circleSample4 second (plainHash68 s0 store coins a) =
      (circleTry4 (fallbackParameter4 second)).getD (qone4,Semantic.zero) := by
  simp only [circleSample4,circle_try_low68 _ (plainHash_rank68 s0 store coins a),Option.getD_none]

#print axioms rank_index_small68
#print axioms rank_zero_small68
#print axioms circle_try_low68
#print axioms plainHash_rank68
#print axioms plainHash_safe68
#print axioms plainHash_circle68
end PTOP.AspisPrivacyCertificate62
