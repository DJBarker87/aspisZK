import AspisPrivacyCertificate63_69ez
import AspisPrivacyCertificate63_69fa

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35 attempt33

/-- All native retry offsets and prelude labels are supplied internally
from three scalar suffix counts at paired reached attempts. ADDED counts_added
is the remaining local control obligation, not an adopted stability row. -/
theorem native_history_labels_of_counts69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (counts_added : ∀ (k : Nat) (st st' : Store),
      Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k st →
      Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 8 0 store k st' →
      afterCounts69 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k st =
        afterCounts69 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) k st') :
    (nativeHistory68 s0 store x u).map (fun e => e.1.1) =
      (nativeHistory68 s0 store x v).map (fun e => e.1.1) := by
  apply native_history_labels_of_after69 s0 store publish0 x u v guard_added precheck_added
    c2width_added left_good_added right_good_added class_added overlap_added
  intro k st st' before after before' after' left_reached_added right_reached_added
    left_segment_added right_segment_added offset_added
  exact after_labels_of_counts69 _ _ _ _ k st st'
    (counts_added k st st' left_reached_added right_reached_added)

#print axioms native_history_labels_of_counts69
end PTOP.AspisPrivacyCertificate62
