import AspisPrivacyCertificate63_69gf
import AspisPrivacyCertificate63_68cf
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Complete native first-touch/cache-consumption synchronization from the
original Good/class/overlap facts. No label, cache, answer or tape-equality
premise remains. This does not assert selected-producer invariance. -/
theorem native_cache_same_class69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    logConsumed66 (fun a => a = s0.publicInput.pubBytes) (fun _ => none)
        (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 =
      logConsumed66 (fun a => a = s0.publicInput.pubBytes) (fun _ => none)
        (sim62 s0 store publish0 (sharedHash62 s0 store x) v).1 := by
  exact native_label_cache68 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added (native_history_labels69 s0 store publish0 x u v guard_added precheck_added
      c2width_added left_good_added right_good_added class_added overlap_added)
#print axioms native_cache_same_class69
end PTOP.AspisPrivacyCertificate62
