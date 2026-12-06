import AspisPrivacyCertificate63_69gr
import AspisPrivacyCertificate63_69gs
import AspisPrivacyCertificate63_69gh
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- Pure optional classification transport, retaining the outer existence. -/
theorem option_bind_of_map69 {A B R : Type} (a : Option A) (b : Option B)
    (f : A → Option R) (g : B → Option R) (map_added : a.map f = b.map g) :
    a.bind f = b.bind g := by
  cases a <;> cases b <;> simp_all

/-- Every source whole classifier agrees at the SAME physical index on
Good same-class overlapping endpoints. All label, kind and first-touch
relations are discharged; this does not assert hidden-operand exposure. -/
theorem source_classifier_same_class69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (i : Fin 28423216) :
    wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val
      (sourceShared35 (withCoins50 s0 (jointCoins62 u)) store)
      (observationTree29 (enc38 (withCoins50 s0 (jointCoins62 u)) store) id (cut38 store)
        28423216 (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store))
      (fun _ => x (anchor57 s0 store)) (fun t => u (.inl t)) i =
    wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val
      (sourceShared35 (withCoins50 s0 (jointCoins62 v)) store)
      (observationTree29 (enc38 (withCoins50 s0 (jointCoins62 v)) store) id (cut38 store)
        28423216 (honestCallGuarded21 (withCoins50 s0 (jointCoins62 v)) store))
      (fun _ => x (anchor57 s0 store)) (fun t => v (.inl t)) i := by
  have labels_added := native_history_labels69 s0 store publish0 x u v guard_added precheck_added
    c2width_added left_good_added right_good_added class_added overlap_added
  have left_kinds_added :
      (nativeHistory68 s0 store x u).map (fun a => wholeKind35 (kindOf35 s0.publicInput.pubBytes.length a.1.2)) =
      (nativeHistory68 s0 store x u).map (fun a => siteWhole69 (callSite36s a.1.1).2) := by
    apply List.map_congr_left
    intro a member_added
    exact native_whole_kind69 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added a member_added
  have right_kinds_added :
      (nativeHistory68 s0 store x v).map (fun a => wholeKind35 (kindOf35 s0.publicInput.pubBytes.length a.1.2)) =
      (nativeHistory68 s0 store x v).map (fun a => siteWhole69 (callSite36s a.1.1).2) := by
    apply List.map_congr_left
    intro a member_added
    exact native_whole_kind69 (withCoins50 s0 (jointCoins62 v)) store (cut38 store)
      (fun t => v (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added a member_added
  have site_kinds_added := congrArg (fun es : List Occurrence33 => es.map (fun l => siteWhole69 (callSite36s l).2)) labels_added
  simp only [List.map_map,Function.comp_def] at site_kinds_added
  have kinds_added := left_kinds_added.trans (site_kinds_added.trans right_kinds_added.symm)
  have at_added := congrArg (fun es => es[i.val]?) kinds_added
  simp only [List.getElem?_map] at at_added
  have indexed_added := option_bind_of_map69 _ _ _ _ at_added
  rw [source_classifier_native69 s0 store publish0 x u i,source_classifier_native69 s0 store publish0 x v i]
  have consumed_added := native_consumed_same_class69 s0 store publish0 x u v guard_added precheck_added
    c2width_added left_good_added right_good_added class_added overlap_added i.val
  by_cases hit_added : tapeConsumed64 s0 store publish0 x u i.val
  · rw [if_pos hit_added,if_pos (consumed_added.mp hit_added)]
    exact indexed_added
  · rw [if_neg hit_added,if_neg (fun h => hit_added (consumed_added.mpr h))]
#print axioms option_bind_of_map69
#print axioms source_classifier_same_class69
end PTOP.AspisPrivacyCertificate62
