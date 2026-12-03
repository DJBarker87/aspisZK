import ReservationState

/-! Store-insensitive reconstruction from the same received answers. -/
noncomputable section
open Classical
namespace ManySpend2.Reservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open ManySpend2.HistoryInert
open PTOP.ComposeFactor33P
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] treeCode semanticCode preludeCode

abbrev withStore (d : AttemptData) (s : Store) : AttemptData := {d with store := s}

def PrefixState (p q : Prelude.Result × Option Semantic.Run) : Prop :=
  PreludeState p.1 q.1 ∧ p.2.map Semantic.Run.outcome = q.2.map Semantic.Run.outcome

theorem prefix_state (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (s t : Store) (same : SameNonces s t) :
    PrefixState (prefixRun7 (withStore d s) x rs helper padding enc mask)
      (prefixRun7 (withStore d t) x rs helper padding enc mask) := by
  have hp := (sameAsks_eval
    (prelude_store_state ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available s t same)
    (received rs)).2
  unfold prefixRun7 PrefixState
  dsimp only [withStore]
  refine ⟨hp,?_⟩
  rw [hp.1.1, hp.1.2]
  split
  · rfl
  · rename_i r hr
    apply congrArg some
    exact (sameAsks_eval (semantic_store_state x (nonceId d.coins.1) d.coins
      _ _ hp.2 r _ _ helper (Semantic.applyPadding padding) enc mask) (received rs)).2.2.2.1

/-- Material4 reads only the prelude outcome and semantic outcome. -/
theorem material_from_run (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) :
    prefixMaterial4 d x rs helper padding enc mask =
      match (prefixRun7 d x rs helper padding enc mask).1.outcome,
        (prefixRun7 d x rs helper padding enc mask).2.map Semantic.Run.outcome with
      | .Accepted r, some (.success sem) => some (restrictMaterial4 ⟨x,d.variant,d.witness,r,sem⟩)
      | _,_ => none := by
  unfold prefixMaterial4 prefixRun7
  dsimp only
  split
  · simp_all only [Option.map_none]
  · simp_all only [Option.map_some]
    split <;> simp_all only

theorem prefix_material_store (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (s t : Store) (same : SameNonces s t) :
    prefixMaterial4 (withStore d s) x rs helper padding enc mask =
      prefixMaterial4 (withStore d t) x rs helper padding enc mask := by
  have hp := prefix_state d x rs helper padding enc mask s t same
  rw [material_from_run, material_from_run, hp.1.1.1, hp.2]

/-- The private consumer record erases the reservation store. -/
theorem semantic_call_private (x : AspisRR.Public) (h : AspisRR.History)
    (H : Hash) (n : Nat) (r t : Semantic.Run) (hr : SemanticState r t) :
    PrivEq (call3 x h H n r) (call3 x h H n t) := by
  unfold PrivEq call3 PVSim.ConsumerBridge.toCall PVSim.ConsumerBridge.projected
  simp only [hr.1, hr.2.1]

theorem after314_store (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (s t : Store) (rs : List (Bytes × State))
    (p q : Prelude.Result) (hp : PreludeState p q) :
    SameAsks PrivEq (afterPrelude314m (withStore d s) x h helper padding enc mask (rs,p))
      (afterPrelude314m (withStore d t) x h helper padding enc mask (rs,q)) := by
  unfold afterPrelude314m
  dsimp only [withStore]
  rw [hp.1.1, hp.1.2]
  split
  · exact .done rfl
  · refine sameAsks_bind (sameAsks_refl _) ?_
    rintro tree _ rfl
    refine sameAsks_bind (semantic_store_state x _ _ _ _ hp.2 _ _ _ _ _ _ _) ?_
    intro v w hvw
    exact .done (semantic_call_private x h _ _ v w hvw)

#print axioms prefix_state
#print axioms material_from_run
#print axioms prefix_material_store
#print axioms after314_store
end ManySpend2.Reservation
