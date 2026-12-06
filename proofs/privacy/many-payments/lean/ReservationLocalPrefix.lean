import ReservationLocalState
import ReservationPrefix

/-! Native prefix reconstruction under agreement only on selected keys. -/
noncomputable section
open Classical
namespace ManySpend.LocalReservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open ManySpend2.HistoryInert ManySpend2.Reservation
open PTOP.ComposeFactor33P
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] treeCode semanticCode preludeCode

variable (keys : State → Prop)

def PrefixState (p q : Prelude.Result × Option Semantic.Run) : Prop :=
  PreludeState keys p.1 q.1 ∧ p.2.map Semantic.Run.outcome = q.2.map Semantic.Run.outcome

theorem prefix_state (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (s t : Store) (same : SameAt keys s t) (key : keys d.coins.1) :
    PrefixState keys (prefixRun7 (withStore d s) x rs helper padding enc mask)
      (prefixRun7 (withStore d t) x rs helper padding enc mask) := by
  have hp := (sameAsks_eval
    (prelude_store_state keys ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available s t same key)
    (received rs)).2
  unfold prefixRun7 PrefixState
  dsimp only [withStore]
  refine ⟨hp,?_⟩
  rw [hp.1.1, hp.1.2]
  split
  · rfl
  · rename_i r hr
    apply congrArg some
    exact (sameAsks_eval (semantic_store_state keys x (nonceId d.coins.1) d.coins
      _ _ hp.2 r _ _ helper (Semantic.applyPadding padding) enc mask) (received rs)).2.2.2.1

theorem prefix_material_store (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (s t : Store) (same : SameAt keys s t) (key : keys d.coins.1) :
    prefixMaterial4 (withStore d s) x rs helper padding enc mask =
      prefixMaterial4 (withStore d t) x rs helper padding enc mask := by
  have hp := prefix_state keys d x rs helper padding enc mask s t same key
  rw [material_from_run, material_from_run, hp.1.1.1, hp.2]

/-- The private consumer record erases the reservation store. -/
theorem semantic_call_private (x : AspisRR.Public) (h : AspisRR.History)
    (H : Hash) (n : Nat) (r t : Semantic.Run) (hr : SemanticState keys r t) :
    PrivEq (call3 x h H n r) (call3 x h H n t) := by
  unfold PrivEq call3 PVSim.ConsumerBridge.toCall PVSim.ConsumerBridge.projected
  simp only [hr.1, hr.2.1]

theorem after314_store (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (s t : Store) (rs : List (Bytes × State))
    (p q : Prelude.Result) (hp : PreludeState keys p q) :
    SameAsks PrivEq (afterPrelude314m (withStore d s) x h helper padding enc mask (rs,p))
      (afterPrelude314m (withStore d t) x h helper padding enc mask (rs,q)) := by
  unfold afterPrelude314m
  dsimp only [withStore]
  rw [hp.1.1, hp.1.2]
  split
  · exact .done rfl
  · refine sameAsks_bind (sameAsks_refl _) ?_
    rintro tree _ rfl
    refine sameAsks_bind (semantic_store_state keys x _ _ _ _ hp.2 _ _ _ _ _ _ _) ?_
    intro v w hvw
    exact .done (semantic_call_private keys x h _ _ v w hvw)

#print axioms prefix_state
#print axioms prefix_material_store
#print axioms after314_store
end ManySpend.LocalReservation
