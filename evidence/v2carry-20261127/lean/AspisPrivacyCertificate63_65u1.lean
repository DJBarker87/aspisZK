import AspisPrivacyCertificate63_65u

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeCollision30P PTOP.ComposeMemo29P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pure coordinate core: off the exact charged collision event, a value
has at most one classified first-touch producer. The ADDED local inputs
are the event complement, two classified touches, and their value equality. -/
theorem producer_coordinate_unique65 {Addr O : Type} [Fintype Addr] {n : Nat}
    (S : Finset Addr) (t : Tree Addr State O n) (sigma : ↥S → State)
    (kind : (Fin n → State) → Fin n → Option WholeKind30) (u : Fin n → State)
    (safe_added : ¬AnswerCollision30 S t sigma kind u)
    (i j : Fin n) (a b : Addr) (ki kj : WholeKind30)
    (touch_i_added : firstTouches30 S t (fun _ => none) u sigma i = some a)
    (touch_j_added : firstTouches30 S t (fun _ => none) u sigma j = some b)
    (kind_i_added : kind u i = some ki) (kind_j_added : kind u j = some kj)
    (value_added : u i = u j) : i = j := by
  by_cases same_added : a = b
  · subst b
    exact touches_unique35 S t (fun _ => none) u sigma i j a touch_i_added touch_j_added
  · by_contra different_added
    rcases lt_or_gt_of_ne different_added with ordered_added | ordered_added
    · exact safe_added ⟨i,j,a,b,ki,kj,ordered_added,same_added,
        touch_i_added,touch_j_added,kind_i_added,kind_j_added,value_added⟩
    · exact safe_added ⟨j,i,b,a,kj,ki,ordered_added,Ne.symm same_added,
        touch_j_added,touch_i_added,kind_j_added,kind_i_added,value_added.symm⟩

/-- Native producer-coordinate uniqueness on G. No arbitrary-coin equality
or unclassified stream-answer exclusion is inferred. -/
theorem good_producer_coordinate_unique65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (good_added : Good65 s0 store publish0 Dc x u)
    (i j : Fin 28423216) (a b : ↥(AD57 s0 store)) (ki kj : WholeKind30)
    (touch_i_added : firstTouches30 (S57 s0 store)
      (gameTree62 s0 store publish0 (jointCoins62 u)) (fun _ => none)
      (fun t => u (.inl t)) (sharedContext (S57 s0 store) x) i = some a)
    (touch_j_added : firstTouches30 (S57 s0 store)
      (gameTree62 s0 store publish0 (jointCoins62 u)) (fun _ => none)
      (fun t => u (.inl t)) (sharedContext (S57 s0 store) x) j = some b)
    (kind_i_added : wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val
      (S57 s0 store) (gameTree62 s0 store publish0 (jointCoins62 u))
      (sharedContext (S57 s0 store) x) (fun t => u (.inl t)) i = some ki)
    (kind_j_added : wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val
      (S57 s0 store) (gameTree62 s0 store publish0 (jointCoins62 u))
      (sharedContext (S57 s0 store) x) (fun t => u (.inl t)) j = some kj)
    (value_added : u (.inl i) = u (.inl j)) : i = j := by
  exact producer_coordinate_unique65 _ _ _ _ _ good_added.1 i j a b ki kj
    touch_i_added touch_j_added kind_i_added kind_j_added value_added

#print axioms producer_coordinate_unique65
#print axioms good_producer_coordinate_unique65
end PTOP.AspisPrivacyCertificate62
