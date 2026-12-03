import ReservationPrefix

/-! Reservation dependence through the native call, including every exit. -/
noncomputable section
open Classical
namespace ManySpend2.Reservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open ManySpend2.HistoryInert
open PTOP.ComposeFactor33P AspisRR.Repaired PVSim.Round23.Provenance
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] treeCode semanticCode preludeCode prefixRun7 prefixMaterial4

theorem after4_store {C : Type} (a : Arith4 C) (d : AttemptData)
    (x : AspisRR.Public) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (s t : Store) (same : SameNonces s t)
    (rs : List (Bytes × State)) (p q : JointCall SRun) (hp : PrivEq p q) :
    SameAsks R4 (afterPrefix4 a (withStore d s) x helper padding enc mask (rs,p))
      (afterPrefix4 a (withStore d t) x helper padding enc mask (rs,q)) := by
  unfold afterPrefix4
  dsimp only
  rw [prefix_material_store d x rs helper padding enc mask s t same]
  split
  · exact .done ⟨hp,rfl,rfl,rfl⟩
  · exact suffix4 a _ _ x p q hp

theorem opening_store (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (s t : Store) (same : SameNonces s t)
    (rs : List (Bytes × State)) (p q : Result4) (hp : R4 p q) :
    openingMaterial6 (withStore d s) x rs helper padding enc mask p =
      openingMaterial6 (withStore d t) x rs helper padding enc mask q := by
  unfold openingMaterial6
  rw [prefix_material_store d x rs helper padding enc mask s t same,
    hp.2.1, hp.2.2.1, hp.2.2.2]

theorem after6_store {C : Type} (a : Arith5 C) (d : AttemptData)
    (x : AspisRR.Public) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (s t : Store) (same : SameNonces s t)
    (rs : List (Bytes × State)) (p q : Result4) (hp : R4 p q) :
    SameAsks R6 (afterPrefix6 a (withStore d s) x helper padding enc mask (rs,p))
      (afterPrefix6 a (withStore d t) x helper padding enc mask (rs,q)) := by
  unfold afterPrefix6
  dsimp only
  rw [opening_store d x helper padding enc mask s t same rs p q hp]
  split
  · exact .done ⟨hp,rfl⟩
  · refine sameAsks_bind (sameAsks_refl _) ?_
    rintro z _ rfl
    exact .done ⟨hp,rfl⟩

theorem after614_store {C D : Type} (d : AttemptData)
    (x : AspisRR.Public) (h : AspisRR.History) (helper : Semantic.Helper)
    (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D) (s t : Store) (same : SameNonces s t)
    (rs : List (Bytes × State)) (p q : Prelude.Result) (hp : PreludeState p q) :
    SameAsks R6 (afterPrelude614m (withStore d s) x h helper padding enc mask a4 a5 (rs,p))
      (afterPrelude614m (withStore d t) x h helper padding enc mask a4 a5 (rs,q)) := by
  unfold afterPrelude614m
  refine sameAsks_bind (sameAsks_record (after314_store d x h helper padding enc mask s t rs p q hp)) ?_
  rintro r r' ⟨hr,hj⟩
  dsimp only
  rw [hr]
  refine sameAsks_bind (sameAsks_record (after4_store a4 d x helper padding enc mask s t same _ _ _ hj)) ?_
  rintro v v' ⟨hv,h4⟩
  try dsimp only
  rw [hv]
  exact after6_store a5 d x helper padding enc mask s t same _ _ _ h4

def AttemptState (r t : AttemptResult21) : Prop := r.outcome = t.outcome ∧ SameNonces r.store t.store

theorem finish_store {C D : Type} (input : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (s t : Store) (same : SameNonces s t)
    (o p : Result6) (hop : R6 o p) :
    AttemptState (finishAttempt21 input (withStore d s) pad rs o)
      (finishAttempt21 input (withStore d t) pad rs p) := by
  have hp := prefix_state d input.publicInput rs input.helper pad
    (backbone21 input).encodeC2 (backbone21 input).maskSum s t same
  have ha := assemble_eq o p hop.1
  unfold AttemptState
  refine ⟨?_, hp.1.2⟩
  simp only [finishAttempt21]
  rw [hp.1.1.1]
  simp only [hop.1.2.1, hop.1.2.2.1, hop.1.2.2.2, hop.2, ha]
  have hvw := hp.2
  generalize (prefixRun7 (withStore d s) input.publicInput rs input.helper pad
    (backbone21 input).encodeC2 (backbone21 input).maskSum).2 = v at hvw ⊢
  generalize (prefixRun7 (withStore d t) input.publicInput rs input.helper pad
    (backbone21 input).encodeC2 (backbone21 input).maskSum).2 = w at hvw ⊢
  cases v <;> cases w <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
    reduceCtorEq] at hvw
  · rfl
  · cases (prefixRun7 (withStore d t) input.publicInput rs input.helper pad
      (backbone21 input).encodeC2 (backbone21 input).maskSum).1.outcome <;> simp only [hvw]

theorem attempt_store {C D : Type} (input : CallInputs21 C D) (k : Nat)
    (s t : Store) (same : SameNonces s t) :
    SameAsks AttemptState (attemptCode21 input k s) (attemptCode21 input k t) := by
  simp only [attemptCode21, preludeProgram14m]
  refine sameAsks_bind (sameAsks_record (prelude_store_state _ _ _ _ _ s t same)) ?_
  rintro ⟨rs,p⟩ ⟨rt,q⟩ ⟨hr,hp⟩
  dsimp only at hr hp ⊢
  subst rt
  have pad : selectPadding14m input.fallbackPadding (padding21 input) p =
      selectPadding14m input.fallbackPadding (padding21 input) q := by
    unfold selectPadding14m
    rw [hp.1.1]
  rw [pad]
  refine sameAsks_bind (sameAsks_record
    (after614_store ((backbone21 input).data k) _ _ _ _ _ _ _ _ s t same _ _ _ hp)) ?_
  rintro q q' ⟨hq,h6⟩
  rw [hq]
  exact .done (finish_store input ((backbone21 input).data k) _ _ s t same _ _ h6)

/-- Receipts expose index, chronological reads, and outcome, but not old store. -/
def receiptView (r : AttemptReceipt21) := (r.index,r.reads,r.result.outcome)
def CallState (r t : CallResult21) : Prop :=
  r.outcome = t.outcome ∧ r.attempts.map receiptView = t.attempts.map receiptView ∧ SameNonces r.store t.store

theorem call_store {C D : Type} (input : CallInputs21 C D) :
    ∀ n k s t, SameNonces s t → SameAsks CallState (callCode21 input n k s) (callCode21 input n k t) := by
  intro n
  induction n with
  | zero => intro k s t same; exact .done ⟨rfl,rfl,same⟩
  | succ n ih =>
    intro k s t same
    simp only [callCode21]
    refine sameAsks_bind (sameAsks_record (attempt_store input k s t same)) ?_
    rintro r r' ⟨hr,hp⟩
    rw [hp.1]
    cases ho : r'.2.outcome with
    | refused why =>
      refine sameAsks_bind (ih (k+1) _ _ hp.2) ?_
      intro tail tail' ht
      exact .done ⟨ht.1,by simp only [prependAttempt21, List.map_cons, receiptView, hr, hp.1, ht.2.1], ht.2.2⟩
    | terminal why =>
      exact .done ⟨by simp only [terminalCall21, hp.1],
        by simp only [terminalCall21, List.map_cons, List.map_nil, receiptView, hr, hp.1], hp.2⟩
    | published pub =>
      exact .done ⟨by simp only [terminalCall21, hp.1],
        by simp only [terminalCall21, List.map_cons, List.map_nil, receiptView, hr, hp.1], hp.2⟩

/-- ReservationOnlyByDuplicate for the whole native call at this pin.
Available entropy and all other inputs are held fixed; only nonce membership
of the threaded store matters. No evaluator or large code is reduced. -/
theorem reservation_only_duplicate {C D : Type} (input : CallInputs21 C D)
    (s t : Store) (same : SameNonces s t) :
    SameAsks CallState (honestCallGuarded21 input s) (honestCallGuarded21 input t) := by
  unfold honestCallGuarded21 honestCall21
  split
  · exact call_store input _ _ s t same
  · exact .done ⟨rfl,rfl,same⟩

#print axioms after4_store
#print axioms after6_store
#print axioms after614_store
#print axioms finish_store
#print axioms attempt_store
#print axioms call_store
#print axioms reservation_only_duplicate
end ManySpend2.Reservation
