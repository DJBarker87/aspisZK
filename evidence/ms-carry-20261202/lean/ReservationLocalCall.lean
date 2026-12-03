import ReservationLocalPrefix
import ReservationCall

/-! Local reservation dependence through the native call, including every exit.
This strengthens the all-nonce ReservationCall transport to selected keys. -/
noncomputable section
open Classical
namespace ManySpend.LocalReservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open ManySpend2.HistoryInert ManySpend2.Reservation
open PTOP.ComposeFactor33P AspisRR.Repaired PVSim.Round23.Provenance
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] treeCode semanticCode preludeCode prefixRun7 prefixMaterial4

variable (keys : State → Prop)

theorem after4_store {C : Type} (a : Arith4 C) (d : AttemptData)
    (x : AspisRR.Public) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (s t : Store) (same : SameAt keys s t) (key : keys d.coins.1)
    (rs : List (Bytes × State)) (p q : JointCall SRun) (hp : PrivEq p q) :
    SameAsks R4 (afterPrefix4 a (withStore d s) x helper padding enc mask (rs,p))
      (afterPrefix4 a (withStore d t) x helper padding enc mask (rs,q)) := by
  unfold afterPrefix4
  dsimp only
  rw [prefix_material_store keys d x rs helper padding enc mask s t same key]
  split
  · exact .done ⟨hp,rfl,rfl,rfl⟩
  · exact suffix4 a _ _ x p q hp

theorem opening_store (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (s t : Store) (same : SameAt keys s t) (key : keys d.coins.1)
    (rs : List (Bytes × State)) (p q : Result4) (hp : R4 p q) :
    openingMaterial6 (withStore d s) x rs helper padding enc mask p =
      openingMaterial6 (withStore d t) x rs helper padding enc mask q := by
  unfold openingMaterial6
  rw [prefix_material_store keys d x rs helper padding enc mask s t same key,
    hp.2.1, hp.2.2.1, hp.2.2.2]

theorem after6_store {C : Type} (a : Arith5 C) (d : AttemptData)
    (x : AspisRR.Public) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (s t : Store) (same : SameAt keys s t) (key : keys d.coins.1)
    (rs : List (Bytes × State)) (p q : Result4) (hp : R4 p q) :
    SameAsks R6 (afterPrefix6 a (withStore d s) x helper padding enc mask (rs,p))
      (afterPrefix6 a (withStore d t) x helper padding enc mask (rs,q)) := by
  unfold afterPrefix6
  dsimp only
  rw [opening_store keys d x helper padding enc mask s t same key rs p q hp]
  split
  · exact .done ⟨hp,rfl⟩
  · refine sameAsks_bind (sameAsks_refl _) ?_
    rintro z _ rfl
    exact .done ⟨hp,rfl⟩

theorem after614_store {C D : Type} (d : AttemptData)
    (x : AspisRR.Public) (h : AspisRR.History) (helper : Semantic.Helper)
    (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D) (s t : Store) (same : SameAt keys s t) (key : keys d.coins.1)
    (rs : List (Bytes × State)) (p q : Prelude.Result) (hp : PreludeState keys p q) :
    SameAsks R6 (afterPrelude614m (withStore d s) x h helper padding enc mask a4 a5 (rs,p))
      (afterPrelude614m (withStore d t) x h helper padding enc mask a4 a5 (rs,q)) := by
  unfold afterPrelude614m
  refine sameAsks_bind (sameAsks_record (after314_store keys d x h helper padding enc mask s t rs p q hp)) ?_
  rintro r r' ⟨hr,hj⟩
  dsimp only
  rw [hr]
  refine sameAsks_bind (sameAsks_record (after4_store keys a4 d x helper padding enc mask s t same key _ _ _ hj)) ?_
  rintro v v' ⟨hv,h4⟩
  try dsimp only
  rw [hv]
  exact after6_store keys a5 d x helper padding enc mask s t same key _ _ _ h4

def AttemptState (r t : AttemptResult21) : Prop := r.outcome = t.outcome ∧ SameAt keys r.store t.store

theorem finish_store {C D : Type} (input : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (s t : Store) (same : SameAt keys s t) (key : keys d.coins.1)
    (o p : Result6) (hop : R6 o p) :
    AttemptState keys (finishAttempt21 input (withStore d s) pad rs o)
      (finishAttempt21 input (withStore d t) pad rs p) := by
  have hp := prefix_state keys d input.publicInput rs input.helper pad
    (backbone21 input).encodeC2 (backbone21 input).maskSum s t same key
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
    (s t : Store) (same : SameAt keys s t) (key : keys ((backbone21 input).data k).coins.1) :
    SameAsks (AttemptState keys) (attemptCode21 input k s) (attemptCode21 input k t) := by
  simp only [attemptCode21, preludeProgram14m]
  refine sameAsks_bind (sameAsks_record (prelude_store_state keys _ _ _ _ _ s t same key)) ?_
  rintro ⟨rs,p⟩ ⟨rt,q⟩ ⟨hr,hp⟩
  dsimp only at hr hp ⊢
  subst rt
  have pad : selectPadding14m input.fallbackPadding (padding21 input) p =
      selectPadding14m input.fallbackPadding (padding21 input) q := by
    unfold selectPadding14m
    rw [hp.1.1]
  rw [pad]
  refine sameAsks_bind (sameAsks_record
    (after614_store keys ((backbone21 input).data k) _ _ _ _ _ _ _ _ s t same key _ _ _ hp)) ?_
  rintro q q' ⟨hq,h6⟩
  rw [hq]
  exact .done (finish_store keys input ((backbone21 input).data k) _ _ s t same key _ _ h6)

def CallState (r t : CallResult21) : Prop :=
  r.outcome = t.outcome ∧ r.attempts.map receiptView = t.attempts.map receiptView ∧ SameAt keys r.store t.store

theorem call_store {C D : Type} (input : CallInputs21 C D) :
    ∀ n k s t, SameAt keys s t →
      (∀ a, k ≤ a → a < k+n → keys ((backbone21 input).data a).coins.1) →
      SameAsks (CallState keys) (callCode21 input n k s) (callCode21 input n k t) := by
  intro n
  induction n with
  | zero => intro k s t same hk; exact .done ⟨rfl,rfl,same⟩
  | succ n ih =>
    intro k s t same hk
    simp only [callCode21]
    refine sameAsks_bind (sameAsks_record (attempt_store keys input k s t same
      (hk k (le_refl _) (by omega)))) ?_
    rintro r r' ⟨hr,hp⟩
    rw [hp.1]
    cases ho : r'.2.outcome with
    | refused why =>
      refine sameAsks_bind (ih (k+1) _ _ hp.2 (by intro a ha hb; exact hk a (by omega) (by omega))) ?_
      intro tail tail' ht
      exact .done ⟨ht.1,by simp only [prependAttempt21, List.map_cons, receiptView, hr, hp.1, ht.2.1], ht.2.2⟩
    | terminal why =>
      exact .done ⟨by simp only [terminalCall21, hp.1],
        by simp only [terminalCall21, List.map_cons, List.map_nil, receiptView, hr, hp.1], hp.2⟩
    | published pub =>
      exact .done ⟨by simp only [terminalCall21, hp.1],
        by simp only [terminalCall21, List.map_cons, List.map_nil, receiptView, hr, hp.1], hp.2⟩

/-- All guarded-call retries, rejection paths, and chronological queries.
Only nonce coordinates of this call must agree in the two stores. -/
theorem reservation_only_selected {C D : Type} (input : CallInputs21 C D)
    (s t : Store) (same : SameAt keys s t)
    (key : ∀ a, a < PTOP.CallLawPivot.K → keys ((backbone21 input).data a).coins.1) :
    SameAsks (CallState keys) (honestCallGuarded21 input s) (honestCallGuarded21 input t) := by
  unfold honestCallGuarded21 honestCall21
  split
  · apply call_store keys input _ _ s t same
    intro a _ ha
    exact key a ha
  · exact .done ⟨rfl,rfl,same⟩

#print axioms after4_store
#print axioms after6_store
#print axioms after614_store
#print axioms finish_store
#print axioms attempt_store
#print axioms call_store
#print axioms reservation_only_selected
end ManySpend.LocalReservation
