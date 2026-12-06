import NativeReservationProvenance
import ReservationLocalCall

/-! Every native attempt and retry retains its input nonce store plus only
owned nonce coordinates. This is provenance, not equality with a simulated
store, and does not reconstruct erased terminal indices from observations. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.NativeProvenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] preludeCode preludeProgram14m afterPrelude614m finishAttempt21

def OwnedExtension (keys : State → Prop) (s t : Store) : Prop :=
  ∃ extra, t = s ++ extra ∧ ∀ e ∈ extra, keys e.2

theorem extension_refl (keys : State → Prop) (s : Store) : OwnedExtension keys s s :=
  ⟨[],by simp,by simp⟩

theorem extension_trans (keys : State → Prop) {s t u : Store}
    (h : OwnedExtension keys s t) (g : OwnedExtension keys t u) : OwnedExtension keys s u := by
  obtain ⟨xs,hxs,kxs⟩ := h
  obtain ⟨ys,hys,kys⟩ := g
  refine ⟨xs ++ ys,by rw [hys,hxs,List.append_assoc],?_⟩
  intro e he
  rcases List.mem_append.mp he with hx | hy
  · exact kxs e hx
  · exact kys e hy

theorem prelude_extension (keys : State → Prop) (statement : Statement)
    (w : PVSim.Prelude.Witness) (coins : Coins) (H : Hash) (enc : Encoder)
    (available : Fin 16 → Bool) (s : Store) (key : keys coins.1) :
    OwnedExtension keys s (prelude statement w coins H enc available s).store := by
  rcases prelude_store statement w coins H enc available s with h | ⟨digest,h⟩
  · rw [h]; exact extension_refl keys s
  · refine ⟨[(digest,coins.1)],h,?_⟩
    intro e he
    have heq := List.mem_singleton.mp he
    subst e
    exact key

/-- Reconstructing a prefix from received answers cannot add an unowned key. -/
theorem prefix_extension (keys : State → Prop) (d : AttemptData) (x : AspisRR.Public)
    (rs : List (Bytes × State)) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (key : keys d.coins.1) :
    OwnedExtension keys d.store (prefixRun7 d x rs helper padding enc mask).1.store := by
  change OwnedExtension keys d.store
    (eval (received rs) (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.store
  rw [preludeCode_eval]
  exact prelude_extension keys _ _ _ _ _ _ _ key

theorem finish_extension (keys : State → Prop) {C D : Type} (s : CallInputs21 C D)
    (d : AttemptData) (padding : Semantic.Padding) (rs : List (Bytes × State))
    (o : Result6) (key : keys d.coins.1) :
    OwnedExtension keys d.store (finishAttempt21 s d padding rs o).store := by
  unfold finishAttempt21
  exact prefix_extension keys d s.publicInput rs s.helper padding
    (backbone21 s).encodeC2 (backbone21 s).maskSum key

theorem attempt_extension (keys : State → Prop) {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (k : Nat) (store : Store) (key : keys ((backbone21 s).data k).coins.1) :
    OwnedExtension keys store (eval H (attemptCode21 s k store)).2.store := by
  simp only [attemptCode21,eval_bind,record_eval,eval]
  exact finish_extension keys s _ _ _ _ key

/-- Symbolic induction over the retry counter; no concrete call is reduced. -/
theorem call_extension (keys : State → Prop) {C D : Type} (s : CallInputs21 C D) (H : Hash) :
    ∀ n k store, (∀ a, k ≤ a → a < k+n → keys ((backbone21 s).data a).coins.1) →
      OwnedExtension keys store (callAnswers21 H s n k store).2.store := by
  intro n
  induction n with
  | zero => intros; exact extension_refl _ _
  | succ n ih =>
    intro k store key
    have first := attempt_extension keys s H k store (key k (le_refl _) (by omega))
    have tail := ih (k+1) (attemptAnswers21 H s k store).2.store
      (by intro a ha hb; exact key a (by omega) (by omega))
    simp only [callAnswers21]
    split
    · exact extension_trans keys first tail
    · exact first

end ManySpend.NativeProvenance
end
#print axioms ManySpend.NativeProvenance.prelude_extension
#print axioms ManySpend.NativeProvenance.prefix_extension
#print axioms ManySpend.NativeProvenance.finish_extension
#print axioms ManySpend.NativeProvenance.attempt_extension
#print axioms ManySpend.NativeProvenance.call_extension
