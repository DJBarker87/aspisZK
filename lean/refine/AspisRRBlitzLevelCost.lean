import AspisRRBlitzLevelBlock
import AspisRRBlitzLevelBridge

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevel
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealKSBridge AspisRR.RealSimSplit
open AspisRR.RealKSBridge2 (simLive)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8PairedCommitment
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1.DecodedFirstReadUnionBound
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RoundKSC3 (routeWeightDec)
open AspisRR.RoundKSW4 (NodeDec)
open AspisCharge40 AspisRowStarts40
open AspisPerStep.RowStarts (capMax capMax_nonneg)
attribute [local instance] Classical.propDecidable

/-- Actual table evolution, charging only sim and iv origins. -/
def ownCost : Table Bytes State → List (CEntry Input Bytes State) → ℚ
  | _, [] => 0
  | T, .read g a v :: xs =>
      (if (g = .sim ∨ g = .iv) ∧ T a = none ∧ NodeDec a T ≠ none then charge40 a T else 0) +
        ownCost (put T a v) xs
  | T, .submitted _ _ :: xs => ownCost T xs

theorem ownCost_nonneg (T : Table Bytes State) (xs : List (CEntry Input Bytes State)) : 0 ≤ ownCost T xs := by
  induction xs generalizing T with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases x with
    | read g a v => exact add_nonneg (by split_ifs <;> first | exact charge40_nonneg _ _ | exact le_rfl) (ih _)
    | submitted pub v => exact ih T

theorem ownCost_append (T : Table Bytes State) (xs ys : List (CEntry Input Bytes State)) :
    ownCost T (xs ++ ys) = ownCost T xs + ownCost (applyTrace T (ctable xs)) ys := by
  induction xs generalizing T with
  | nil => simp [ownCost, ctable, applyTrace]
  | cons x xs ih =>
    cases x with
    | read g a v => simp [ownCost, ctable, applyTrace, ih, add_assoc]
    | submitted pub v => simp [ownCost, ctable, ih]

theorem simLive_append (xs ys : List (CEntry Input Bytes State)) : simLive (xs ++ ys) = simLive xs + simLive ys := by
  induction xs with
  | nil => simp [simLive]
  | cons x xs ih => cases x <;> simp [simLive, ih, Nat.add_assoc]

theorem ownCost_iv (T : Table Bytes State) (xs : List (Bytes × State)) :
    ownCost T (xs.map (fun x => CEntry.read .iv x.1 x.2)) =
      routeWeightDec NodeDec T (xs.map (fun x => (false,x))) := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih => simp [ownCost, routeWeightDec, ih]

theorem ownCost_ver (T : Table Bytes State) (xs : List (Bytes × State)) :
    ownCost T (xs.map (fun x => CEntry.read .verifier x.1 x.2)) = 0 := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih => simp [ownCost, ih]

theorem simLive_iv (xs : List (Bytes × State)) :
    simLive (xs.map (fun x => CEntry.read .iv x.1 x.2)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [simLive, ih]

theorem simLive_ver (xs : List (Bytes × State)) :
    simLive (xs.map (fun x => CEntry.read .verifier x.1 x.2)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [simLive, ih]

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-- Syntactic continuation substitution for the existing translator. -/
theorem coupleT_bind [DecidableEq Q] {R S : Type}
    (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S)
    (k : S → OracleState Q A → List Nat → CProg Publication Q A) :
    ∀ s h, coupleT k (T.bind f) s h =
      coupleT (fun r s' h' => coupleT k (f r) s' h') T s h := by
  induction T with
  | done r => intro s h; rfl
  | read o q next ih =>
    intro s h
    simp only [PTrace.bind, coupleT]
    split
    · exact ih _ _ _
    · congr 1; funext a; exact ih a _ _
  | mark e next ih => intro s h; simp only [PTrace.bind, coupleT, ih]
  | program owner patch next ih => intro s h; exact ih _ _

/-- Run decomposition at a block boundary, including the actual continuation state. -/
theorem coupled_bind_run [DecidableEq Q] {R S : Type}
    (verify : Publication → Program Q A Bool) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (s : OracleState Q A) (h : List Nat) :
    ∃ h', CProg.run verify H (coupleT stopK (T.bind f) s h) =
      CProg.run verify H (coupleT stopK T s h) ++
        CProg.run verify H (coupleT stopK (f (T.runFrom H s).result) (T.runFrom H s).final h') := by
  rw [coupleT_bind, coupleT_run verify H _ T s h []]
  refine ⟨(cjour (emitV verify H) (marked (T.runFrom H s).journal) h []).2.1, ?_⟩
  rw [coupleT_run verify H stopK T s h []]
  simp only [stopK, CProg.run, List.append_nil]

theorem subEvents_append (xs ys : List (Entry Public Request Publication Q A Ctx)) :
    subEvents (xs ++ ys) = subEvents xs + subEvents ys := by
  induction xs with
  | nil => simp [subEvents]
  | cons x xs ih => cases x <;> simp [subEvents, ih, Nat.add_assoc]

/-- A helper with no submission marks contributes no submitted event. -/
theorem NSub_events_zero [DecidableEq Q] {R : Type} (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (hn : NSub T) :
    ∀ s, subEvents (entries (T.runFrom H s).journal) = 0 := by
  induction T with
  | done r => intro s; rfl
  | read o q next ih =>
    intro s
    rw [runFrom_read_eq]
    simp only [entries_inl, entries_append, entries_hitList, List.nil_append, subEvents]
    exact ih _ (hn _) _
  | mark e next ih =>
    intro s
    simp only [PTrace.runFrom, entries_inl, subEvents, hn.1, Bool.false_eq_true, if_false, zero_add]
    exact ih hn.2 s
  | program owner patch next ih =>
    intro s
    simp only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append]
    exact ih hn _

end AspisRR.BlitzLevel
#check @AspisRR.BlitzLevel.coupled_bind_run
#print axioms AspisRR.BlitzLevel.coupled_bind_run
#check @AspisRR.BlitzLevel.NSub_events_zero
#print axioms AspisRR.BlitzLevel.NSub_events_zero
end
