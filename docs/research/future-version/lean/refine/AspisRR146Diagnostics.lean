import AspisRR146Embedding
import AspisRR145Evidence

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146.Diagnostics
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

def S (_ : Unit) : Prop := False
def pre : Program Unit Bool Bool := .ask () (fun b => .done b)
def memo : Code Unit Bool Bool := .ask .memo () (fun b => .done b)
def badOrder : Code Unit Bool Bool :=
  .ask .cache () (fun _ => .ask .memo () (fun b => .done b))

/-- The retained prefix is real, not an arbitrary inconsistent table.
MEMO must first read its own run, so this first touch is PreAny. -/
theorem memo_prefix_point (H : Unit → Bool) (u : Nat → Bool) :
    PreAny (Round139.cache (eval H pre).1) S H u memo ∧
    ¬Alias S H u memo ∧
    cached S H (Round139.cache (eval H pre).1) u memo = ([((),H ())],some (H ())) ∧
    fresh S H (Round139.cache (eval H pre).1) u memo = ([((),u 0)],some (u 0)) := by
  simp [PreAny,Alias,Core.PreAny,Core.Alias,Core.event,lower,memo,S,
    cached,fresh,Core.cached,Core.fresh,Core.run,pre,eval,Round139.cache,put]

/-- PreAny mass1, Alias mass0, interpreter-difference mass1/2. -/
theorem memo_prefix_masses :
    mean (fun H : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      score (fun v => PreAny (Round139.cache (eval H pre).1) S H
        (Round141.extend false v) memo) u)) = 1 ∧
    mean (fun H : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      score (fun v => Alias S H (Round141.extend false v) memo) u)) = 0 ∧
    mean (fun H : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      score (fun v => cached S H (Round139.cache (eval H pre).1)
        (Round141.extend false v) memo ≠ fresh S H (Round139.cache (eval H pre).1)
        (Round141.extend false v) memo) u)) = 1/2 := by
  refine ⟨?_,?_,?_⟩
  · simp [score,Core.score,(memo_prefix_point _ _).1,mean_const]
  · simp [score,Core.score,(memo_prefix_point _ _).2.1,mean_const]
  · have inner (H : Unit → Bool) : mean (fun u : Fin 1 → Bool =>
        score (fun v => cached S H (Round139.cache (eval H pre).1)
          (Round141.extend false v) memo ≠ fresh S H (Round139.cache (eval H pre).1)
          (Round141.extend false v) memo) u) = 1/2 := by
      simp only [(memo_prefix_point _ _).2.2.1,(memo_prefix_point _ _).2.2.2]
      rw [AspisGeneric.mean_vector_succ]
      simp only [Round141.extend,Fin.cons_zero,mean_const]
      cases H () <;> norm_num [score,Core.score,mean,Fintype.sum_bool]
    simp only [inner,mean_const]

/-- Prefix entries cannot rescue CACHE before MEMO's first touch. -/
theorem invalid_order (H : Unit → Bool) (u : Nat → Bool) :
    ¬Valid badOrder (fun _ => False) ∧
    cached S H (Round139.cache (eval H pre).1) u badOrder = ([],none) ∧
    fresh S H (Round139.cache (eval H pre).1) u badOrder = ([],none) := by
  simp [Valid,Core.Valid,lower,badOrder,cached,fresh,Core.cached,Core.fresh,Core.run]

theorem invalid_masses :
    mean (fun _ : Fin 2 → Bool => score (fun p => ¬Valid p (fun _ => False)) badOrder) = 1 ∧
    mean (fun H : Unit → Bool => mean (fun u : Fin 2 → Bool =>
      score (fun v => (cached S H (Round139.cache (eval H pre).1)
        (Round141.extend false v) badOrder).2 = none) u)) = 1 := by
  simp [score,Core.score,(invalid_order (fun _ => false) (fun _ => false)).1,
    (invalid_order _ _).2.1,mean_const]

def renewMemo : Code Unit Bool Bool :=
  .ask .renew () (fun _ => .ask .memo () (fun b => .done b))
def memoRenew : Code Unit Bool Bool :=
  .ask .memo () (fun _ => .ask .renew () (fun b => .done b))

/-- A MEMO after RENEW hits; a RENEW after MEMO first touch is Alias. -/
theorem event_direction (H : Unit → Bool) (u : Nat → Bool) :
    ¬Alias S H u renewMemo ∧ Alias S H u memoRenew ∧
    fresh S H (fun _ => none) u renewMemo =
      ([((),u 0),((),u 0)],some (u 0)) := by
  simp [Alias,Core.Alias,Core.event,lower,renewMemo,memoRenew,S,
    fresh,Core.fresh,Core.run,put]

theorem direction_masses :
    mean (fun u : Fin 2 → Bool => score (fun v => Alias S (fun _ => false)
      (Round141.extend false v) renewMemo) u) = 0 ∧
    mean (fun u : Fin 2 → Bool => score (fun v => Alias S (fun _ => false)
      (Round141.extend false v) memoRenew) u) = 1 := by
  simp [score,Core.score,(event_direction _ _).1,(event_direction _ _).2.1,mean_const]

theorem round140_collision : Alias Round140.shared Round140.H (Round140.tape 0)
    (fixed (fun _ => .renew) Round140.honest 0) := by
  simpa only [Alias,Core.Alias,emptyCode,fixed_event,Round145.Alias] using
    Round145.Evidence.round140_collision

/-- Old shared PreAny1 is preserved; final revised Bad0 on the same witness. -/
theorem shared_witness :
    mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      if Round142.PreAny (Round139.cache (eval base Round144.Shared.ask).1)
        Round144.Shared.modes Round144.Shared.shared base (Round141.extend false u)
        Round144.Shared.ask (fun _ => none) 0 then (1:ℚ) else 0)) = 1 ∧
    mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      score (fun v => Bad Round144.Shared.shared base (Round141.extend false v)
        Round144.Shared.ask (fixed Round144.Shared.modes Round144.Shared.ask 0)) u)) = 0 := by
  refine ⟨Round145.Evidence.shared_witness.1,?_⟩
  simp [score,Core.score,Bad,Alias,PreAny,Core.Alias,Core.PreAny,emptyCode,fixed_event,
    Round145.event,Round144.Shared.modes,Round144.Shared.shared,Round144.Shared.ask,
    Round139.cache,eval,put,mean_const]

#print axioms memo_prefix_point
#print axioms memo_prefix_masses
#print axioms invalid_order
#print axioms invalid_masses
#print axioms event_direction
#print axioms direction_masses
#print axioms round140_collision
#print axioms shared_witness
end AspisRR.Round146.Diagnostics
