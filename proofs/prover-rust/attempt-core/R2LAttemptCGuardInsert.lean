import R2LAttemptCGuardPivot
import R2LAttemptCGuardRanks

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev GuardColumn := Array aspis_core.field.M31 112#usize

/-- One raw pivot operation. Rank addition is the native wrapping addition;
the reached inverse and every arithmetic failure are retained. -/
def guardInsertAction (n : Usize) (basis : prover.GuardBasis) (column : GuardColumn) (p : Usize) :
    Result (prover.GuardBasis × GuardColumn × Bool) :=
  if p.val<112 then
    if column[p.val]! = aspis_core.field.M31.ZERO then ok (basis,column,false)
    else if basis.used[p.val]! then do
      let reduced ← prover.guard_reduce_column column basis.columns[p.val]! column[p.val]! p n
      ok (basis,reduced,false)
    else do
      let inverse ← prover.guard_pivot_inverse column p
      let normalized ← prover.guard_normalize_column column inverse p n
      ok ({columns:=basis.columns.set p normalized,used:=basis.used.set p true,
           rank:=Usize.wrapping_add basis.rank 1#usize},normalized,true)
  else fail .arrayOutOfBounds

/-- Full emitted step, including stops before reads, first bounds failure,
raw zero comparisons and inverse failure. -/
theorem guard_insert_body_spec (n : Usize) (basis : prover.GuardBasis) (column : GuardColumn)
    (p : Usize) (inserted : Bool) :
    prover.guard_insert_column_loop.body n basis column p inserted =
      if p<n ∧ inserted=false then do
        let (basis1,column1,inserted1) ← guardInsertAction n basis column p
        ok (ControlFlow.cont (basis1,column1,Usize.wrapping_add p 1#usize,inserted1))
      else ok (ControlFlow.done (basis,column)) := by
  by_cases run : p<n
  · cases inserted with
    | true => simp only [prover.guard_insert_column_loop.body,run,ite_true,
        Bool.true_eq_false,and_false,ite_false]
    | false =>
      simp only [prover.guard_insert_column_loop.body,run,ite_true,Bool.false_eq_true,
        ite_false,and_true]
      by_cases hp : p.val<112
      · rw [I2.idx_ok29 column p hp,bind_ok]
        simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
          bind_tc_eq,bind_ok,lift,guardInsertAction,hp,ite_true]
        by_cases zero : column[p.val]! = aspis_core.field.M31.ZERO
        · simp only [zero,decide_true,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true,bind_ok]
          dsimp! only
        · simp only [zero,decide_false,Bool.false_eq_true,not_false_eq_true,decide_true,ite_false,ite_true]
          rw [I2.idx_ok29 basis.used p hp,bind_ok]
          cases used : basis.used[p.val]! with
          | true =>
            simp only [ite_true]
            rw [I2.idx_ok29 basis.columns p hp,bind_ok]
            simp only [Std.bind_assoc,bind_ok]
            apply congrArg (fun f => prover.guard_reduce_column column basis.columns[p.val]! column[p.val]! p n >>= f)
            funext out
            dsimp! only
          | false =>
            simp only [Bool.false_eq_true,ite_false,Std.bind_assoc]
            apply congrArg (fun f => prover.guard_pivot_inverse column p >>= f)
            funext inverse
            apply congrArg (fun f => prover.guard_normalize_column column inverse p n >>= f)
            funext normalized
            simp only [guard_update_ok basis.columns p normalized hp,
              guard_update_ok basis.used p true hp,bind_ok]
            dsimp! only
      · rw [guard_index_invalid column p (by change 112≤p.val;omega),bind_fail]
        simp only [guardInsertAction,hp,ite_false,bind_fail]
  · simp only [prover.guard_insert_column_loop.body,run,false_and,ite_false]

/-- Finite raw insertion scan; the following fuel theorem discharges truncation. -/
def guardInsertModel (n : Usize) : Nat → prover.GuardBasis → GuardColumn → Usize → Bool →
    Result (prover.GuardBasis × GuardColumn)
  | 0,basis,column,_,_ => ok (basis,column)
  | fuel+1,basis,column,p,inserted =>
    if p<n ∧ inserted=false then do
      let (basis1,column1,inserted1) ← guardInsertAction n basis column p
      guardInsertModel n fuel basis1 column1 (Usize.wrapping_add p 1#usize) inserted1
    else ok (basis,column)

theorem guard_insert_loop_step (basis : prover.GuardBasis) (column : GuardColumn) (n p : Usize) (inserted : Bool) :
    prover.guard_insert_column_loop basis column n p inserted =
      if p<n ∧ inserted=false then do
        let (basis1,column1,inserted1) ← guardInsertAction n basis column p
        prover.guard_insert_column_loop basis1 column1 n (Usize.wrapping_add p 1#usize) inserted1
      else ok (basis,column) := by
  unfold prover.guard_insert_column_loop
  rw [loop.eq_1]
  dsimp! only
  rw [guard_insert_body_spec]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => guardInsertAction n basis column p >>= f)
    funext triple
    rcases triple with ⟨basis1,column1,inserted1⟩
    dsimp! only
    simp only [bind_ok]
  · simp only [bind_ok]

theorem guard_insert_loop_fuel (n : Usize) (fuel : Nat) (basis : prover.GuardBasis) (column : GuardColumn)
    (p : Usize) (inserted : Bool) (budget : n.val≤p.val+fuel) :
    prover.guard_insert_column_loop basis column n p inserted = guardInsertModel n fuel basis column p inserted := by
  induction fuel generalizing basis column p inserted with
  | zero =>
    rw [guard_insert_loop_step]
    have stop : ¬p<n := by change ¬p.val<n.val;omega
    simp only [guardInsertModel,stop,false_and,ite_false]
  | succ fuel ih =>
    rw [guard_insert_loop_step,guardInsertModel]
    by_cases run : p<n ∧ inserted=false
    · simp only [run,ite_true]
      apply congrArg (fun f => guardInsertAction n basis column p >>= f)
      funext triple
      rcases triple with ⟨basis1,column1,inserted1⟩
      apply ih
      rw [usize_successor_below p n run.1]
      omega
    · simp only [run,ite_false]

theorem guard_insert_loop_spec (basis : prover.GuardBasis) (column : GuardColumn) (n p : Usize) (inserted : Bool) :
    prover.guard_insert_column_loop basis column n p inserted =
      guardInsertModel n (n.val-p.val) basis column p inserted := by
  exact guard_insert_loop_fuel n _ basis column p inserted (by omega)

theorem guard_insert_column_spec (basis : prover.GuardBasis) (column : GuardColumn) (n : Usize) :
    prover.guard_insert_column basis column n = guardInsertModel n n.val basis column 0#usize false := by
  simpa only [prover.guard_insert_column,show (0#usize).val=0 from rfl,Nat.sub_zero] using
    guard_insert_loop_spec basis column n 0#usize false

#print axioms guard_insert_body_spec
#print axioms guard_insert_loop_step
#print axioms guard_insert_loop_fuel
#print axioms guard_insert_loop_spec
#print axioms guard_insert_column_spec
end PTOP.R2L.C
end
