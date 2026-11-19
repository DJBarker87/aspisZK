import AspisRR177Coordinates

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round177
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

theorem complete_new_cell (base : Table I A) (H : I → A) (input : I)
    (fresh : base input = none) :
    complete (put base input (H input)) H = complete base H := by
  funext key
  by_cases same : key = input
  · subst key; simp [complete,put,fresh]
  · simp only [complete,put,if_neg same]

/-- Identify both the independent logical-write log and the reconstructed
complete original view, on every branch and with every cache hit retained. -/
theorem logical_reads_eval (p : Program I A O) (base : Table I A) (H : I → A) :
    eval H (Round172.logicalReads base p) =
      (Round172.logicalWrites base (eval (complete base H) p).1,
        eval (complete base H) p) := by
  induction p generalizing base with
  | done o => rfl
  | ask input next ih =>
    cases hit : base input with
    | some answer =>
      have same := Round172.put_hit base input answer hit
      have atCell := complete_cached base H input answer hit
      simpa only [Round172.logicalReads,hit,eval_bind,eval,List.append_nil,
        atCell,Round172.logicalWrites,Option.some_ne_none,ite_false,same] using
        congrArg (fun r : View I A (View I A O) =>
          (r.1,((input,answer)::r.2.1,r.2.2))) (ih answer base)
    | none =>
      have same := complete_new_cell base H input hit
      have tail := ih (H input) (put base input (H input))
      rw [same] at tail
      have atCell : complete base H input = H input := by simp [complete,hit]
      simpa only [Round172.logicalReads,hit,eval_bind,eval,List.append_nil,
        atCell,Round172.logicalWrites,ite_true] using
        congrArg (fun r : View I A (View I A O) =>
          ((input,H input)::r.1,((input,H input)::r.2.1,r.2.2))) tail

/-- A read absent from the pre-sampled table is an actual sampled logical
coordinate, not a fresh assertion about its marginal distribution. -/
theorem logical_write_member (base : Table I A) (H : I → A) (tr : List (I × A))
    (consistent : ∀ e ∈ tr, e.2 = H e.1) (input : I)
    (fresh : base input = none) (mem : (input,H input) ∈ tr) :
    (input,H input) ∈ Round172.logicalWrites base tr := by
  induction tr generalizing base with
  | nil => cases mem
  | cons entry rest ih =>
    by_cases same : input = entry.1
    · have head := consistent entry List.mem_cons_self
      have eq : entry = (input,H input) := by
        apply Prod.ext
        · exact same.symm
        · simpa only [same] using head
      subst entry
      simp only [Round172.logicalWrites,fresh,ite_true,List.mem_cons,true_or]
    · have tailMem : (input,H input) ∈ rest := by
        rcases List.mem_cons.mp mem with eq | tail
        · exact False.elim (same (congrArg Prod.fst eq))
        · exact tail
      have tail := ih (put base entry.1 entry.2)
        (fun e he => consistent e (List.mem_cons_of_mem _ he)) (by simp only [put,if_neg same,fresh]) tailMem
      by_cases new : base entry.1 = none
      · simpa only [Round172.logicalWrites,if_pos new,List.mem_cons] using Or.inr tail
      · simpa only [Round172.logicalWrites,if_neg new] using
          ih base (fun e he => consistent e (List.mem_cons_of_mem _ he)) fresh tailMem

theorem logical_cell_coordinate (p : Program I A O) (base : Table I A) (H : I → A)
    (input : I) (fresh : base input = none)
    (issued : (input,complete base H input) ∈ (eval (complete base H) p).1) :
    ∃ j : Nat, (eval H (Round172.logicalReads base p)).1[j]? =
      some (input,complete base H input) := by
  rw [logical_reads_eval]
  exact List.mem_iff_getElem?.mp (logical_write_member base (complete base H) _
    (FS.eval_consistent (complete base H) p) input fresh issued)

/-- The original lazy law is an independent chronological draw at precisely
these logical cells. The complete log and output remain in the observable. -/
theorem logical_coordinate_law
    (p : Program I A O) (base : Table I A)
    (score : List (I × A) → View I A O → ℚ) :
    lazyMean p base (fun r => score (Round172.logicalWrites base r.1) r) =
      Round171.renewalMean (Round172.logicalReads base p) (fun r => score r.1 r.2) := by
  induction p generalizing base score with
  | done o => rfl
  | ask input next ih =>
    cases hit : base input with
    | some answer =>
      have same := Round172.put_hit base input answer hit
      simp only [lazyMean,hit,Round172.logicalWrites,Option.some_ne_none,ite_false,same,
        Round172.logicalReads,Round176.renewal_bind,Round171.renewalMean,List.append_nil]
      exact ih answer base (fun log r => score log ((input,answer)::r.1,r.2))
    | none =>
      simp only [lazyMean,hit,Round172.logicalWrites,ite_true,
        Round172.logicalReads,Round176.renewal_bind,Round171.renewalMean,List.append_nil]
      exact mean_congr (fun answer => ih answer (put base input answer)
        (fun log r => score ((input,answer)::log) ((input,answer)::r.1,r.2)))

#print axioms complete_new_cell
#print axioms logical_reads_eval
#print axioms logical_write_member
#print axioms logical_cell_coordinate
#print axioms logical_coordinate_law
end AspisRR.Round177
end
