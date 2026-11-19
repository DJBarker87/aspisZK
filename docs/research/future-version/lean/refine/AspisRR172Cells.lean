import AspisRR172Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Each retained logical cell is a genuine chronological first write. -/
theorem logical_writes_fresh {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (t : Table I A) (tr : List (I × A)) (valid : ReadLog t tr) :
    Round171.FreshLog t (logicalWrites t tr) := by
  induction tr generalizing t with
  | nil => trivial
  | cons entry rest ih =>
    rcases entry with ⟨input,answer⟩
    rcases valid.1 with fresh | hit
    · simp only [logicalWrites,fresh,ite_true,Round171.FreshLog]
      exact ⟨fresh,ih _ valid.2⟩
    · have same := put_hit t input answer hit
      simp only [logicalWrites,hit,Option.some_ne_none,ite_false]
      apply ih
      simpa only [same] using valid.2

/-- Logical cell keys are distinct; repeated reads keep their earlier cell. -/
theorem logical_writes_nodup {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (t : Table I A) (tr : List (I × A)) (valid : ReadLog t tr) :
    ((logicalWrites t tr).map Prod.fst).Nodup :=
  Round171.fresh_log_nodup t _ (logical_writes_fresh t tr valid)

/-- Every complete round168 END execution, for every adversary, has a
canonical distinct logical-cell list with exactly the original final cache.
This asserts no hidden-label law or terminal-event estimate. -/
theorem round168_END_logical_cells (coins : Fin Round168.coinCount)
    (adv : Adversary) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game Round168.sample Round168.code (fun _ => coins) (fun _ => coins)
        adv 0 [] [] 0 Round168.Fixed.initial)
    let tr := (run H T).1
    ((logicalWrites emptyTable tr).map Prod.fst).Nodup ∧
      Round167.cacheWrites (logicalWrites emptyTable tr) emptyTable =
        Round167.cacheWrites tr emptyTable := by
  intro T tr
  have valid := eval_read_log (erase T) emptyTable H
  have noCache : complete (emptyTable : Table Bytes State) H = H := rfl
  rw [noCache,← congrArg Prod.fst (run_projection H T)] at valid
  exact ⟨logical_writes_nodup _ _ valid,logical_writes_cache _ _ valid⟩

#print axioms logical_writes_fresh
#print axioms logical_writes_nodup
#print axioms round168_END_logical_cells
end AspisRR.Round172
end
