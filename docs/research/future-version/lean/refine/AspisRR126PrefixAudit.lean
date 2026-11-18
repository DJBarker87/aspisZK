import AspisRR125WindowAccounting
import AspisRR104TracePrefixLaw

/-! Round126: audit of the proposed submission-prefix transfer. The full
Round104 cache is not the adversary's information set. Fresh-cell domination
is proved below, but is not asserted for a historical, already-read label.
No semantic event or existing experiment is changed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round126
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.VisitTrace PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- A received answer at one fixed address, with an arbitrary answer test.
The continuation can be adaptive and can abort or repeat queries. -/
def AnswerTest {O : Type} (address : Bytes) (P : State → Prop)
    (r : View Bytes State O) : Prop :=
  ∃ label, (address,label) ∈ r.1 ∧ P label

/-- Single-cell version of Round102 domination. No independence premise.
Fresh means absent from the WHOLE current memoized table. -/
theorem fresh_answer_domination {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (address : Bytes) (fresh : t address = none)
    (P : State → Prop) :
    lazyMean p t (fun r => if AnswerTest address P r then 1 else 0) ≤
      mean (fun label => if P label then (1:ℚ) else 0) := by
  rw [Round102.presample_cell p t address fresh]
  apply FS.mean_mono
  intro label
  apply Round102.lazyMean_bound
  intro H
  by_cases hit : AnswerTest address P (eval (complete (put t address label) H) p)
  · obtain ⟨value,mem,ok⟩ := hit
    have eq : value = label := (Round102.eval_entry _ p (address,value) mem).trans
      (complete_cached _ H address label (by simp [put]))
    rw [eq] at ok
    simp only [if_pos (show AnswerTest address P
      (eval (complete (put t address label) H) p) from ⟨value,mem,by simpa [eq] using ok⟩),
      if_pos ok,le_refl]
  · simp only [if_neg hit]
    split <;> norm_num

/-- Valid per-cell window bound at a prefix where the cell really is fresh.
The proof bytes are fixed at this prefix, not at the start of the game. -/
theorem fresh_window_bound {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (address : Bytes) (fresh : t address = none)
    (stored : Bytes) (parsed : ∃ decoded, AspisOneTx.parseSummed stored = some decoded) :
    lazyMean p t (fun r => if AnswerTest address (Round56.SuppliedLabel stored) r
      then 1 else 0) ≤ 55815/(2:ℚ)^256 := by
  apply le_trans (fresh_answer_domination p t address fresh _)
  obtain ⟨decoded,parsed⟩ := parsed
  have bound := Round125.fixed_submissions 1 1 [stored] (by simp)
    (by intro s mem; have eq := List.mem_singleton.mp mem; subst s; exact ⟨decoded,parsed⟩)
  have same : mean (fun labels : Fin 1 → State =>
      if ∃ i s, s ∈ [stored] ∧ Round56.SuppliedLabel s (labels i) then (1:ℚ) else 0) =
      mean (fun label => if Round56.SuppliedLabel stored label then (1:ℚ) else 0) := by
    have point : ∀ labels : Fin 1 → State,
        (∃ i s, s ∈ [stored] ∧ Round56.SuppliedLabel s (labels i)) ↔
          Round56.SuppliedLabel stored (labels 0) := by
      intro labels
      constructor
      · rintro ⟨i,s,mem,hit⟩
        have si := List.mem_singleton.mp mem
        have ii : i = 0 := Subsingleton.elim _ _
        simpa only [si,ii] using hit
      · intro hit; exact ⟨0,stored,by simp,hit⟩
    simp_rw [point]
    exact Round124.coordinate (A := State) (0 : Fin 1)
      (fun label => if Round56.SuppliedLabel stored label then (1:ℚ) else 0)
  rw [same] at bound
  simpa using bound

/-- Cached answers have point mass one, for arbitrary adaptive continuations
that actually read the cell. In particular they are not fresh uniform cells. -/
theorem cached_answer (t : Table Bytes State) (address : Bytes) (label : State)
    (cached : t address = some label) :
    lazyMean (.ask address (fun value => .done value)) t
      (fun r => if r.2 = label then (1:ℚ) else 0) = 1 := by
  simp [lazyMean,cached]

/-- A minimal chronological trace using precisely the constructors consumed
by Round104. Only the simulator reads the target. The next query is the cut.
This is a prefix-law diagnostic, not an accepted-forgery construction. -/
def honestThenCut (address probe : Bytes) : Trace SRun State :=
  .ask .simulator address (fun label => .ask .verifier probe (fun _ => .done label))

theorem honest_only_before_cut (H : Bytes → State) (address probe : Bytes) :
    ((Round72.cuts H (honestThenCut address probe) [] [])[1]?).map
      (fun f => f.beforeLog) = some [(address,H address)] ∧
    ((run H (honestThenCut address probe)).2.2.1.take 1) = [.simulator] := by
  constructor <;> rfl

/-- The ACTUAL Round104 stopped interpreter has already installed the honest
answer. Never-non-honestly-queried does not imply fresh in this cache. -/
theorem stopped_honest_cached (H : Bytes → State) (address probe : Bytes) :
    match (eval H (Round104.stopAt 1
      (Round104.materialize (honestThenCut address probe)) emptyTable)).2 with
    | .inl _ => False
    | .inr (t,_) => t address = some (H address) := by
  simp [honestThenCut,Round104.materialize,AspisV8R19.OracleProgramOps.bind,Round104.stopAt,eval,put]

/-- In the residual of that SAME stopped interpreter the remembered hidden
answer has point mass one. This uses no changed law or independence premise. -/
theorem stopped_honest_point_mass (H : Bytes → State) (address probe : Bytes) :
    match (eval H (Round104.stopAt 1
      (Round104.materialize (honestThenCut address probe)) emptyTable)).2 with
    | .inl _ => False
    | .inr (t,p) => lazyMean p t
        (fun r => if r.2.2.1 = H address then (1:ℚ) else 0) = 1 := by
  simp [honestThenCut,Round104.materialize,AspisV8R19.OracleProgramOps.bind,Round104.stopAt,eval]
  cases hit : put emptyTable address (H address) probe <;> simp [lazyMean,hit,mean_const]

theorem proposed_uniform_bound_fails (t : Table Bytes State) (address : Bytes)
    (label : State) (cached : t address = some label) :
    ¬ lazyMean (.ask address (fun value => .done value)) t
      (fun r => if r.2 = label then (1:ℚ) else 0) ≤ 55815/(2:ℚ)^256 := by
  rw [cached_answer t address label cached]
  norm_num

#print axioms fresh_answer_domination
#print axioms fresh_window_bound
#print axioms cached_answer
#print axioms honest_only_before_cut
#print axioms stopped_honest_cached
#print axioms stopped_honest_point_mass
#print axioms proposed_uniform_bound_fails
end AspisRR.Round126
end
