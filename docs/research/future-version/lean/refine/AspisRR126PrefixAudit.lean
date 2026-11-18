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

private theorem lazy_mono {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (f g : View Bytes State O → ℚ)
    (point : ∀ r, f r ≤ g r) : lazyMean p t f ≤ lazyMean p t g := by
  induction p generalizing t f g with
  | done o => exact point ([],o)
  | ask a next ih =>
    simp only [lazyMean]
    cases hit : t a with
    | some value => exact ih value t _ _ (fun r => point ((a,value)::r.1,r.2))
    | none => exact FS.mean_mono (fun value => ih value (put t a value) _ _
        (fun r => point ((a,value)::r.1,r.2)))

private theorem lazy_sum {O I : Type} [Fintype I] (p : Program Bytes State O)
    (t : Table Bytes State) (f : I → View Bytes State O → ℚ) :
    lazyMean p t (fun r => ∑ i, f i r) = ∑ i, lazyMean p t (f i) := by
  induction p generalizing t f with
  | done o => rfl
  | ask a next ih =>
    simp only [lazyMean]
    cases hit : t a with
    | some value => exact ih value t (fun i r => f i ((a,value)::r.1,r.2))
    | none =>
      simp only [ih]
      unfold mean
      rw [Finset.sum_comm,Finset.sum_div]

/-- Union at ONE fixed prefix. Addresses need not be distinct, and the
continuation remains arbitrary. The crucial precondition is full-cache
freshness, rather than absence of non-honest reads. -/
theorem fresh_family {O : Type} (B : Nat) (p : Program Bytes State O)
    (t : Table Bytes State) (address : Fin B → Bytes)
    (fresh : ∀ i, t (address i) = none) (P : State → Prop) :
    lazyMean p t (fun r => if ∃ i, AnswerTest (address i) P r then 1 else 0) ≤
      (B:ℚ)*mean (fun label => if P label then (1:ℚ) else 0) := by
  calc
    _ ≤ lazyMean p t (fun r => ∑ i : Fin B,
        if AnswerTest (address i) P r then (1:ℚ) else 0) := by
      apply lazy_mono
      intro r
      by_cases hit : ∃ i, AnswerTest (address i) P r
      · obtain ⟨i,hi⟩ := hit
        have one := Finset.single_le_sum
          (f := fun j : Fin B => if AnswerTest (address j) P r then (1:ℚ) else 0)
          (fun _ _ => by split <;> norm_num) (Finset.mem_univ i)
        simpa only [if_pos hi,if_pos (show ∃ i, AnswerTest (address i) P r
          from ⟨i,hi⟩)] using one
      · simp only [if_neg hit]
        exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    _ = ∑ i : Fin B, lazyMean p t
        (fun r => if AnswerTest (address i) P r then 1 else 0) := lazy_sum p t _
    _ ≤ ∑ _i : Fin B, mean (fun label => if P label then (1:ℚ) else 0) :=
      Finset.sum_le_sum (fun i _ => fresh_answer_domination p t (address i) (fresh i) P)
    _ = _ := by simp

def SuffixMatch (q : Bytes) (label : State) : Prop :=
  bytes label = Round123.seedSuffix q

/-- The per-read numerical kernel, valid when these targets are full-cache
fresh. q is fixed at this read's prefix. No independence among targets. -/
theorem fresh_read_bound {O : Type} (B : Nat) (p : Program Bytes State O)
    (t : Table Bytes State) (address : Fin B → Bytes)
    (fresh : ∀ i, t (address i) = none) (q : Bytes) :
    lazyMean p t (fun r => if ∃ i,
      AnswerTest (address i) (SuffixMatch q) r then 1 else 0) ≤ (B:ℚ)/(2:ℚ)^256 := by
  apply le_trans (fresh_family B p t address fresh (SuffixMatch q))
  have kernel : mean (fun label : State => if SuffixMatch q label then (1:ℚ) else 0) ≤
      1/(2:ℚ)^256 := by
    have same : mean (fun label : State => if SuffixMatch q label then (1:ℚ) else 0) =
        mean (fun label : State => if bytes label = Round123.seedSuffix q then (1:ℚ) else 0) := by
      apply mean_congr
      intro label
      by_cases h : SuffixMatch q label
      · simp only [if_pos h,if_pos (show bytes label = Round123.seedSuffix q from h)]
      · simp only [if_neg h,if_neg (show bytes label ≠ Round123.seedSuffix q from h)]
    rw [same]
    exact Round123.uniform_seed_guess (Round123.seedSuffix q)
  calc
    _ ≤ (B:ℚ)*(1/(2:ℚ)^256) := mul_le_mul_of_nonneg_left kernel (by positivity)
    _ = _ := by ring

/-- The per-submission numerical kernel at one actual-fresh prefix. The
parse-success condition is the existing Round125 parser precondition. -/
theorem fresh_submission_bound {O : Type} (B : Nat) (p : Program Bytes State O)
    (t : Table Bytes State) (address : Fin B → Bytes)
    (fresh : ∀ i, t (address i) = none) (stored : Bytes)
    (parsed : ∃ decoded, AspisOneTx.parseSummed stored = some decoded) :
    lazyMean p t (fun r => if ∃ i,
      AnswerTest (address i) (Round56.SuppliedLabel stored) r then 1 else 0) ≤
        55815*(B:ℚ)/(2:ℚ)^256 := by
  apply le_trans (fresh_family B p t address fresh _)
  have kernel := fresh_window_bound
    (.ask ([] : Bytes) (fun value => .done value)) emptyTable [] rfl stored parsed
  have identify : lazyMean (.ask ([] : Bytes) (fun value => .done value)) emptyTable
      (fun r => if AnswerTest [] (Round56.SuppliedLabel stored) r then (1:ℚ) else 0) =
      mean (fun label => if Round56.SuppliedLabel stored label then (1:ℚ) else 0) := by
    simp [lazyMean,emptyTable,AnswerTest]
  rw [identify] at kernel
  calc
    _ ≤ (B:ℚ)*(55815/(2:ℚ)^256) := mul_le_mul_of_nonneg_left kernel (by positivity)
    _ = _ := by ring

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
#print axioms fresh_family
#print axioms fresh_read_bound
#print axioms fresh_submission_bound
#print axioms cached_answer
#print axioms honest_only_before_cut
#print axioms stopped_honest_cached
#print axioms stopped_honest_point_mass
#print axioms proposed_uniform_bound_fails
end AspisRR.Round126
end
