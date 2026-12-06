import AspisRR228View

/-! Executable first-submission prefix of an interleaved campaign. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round293
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228

/-- Execute until the first submission, preserving each read occurrence. The
result is absent only if execution reaches the end without a submission. -/
def firstSegment {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) : {n k : Nat} → CampNK n k → Nat → History →
      Program Bytes State (Option Input)
  | _, _, .stop, _, _ => .done none
  | _, _, .ask a f, j, h => .ask a fun v =>
      firstSegment sample code nc pc (f v) j
        ⟨put h.table a v, h.log ++ [(a,v)], h.replies⟩
  | _, _, .call f, j, h =>
      bind (track (sample j (nc j)) h) fun xh =>
        bind (track (code (pc j) xh.1 xh.2) xh.2) fun rh =>
          firstSegment sample code nc pc (f rh.1.reply) (j+1)
            ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1.reply]⟩
  | _, _, .submit P _, _, _ => bind P fun i => .done (some i)

/-- At the submission boundary this prefix executes precisely the submitted
program and returns its input, before the verifier is run. -/
theorem firstSegment_submit {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) {n k : Nat} (P : Program Bytes State Input)
    (f : Bool → CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    eval H (firstSegment sample code nc pc (.submit P f) j h) =
      ((eval H P).1, some (eval H P).2) := by
  simp only [firstSegment, eval_bind, eval, List.append_nil]

/-- A campaign indexed by a positive submission count reaches a first submission. -/
theorem firstSegment_present {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) {n k : Nat} (C : CampNK n k)
    (j : Nat) (h : History) (H : Bytes → State) (hk : 0 < k) :
    ∃ i, (eval H (firstSegment sample code nc pc C j h)).2 = some i := by
  induction C generalizing j h with
  | stop => omega
  | ask a f ih =>
    simp only [firstSegment, eval]
    exact ih (H a) _ _ hk
  | call f ih =>
    simp only [firstSegment, eval_bind]
    exact ih _ _ _ hk
  | submit P f ih =>
    refine ⟨(eval H P).2, ?_⟩
    simp only [firstSegment, eval_bind, eval]

/-- The reads before the first submission form a prefix of the whole run. -/
theorem firstSegment_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    ∃ tail, (run H (gameNK sample code nc pc D C j xs hs q h acc)).1 =
      (eval H (firstSegment sample code nc pc C j h)).1 ++ tail := by
  induction C generalizing j xs hs q h acc with
  | stop => exact ⟨[], rfl⟩
  | ask a f ih =>
    obtain ⟨tail, ht⟩ := ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ acc
    refine ⟨tail, ?_⟩
    rw [gameNK_ask_data]
    simp only [firstSegment, eval, List.cons_append]
    rw [ht]
  | call f ih =>
    simp only [firstSegment, eval_bind, track_eval]
    rw [gameNK_call_data]
    simp only
    obtain ⟨tail, ht⟩ := ih _ (j+1) _ _ q _ acc
    refine ⟨tail, ?_⟩
    rw [ht]
    simp only [List.append_assoc]
  | submit P f ih =>
    rw [gameNK_sub_data]
    simp only [firstSegment, eval_bind, eval, List.append_nil]
    exact ⟨_, rfl⟩

#print axioms firstSegment_prefix
#print axioms firstSegment_submit
#print axioms firstSegment_present
end AspisRR.Round293
end
