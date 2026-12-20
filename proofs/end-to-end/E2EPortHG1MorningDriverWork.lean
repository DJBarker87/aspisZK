import E2EPortHNightCanonicalCampaign
import E2EPortHG1MorningZeroRecovery

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.DriverWork

open AspisRefine.Payment AspisRefine.Stage2
open AspisR1 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.G1.ZeroRecovery (PermState QueryProgram)

abbrev PermHistory := List (PermState × PermState)

/-- A selector can make each next SHA or Poseidon query depend on both
oracles' earlier answers. The continuations are the oracle game's
computations between queries. -/
inductive Selection (O : Type) where
  | done (value : O)
  | sha (input : Bytes) (next : State → Selection O)
  | permute (input : PermState) (next : PermState → Selection O)

def Selection.counted {O : Type} (P : PermState → PermState) :
    Selection O → Program Bytes State (PermHistory × O)
  | .done value => .done ([], value)
  | .sha input next => .ask input fun answer => (next answer).counted P
  | .permute input next =>
    let answer := P input
    bind ((next answer).counted P) fun tail =>
      .done ((input, answer) :: tail.1, tail.2)

/-- Supply the same per-permutation program used in the cryptographic
reductions when a selector needs a Poseidon subroutine. -/
def Selection.poseidon {A O : Type} (p : QueryProgram A) (next : A → Selection O) :
    Selection O :=
  match p with
  | .done value => next value
  | .ask input k => .permute input fun answer => poseidon (k answer) next

theorem Selection.counted_poseidon {A O : Type} (P : PermState → PermState)
    (H : Bytes → State) (p : QueryProgram A) (next : A → Selection O) :
    eval H ((Selection.poseidon p next).counted P) =
      let first := eval P p
      let tail := eval H ((next first.2).counted P)
      (tail.1, first.1 ++ tail.2.1, tail.2.2) := by
  induction p with
  | done value => rfl
  | ask input k ih =>
    simp only [Selection.poseidon, Selection.counted, eval_bind, eval, List.append_nil,
      ih, List.cons_append]

def Selection.shaProgram {O : Type} (P : PermState → PermState) (select : Selection O) :
    Program Bytes State O :=
  bind (select.counted P) fun a => .done a.2

theorem Selection.eval_shaProgram {O : Type} (P : PermState → PermState)
    (H : Bytes → State) (select : Selection O) :
    eval H (select.shaProgram P) =
      let run := eval H (select.counted P)
      (run.1, run.2.2) := by
  simp only [Selection.shaProgram, eval_bind, eval, List.append_nil]

/-- The update sees the same returned answer as the original campaign,
and executes a counted Poseidon program even at the final call. SHA
syscalls stay in the original canonical call program. -/
def countedCampaign {R S : Type} (dc : DataCells) (lc : LamportCells)
    (P : PermState → PermState) (select : S → ShaHistory → Selection (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → QueryProgram S) :
    Nat → S → ShaHistory → Program Bytes State (List (ShaFrame R) × PermHistory)
  | 0, _, _ => .done ([], [])
  | n + 1, state, own =>
    bind (OracleProgramRecording.record ((select state own).counted P)) fun a =>
    bind (OracleProgramRecording.record (a.2.2.canonicalProgram dc lc)) fun r =>
    let update := eval P (step state a.2.2 r.2)
    bind (countedCampaign dc lc P select step n update.2 (own ++ a.1)) fun rest =>
      .done (⟨a.2.2, r.2, a.1, r.1⟩ :: rest.1, a.2.1 ++ update.1 ++ rest.2)

/-- Full SHA projection, on the same arbitrary SHA table. No checks on
success or verifier visibility occur in the projection. -/
theorem countedCampaign_projection {R S : Type} (dc : DataCells) (lc : LamportCells)
    (P : PermState → PermState) (select : S → ShaHistory → Selection (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → QueryProgram S)
    (H : Bytes → State) (n : Nat) (state : S) (own : ShaHistory) :
    let run := eval H (countedCampaign dc lc P select step n state own)
    (run.1, run.2.1) =
      eval H (canonicalShaCampaign dc lc (fun s q => (select s q).shaProgram P)
        (fun s c a => (eval P (step s c a)).2) n state own) := by
  induction n generalizing state own with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [countedCampaign, canonicalShaCampaign, eval_bind, eval_bind]
    generalize ha : eval H ((select state own).counted P) = a
    have left : eval H (OracleProgramRecording.record ((select state own).counted P)) =
        (a.1, a) := by rw [OracleProgramRecording.eval_record, ha]
    have right : eval H (OracleProgramRecording.record ((select state own).shaProgram P)) =
        (a.1, (a.1, a.2.2)) := by
      rw [OracleProgramRecording.eval_record, Selection.eval_shaProgram, ha]
    rw [left, right]
    dsimp only
    rw [eval_bind, eval_bind]
    generalize hr : eval H (a.2.2.canonicalProgram dc lc) = r
    have ran : eval H (OracleProgramRecording.record (a.2.2.canonicalProgram dc lc)) =
        (r.1, r) := by rw [OracleProgramRecording.eval_record, hr]
    rw [ran]
    dsimp only
    rw [eval_bind, eval_bind]
    simp only [eval, List.append_nil]
    let update := eval P (step state a.2.2 r.2)
    have same := ih update.2 (own ++ a.1)
    dsimp only at same
    have logs := congrArg Prod.fst same
    have frames := congrArg Prod.snd same
    dsimp only at logs frames
    rw [logs, frames]

/-- The retained Poseidon trace lists selector queries, then update
queries, then later rounds. The call's canonical SHA program does not
contribute driver-owned Poseidon work. Every repeated request is retained. -/
theorem countedCampaign_poseidon_step {R S : Type} (dc : DataCells) (lc : LamportCells)
    (P : PermState → PermState) (select : S → ShaHistory → Selection (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → QueryProgram S)
    (H : Bytes → State) (n : Nat) (state : S) (own : ShaHistory) :
    let selected := eval H ((select state own).counted P)
    let answer := (eval H (selected.2.2.canonicalProgram dc lc)).2
    let update := eval P (step state selected.2.2 answer)
    (eval H (countedCampaign dc lc P select step (n + 1) state own)).2.2 =
      selected.2.1 ++ update.1 ++
        (eval H (countedCampaign dc lc P select step n update.2 (own ++ selected.1))).2.2 := by
  dsimp only
  rw [countedCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [eval_bind]
  rfl

/-- The old driver interface, specialized to the adopted permutation.
All input-dependent selector work and updates are supplied as programs. -/
def projectedDriver {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Selection (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → QueryProgram S)
    (n : Nat) (state : S) : Program Bytes State (List (ShaFrame R)) :=
  canonicalShaCampaign dc lc (fun s q => (select s q).shaProgram R0P.poseidonPermutation)
    (fun s c a => (eval R0P.poseidonPermutation (step s c a)).2) n state []

def ownCharge {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Selection (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → QueryProgram S)
    (n : Nat) (state : S) (H : Bytes → State) : Nat :=
  (eval H (countedCampaign dc lc R0P.poseidonPermutation select step n state [])).2.2.length

theorem projectedDriver_exact {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Selection (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → QueryProgram S)
    (n : Nat) (state : S) (H : Bytes → State) :
    let run := eval H (countedCampaign dc lc R0P.poseidonPermutation select step n state [])
    eval H (projectedDriver dc lc select step n state) = (run.1, run.2.1) :=
  (countedCampaign_projection dc lc R0P.poseidonPermutation select step H n state []).symm

#print axioms Selection.counted_poseidon
#print axioms countedCampaign_projection
#print axioms countedCampaign_poseidon_step
#print axioms projectedDriver_exact
end AspisE2E.PortH.G1.DriverWork
