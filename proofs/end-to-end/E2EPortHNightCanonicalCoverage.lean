import E2EPortHNightCanonicalCampaign
import E2EPortHNightVerifierLog

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment AspisRefine.Stage2
open AspisRefine.Pool.Combined30
open AspisR1 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

private def recordsOfAnswer {R : Type} :
    (c : ShaCall R) → c.Answer → List (VerifierRecord Unit)
  | .terminal c, answer =>
    match answer.match with
    | .ok (_, log) => verifierRecords (log.drop c.initial.length)
    | _ => []
  | .direct ix infos, answer =>
    match answer.match with
    | .ok (reply, ()) => [.invoke_for_return_data () () ix infos reply]
    | _ => []

def ShaFrame.returnedRecords {R : Type} (f : ShaFrame R) : List (VerifierRecord Unit) :=
  recordsOfAnswer f.call f.answer

/-- Equality of the returned-record stream, in order, across the replacement
of the per-call read programs. Rejected direct calls still contribute their
ABI record. Outer failures retain their call position and return no log. -/
theorem canonicalShaCampaign_returnedRecords {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) (own : ShaHistory) :
    let run := eval H (canonicalShaCampaign dc lc select step n state own)
    let old := eval H (shaCampaign dc lc select step n state own)
    run.2.map ShaFrame.returnedRecords = old.2.map ShaFrame.returnedRecords ∧
    run.2.flatMap ShaFrame.returnedRecords = old.2.flatMap ShaFrame.returnedRecords := by
  intro run old
  let extract : ((c : ShaCall R) ×' (c.Answer × ShaHistory)) → List (VerifierRecord Unit) :=
    fun row => recordsOfAnswer row.1 row.2.1
  have extraction : extract ∘ ShaFrame.visible = @ShaFrame.returnedRecords R := by
    funext f
    rfl
  have h := congrArg (List.map extract) (canonicalShaCampaign_trace dc lc select step H n state own).1
  have eq : run.2.map ShaFrame.returnedRecords = old.2.map ShaFrame.returnedRecords := by
    simpa only [List.map_map, extraction] using h
  refine ⟨eq, ?_⟩
  have flatten (xs : List (ShaFrame R)) :
      (xs.map ShaFrame.returnedRecords).flatten = xs.flatMap ShaFrame.returnedRecords := by
    induction xs with
    | nil => rfl
    | cons f rest ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
  rw [← flatten, ← flatten, eq]

private theorem flatMap_at_frame {A B : Type} (project : A → List B) (frames : List A)
    (round : Nat) (record : B) :
    (frames.flatMap project)[round]? = some record ↔
      ∃ i j f, frames[i]? = some f ∧ (project f)[j]? = some record ∧
        ((frames.take i).flatMap project).length + j = round := by
  induction frames generalizing round with
  | nil =>
    simp
  | cons head tail ih =>
    constructor
    · intro reached
      rw [List.flatMap_cons] at reached
      by_cases h : round < (project head).length
      · rw [List.getElem?_append_left h] at reached
        exact ⟨0, round, head, rfl, reached, Nat.zero_add _⟩
      · have ge := Nat.le_of_not_gt h
        rw [List.getElem?_append_right ge] at reached
        obtain ⟨i, j, f, atFrame, localRecord, index⟩ := (ih _).mp reached
        refine ⟨i + 1, j, f, atFrame, localRecord, ?_⟩
        simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega
    · rintro ⟨i, j, f, atFrame, localRecord, index⟩
      rw [List.flatMap_cons]
      cases i with
      | zero =>
        have eq : head = f := Option.some.inj atFrame
        subst f
        have jEq : j = round := by simpa using index
        rw [← jEq]
        have h : j < (project head).length := by
          by_contra hn
          rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at localRecord
          contradiction
        rw [List.getElem?_append_left h]
        exact localRecord
      | succ i =>
        simp only [List.take_succ_cons, List.flatMap_cons, List.length_append] at index
        rw [List.getElem?_append_right (by omega)]
        exact (ih _).mpr ⟨i, j, f, atFrame, localRecord, by omega⟩

/-- A record's campaign index is the actual preceding record count plus
its local index. Empty frames still occupy a submission position. -/
theorem canonicalShaCampaign_returned_at {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n round : Nat) (state : S) (own : ShaHistory) (record : VerifierRecord Unit) :
    let run := eval H (canonicalShaCampaign dc lc select step n state own)
    (run.2.flatMap ShaFrame.returnedRecords)[round]? = some record ↔
      ∃ i j f, run.2[i]? = some f ∧ f.returnedRecords[j]? = some record ∧
        ((run.2.take i).flatMap ShaFrame.returnedRecords).length + j = round :=
  flatMap_at_frame _ _ _ _

/-- Recover the exact Stage2 request/answer history and ABI reply of an
indexed direct call in the common chronological execution. -/
theorem canonicalShaCampaign_direct_returned {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n i : Nat) (state : S) (own : ShaHistory)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (answer : Result Reply) (issued calls : ShaHistory)
    (atCall : (eval H (canonicalShaCampaign dc lc select step n state own)).2[i]? =
      some ⟨.direct ix infos, answer, issued, calls⟩)
    (reply : Reply) :
    answer = .ok reply ↔
      ∃ owned clock,
        paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
        let stage := eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)
        calls = stage.1 ∧ observedReply ix.program_id stage.2 = .ok reply := by
  have inFrames := List.mem_of_getElem? atCall
  obtain ⟨value, reads⟩ := (canonicalShaCampaign_trace dc lc select step H n state own).2.2 _ inFrames
  have runEq := (ShaCall.canonicalProgram_spec dc lc H (ShaCall.direct (R := R) ix infos)).1
  change answer = (ShaCall.direct (R := R) ix infos).run dc lc H at value
  change calls = (eval H ((ShaCall.direct (R := R) ix infos).canonicalProgram dc lc)).1 at reads
  rw [value, ← runEq, reads]
  exact direct_canonicalProgram_returned_iff (R := R) dc lc H ix infos reply

#print axioms canonicalShaCampaign_returnedRecords
#print axioms canonicalShaCampaign_returned_at
#print axioms canonicalShaCampaign_direct_returned

end AspisE2E.PortH.Night.Sha
