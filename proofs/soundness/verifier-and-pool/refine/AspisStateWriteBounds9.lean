import AspisStateWriteExclusion8
import AspisMarkerWriteFold33

/-! Status: target not yet established. WRITE bounds at physical predecessors.
EntryOwner8 and RuntimeAtomic6 are named UNADOPTED hypotheses, unused here.
CheckedWrites9 is an OUTPUT of source inversion, never a root trust premise. -/
noncomputable section
namespace AspisRefine.State.Fold9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31

/-- Every WRITE has its source success and all three boundary bounds at its
own physical predecessor. The recursive state is the previous WRITE's post. -/
def CheckedWrites9 {R : Type} (post : WriteDataPostState)
    (before : PhysicalAccountState) : List (Entry R) → Prop
  | [] => True
  | .WRITE a start stop bytes answer :: rest =>
      answer = .Ok () ∧ start.val ≤ stop.val ∧
      stop.val - start.val = bytes.val.length ∧
      stop.val ≤ (before a.key).copied_data.deref.val.length ∧
      account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) ∧
      CheckedWrites9 post (post a start stop bytes before) rest
  | _ => False

theorem checked_singleton9 {R : Type}
    (post : WriteDataPostState) (before : PhysicalAccountState)
    (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8) (len : Usize)
    (length : len.val = (before a.key).copied_data.deref.val.length)
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true)
    (success : account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) :
    CheckedWrites9 (R := R) post before [.WRITE a start stop bytes (.Ok ())] := by
  obtain ⟨hs,hz,he⟩ := write_range_checked len start stop (Slice.len bytes) fit
  exact ⟨rfl,hs,by simpa using hz,by simpa only [length] using he,success,trivial⟩

/-- Checked writes preserve lengths even when account positions alias. -/
theorem checked_writes_fields9 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (post : WriteDataPostState) (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState) (log : List (Entry R))
    (checked : CheckedWrites9 post before log) :
    ∀ key, (fold u s v post before log key).copied_owner = (before key).copied_owner ∧
      (fold u s v post before log key).copied_data.deref.val.length =
        (before key).copied_data.deref.val.length := by
  induction log generalizing before with
  | nil => intro key; exact ⟨rfl,rfl⟩
  | cons entry rest ih =>
    cases entry with
    | pool _ => exact False.elim checked
    | verifier _ => exact False.elim checked
    | WRITE a start stop bytes answer =>
      obtain ⟨ha,hs,hz,he,success,tail⟩ := checked
      have fields := MarkerSize32.write_fields post boundary a start stop bytes before hs hz he success
      intro key
      have next := ih (post a start stop bytes before) tail key
      exact ⟨next.1.trans (fields key).1,next.2.trans (fields key).2⟩

/-- A caller can inspect any individual occurrence at the actual ordered fold
predecessor, rather than a root-entry state substituted for that predecessor. -/
theorem checked_write_predecessor9 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (post : WriteDataPostState) (before : PhysicalAccountState)
    (prior suffix : List (Entry R)) (a : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (checked : CheckedWrites9 post before (prior ++ .WRITE a start stop bytes answer :: suffix)) :
    answer = .Ok () ∧ start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
    stop.val ≤ (fold u s v post before prior a.key).copied_data.deref.val.length ∧
    account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) := by
  induction prior generalizing before with
  | nil => exact ⟨checked.1,checked.2.1,checked.2.2.1,checked.2.2.2.1,checked.2.2.2.2.1⟩
  | cons entry rest ih =>
    cases entry with
    | pool _ => exact False.elim checked
    | verifier _ => exact False.elim checked
    | WRITE a' start' stop' bytes' answer' =>
      exact ih (post a' start' stop' bytes' before) checked.2.2.2.2.2

/-- All root-page variants, including both append WRITEs, are checked against
their successive physical states. No key-distinctness assumption is needed. -/
theorem rootWrites_checked9 {R : Type}
    (post : WriteDataPostState) (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState) (page : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (len : Usize)
    (length : len.val = (before page.key).copied_data.deref.val.length)
    (fit : pair_forest.root_page_write_fits_v1 pw len = .ok true)
    (initial out : List (Entry R))
    (h : rootWrites page pw initial = .ok (.Ok (),out)) :
    ∃ suffix, out = initial ++ suffix ∧ CheckedWrites9 post before suffix := by
  cases pw with
  | TwoRootPrefix bytes =>
    simp only [pair_forest.root_page_write_fits_v1,root_prefix_sizes.2,Aeneas.Std.lift,bind_ok] at fit
    unfold rootWrites write emit at h
    simp only [root_prefix_sizes.2,Aeneas.Std.lift,bind_ok] at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      cases he
      try casesm* Unit
      refine ⟨_,rfl,checked_singleton9 post before page 0#usize 128#usize _ len length fit ?_⟩
      assumption
  | OneRootPrefix bytes =>
    simp only [pair_forest.root_page_write_fits_v1,root_prefix_sizes.1,Aeneas.Std.lift,bind_ok] at fit
    unfold rootWrites write emit at h
    simp only [root_prefix_sizes.1,Aeneas.Std.lift,bind_ok] at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      cases he
      try casesm* Unit
      refine ⟨_,rfl,checked_singleton9 post before page 0#usize 96#usize _ len length fit ?_⟩
      assumption
  | AppendOne a =>
    simp only [pair_forest.root_page_write_fits_v1,Aeneas.Std.lift,bind_ok] at fit
    obtain ⟨b,hfirst,fit⟩ := bind_ok_inv _ _ _ fit
    cases b with
    | false => simp at fit
    | true =>
      simp only [ite_true] at fit
      unfold rootWrites write emit at h
      simp only [Aeneas.Std.lift,bind_ok] at h
      trace_steps h
      all_goals
        have he := Result.ok_injective h
        cases he
        try casesm* Unit
        have first : account_write.write_account_data_v1 page a.root_start a.root_end
          (Array.to_slice a.root_bytes) = .ok (.Ok ()) := by assumption
        have second : account_write.write_account_data_v1 page a.filled_start a.filled_end
          (Array.to_slice a.filled_bytes) = .ok (.Ok ()) := by assumption
        have preserve := (checked_write_physical post boundary page a.root_start a.root_end
          (Array.to_slice a.root_bytes) before len length hfirst first).1
        have nextLength : len.val =
          (post page a.root_start a.root_end (Array.to_slice a.root_bytes) before page.key).copied_data.deref.val.length :=
          length.trans (preserve page.key).symm
        have c1 := checked_singleton9 (R := R) post before page a.root_start a.root_end _ len length hfirst first
        have c2 := checked_singleton9 (R := R) post _ page a.filled_start a.filled_end _ len nextLength fit second
        refine ⟨[.WRITE page a.root_start a.root_end (Array.to_slice a.root_bytes) (.Ok ()),
          .WRITE page a.filled_start a.filled_end (Array.to_slice a.filled_bytes) (.Ok ())],?_,
          c1.1,c1.2.1,c1.2.2.1,c1.2.2.2.1,c1.2.2.2.2.1,c2⟩
        simp only [List.append_assoc,List.cons_append,List.nil_append]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checked_write_predecessor9
#check @rootWrites_checked9
#print axioms checked_singleton9
#print axioms checked_writes_fields9
#print axioms checked_write_predecessor9
#print axioms rootWrites_checked9
end AspisRefine.State.Fold9
end
