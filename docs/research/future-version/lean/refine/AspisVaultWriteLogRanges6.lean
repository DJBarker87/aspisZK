import AspisVaultWriteFacts6
import AspisPoolRootWritePhysical

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
open AspisRefine.State.Log5

/-- A source-level range witness. The supplying source length is retained;
this does not assert its equality to an arbitrary physical state. -/
def Checked (len start stop : Usize) (bytes : Slice U8) : Prop :=
  start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧ stop.val ≤ len.val

/-- All page WRITE occurrences, including BOTH AppendOne writes. -/
theorem page_log_ranges {R : Type}
    (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
    (len : Usize) (initial out : List (Entry R))
    (fit : pair_forest.root_page_write_fits_v1 pw len = .ok true)
    (h : rootWrites page pw initial = .ok (.Ok (),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
      .WRITE a start stop bytes answer ∈ initial ∨
        (a = page ∧ Checked len start stop bytes ∧ answer = .Ok () ∧
          account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals unfold pair_forest.root_page_write_fits_v1 at fit
  all_goals simp only [Aeneas.Std.lift, bind_ok, root_prefix_sizes.1, root_prefix_sizes.2] at h fit
  all_goals trace_steps h
  all_goals trace_steps fit
  all_goals
    try casesm* Unit
    have he := Result.ok_injective h
    cases he
    simp only [List.append_assoc] at *
    intro a start stop bytes answer member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with old | added
    · exact Or.inl old
    · right
      first
      | (cases added; exact ⟨rfl,range_facts _ _ _ _ (by assumption),rfl,by assumption⟩)
      | (rcases added with added | added <;> cases added <;>
          exact ⟨rfl,range_facts _ _ _ _ (by assumption),rfl,by assumption⟩)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @page_log_ranges
#print axioms page_log_ranges
end AspisRefine.Pool.VaultConfig.Write6
end
