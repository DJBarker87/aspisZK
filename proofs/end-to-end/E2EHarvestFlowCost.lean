import E2EHarvestCallFlow
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)


open AspisE2E.HarvestLimit AspisE2E.CampaignConservation


open AspisRefine.Payment AspisRefine AspisE2E.PortH.G3


variable (prep : Prepare) (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (pad : EntryContext)

def promptCount (f : ShaFrame Unit) :=
  (issued (eval H (prep f.call)).2).toList.length

/-- Retain a prompt even if its enclosing call does not return a record.
A later call must keep its own position in the resulting tape. -/
def matchedFrame (f : ShaFrame Unit) : Prop :=
  agrees prep H f ∧
  (eval H (prep f.call)).1.length ≤ 2 * f.call.isPool.toNat ∧
  (f.returnedRecords.map (recordContext dc lc pad)).Sublist
    (issued (eval H (prep f.call)).2).toList

theorem combine_frames (fs : List (ShaFrame Unit))
    (ok : ∀ f ∈ fs, matchedFrame prep dc lc H pad f) :
    let xs := fs.map (frameTick prep)
    ticksCost xs ≤ (fs.map fun f => f.own.length).sum +
      2 * (fs.map fun f => f.call.isPool.toNat).sum ∧
    (entries xs).length = (fs.map (promptCount prep H)).sum ∧
    (receiptContexts dc lc pad fs).Sublist (entries xs) := by
  induction fs with
  | nil => exact ⟨Nat.le_refl _, rfl, .slnil⟩
  | cons f fs ih =>
    obtain ⟨ha,cost,kept⟩ := ok f List.mem_cons_self
    obtain ⟨amount,len,order⟩ := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    have first : entries ((f::fs).map (frameTick prep)) =
        (issued (eval H (prep f.call)).2).toList ++ entries (fs.map (frameTick prep)) := by
      rw [List.map_cons, frameTick_exact prep H f ha]
      simp only [entries, List.filterMap_cons]
      cases issued (eval H (prep f.call)).2 <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [ticksCost, List.map_cons, frameTick_exact prep H f ha,
        List.sum_cons, List.length_append] at amount ⊢
      omega
    · rw [first, List.length_append, len]
      rfl
    · rw [first, receiptContexts, List.flatMap_cons, List.map_append]
      exact kept.append order

theorem compile_frames {S : Type}
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (s : S) (Q B k : Nat) :
    let fs := (eval H (canonicalShaCampaign dc lc select step n s [])).2
    let xs := fs.map (frameTick prep)
    (∀ f ∈ fs, matchedFrame prep dc lc H pad f) →
    (fs.map (fun f => f.own.length)).sum + 2 * (fs.map (fun f => f.call.isPool.toNat)).sum ≤ Q + 11*B →
    (fs.map (promptCount prep H)).sum ≤ k →
    xs = timeline (nextFlow prep select step) H (rustVerdict H) n (s,[]) ∧
    ticksCost xs ≤ Q + 11*B ∧ (entries xs).length ≤ k ∧
    (receiptContexts dc lc pad fs).Sublist (entries xs) := by
  intro fs xs ok sha sub
  obtain ⟨cost,len,retained⟩ := combine_frames prep dc lc H pad fs ok
  exact ⟨flow_alignment prep select step dc lc H n s [] (fun f h => (ok f h).1),
    cost.trans sha, len.trans_le sub, retained⟩

#print axioms combine_frames
#print axioms compile_frames
end AspisE2E.Interactive
