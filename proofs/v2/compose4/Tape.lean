import compose.Security
import b3replay.FixtureBlobs

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

namespace V2.Compose.Step3
open V2.Sound.RO V2.Sound.RO.Exchange V2.Refine.Fwd8

/-- Entries are stored newest first. The remaining call count indexes
the next key even if the client repeats an earlier request. -/
def requests (z : Trace) : User :=
  fun n _ => if h : n < z.length then z[n].1 else []

private theorem tape_aux {z : Trace} (cache : TraceConsistent z)
    (n : ℕ) (le : n ≤ z.length) :
    ∃ w : Words n, byteRun (requests z) n (z.drop n) w = z := by
  induction n with
  | zero => exact ⟨Fin.elim0,by simp [byteRun]⟩
  | succ n ih =>
    obtain ⟨w,run⟩ := ih (by omega)
    have hn : n < z.length := le
    have reuse : ((z.drop (n+1)).lookup z[n].1).getD z[n].2 = z[n].2 := by
      cases h : (z.drop (n+1)).lookup z[n].1 with
      | none => rfl
      | some d =>
        exact cache (List.mem_of_mem_drop (mem_of_lookup_eq_some h)) (List.getElem_mem hn)
    refine ⟨Fin.cons z[n].2 w,?_⟩
    rw [byteRun]
    simp only [requests,dite_eq_left hn,Fin.cons_zero,Fin.tail_cons,reuse,Prod.mk.eta]
    rw [← List.drop_eq_getElem_cons hn]
    exact run

theorem embed {Q : ℕ} {z : Trace} {H : Bytes → V2.Refine.Block}
    (fits : z.length ≤ Q) (sound : V2.Refine.Rev.TraceSound H z) :
    ∃ full : Trace, ∃ w : Words Q, byteRun (requests full) Q [] w = full ∧
      full.take z.length = z ∧ V2.Refine.Rev.TraceSound H full := by
  let full := z ++ List.replicate (Q - z.length) ([], V2.Refine.value (H []))
  have sz : full.length = Q := by simp only [full,List.length_append,List.length_replicate]; omega
  have same : V2.Refine.Rev.TraceSound H full := by
    intro k d hd
    rcases List.mem_append.mp hd with h | h
    · exact sound k d h
    · obtain ⟨_,e⟩ := List.mem_replicate.mp h
      cases e
      rfl
  have cache : TraceConsistent full := by
    intro k d e hd he
    exact (same k d hd).trans (same k e he).symm
  obtain ⟨w,run⟩ := tape_aux cache Q sz.ge
  rw [List.drop_eq_nil_of_le sz.le] at run
  exact ⟨full,w,run,by simp [full],same⟩

#print axioms embed
end V2.Compose.Step3
