import AspisRR249First
import AspisRR245Count

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round250
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round227 AspisRR.Round228 AspisRR.Round249
attribute [local instance] Classical.propDecidable

/-- A read fresh at entry to a selected verifier pass has a verifier-origin
first reader whose weight is included in the campaign score. -/
theorem selected_pass_fresh_charged {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (pre post : List KBlk)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (lg : (run H (genNK tape C D)).1 = (pre ++ KBlk.sub L inp ok V :: post).flatMap KBlk.log)
    (og : (run H (genNK tape C D)).2.2.1 = (pre ++ KBlk.sub L inp ok V :: post).flatMap KBlk.orig)
    (a : Bytes) (fresh : a ∉ (pre.flatMap KBlk.log ++ L).map Prod.fst)
    (present : a ∈ V.map Prod.fst) :
    ∃ (i : Nat) (u : State),
      (pre.flatMap KBlk.log ++ L ++ V)[i]? = some (a,u) ∧
      (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier ∧
      (∀ j, j < i → ∀ v, (pre.flatMap KBlk.log ++ L ++ V)[j]? ≠ some (a,v)) ∧
      wV ≤ kScore wA wV ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) := by
  let before := pre.flatMap KBlk.log ++ L
  let origins := pre.flatMap KBlk.orig ++ List.replicate L.length VisitTrace.Origin.adversary
  have len : before.length = origins.length := by
    simp only [before, origins, List.length_append, List.length_replicate]
    rw [flat_orig_lengthK]
  have mem : a ∈ (before ++ V).map Prod.fst := by simp [present]
  obtain ⟨i,u,o,read,origin,least⟩ := Round239.first_read_with_origin
    (before ++ V) (origins ++ List.replicate V.length VisitTrace.Origin.verifier)
    (by simp [len]) a mem
  have hi : i < (before ++ V).length := (List.getElem?_eq_some_iff.mp read).1
  have lower : before.length ≤ i := by
    by_contra h
    have hlt : i < before.length := by omega
    have r : before[i]? = some (a,u) := by
      rw [List.getElem?_append_left hlt] at read
      exact read
    exact fresh (List.mem_map.mpr ⟨(a,u), List.mem_of_getElem? r, rfl⟩)
  have ov : o = VisitTrace.Origin.verifier := by
    rw [List.getElem?_append_right (by omega : origins.length ≤ i)] at origin
    have bound : i - origins.length < V.length := by simp only [List.length_append] at hi; omega
    simp [bound] at origin
    exact origin.symm
  subst o
  have hor : (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier := by
    have eq : (run H (genNK tape C D)).2.2.1 =
        (origins ++ List.replicate V.length VisitTrace.Origin.verifier) ++ post.flatMap KBlk.orig := by
      rw [og]; simp [origins, KBlk.orig, List.flatMap_append, List.append_assoc]
    rw [eq, List.getElem?_append_left (by simpa [← len] using hi)]
    exact origin
  have hp : (run H (genNK tape C D)).1 = (before ++ V) ++ post.flatMap KBlk.log := by
    rw [lg]; simp [before, KBlk.log, List.flatMap_append, List.append_assoc]
  have score := genNK_prefix_first_charge tape C D H wA wV hA hV (before ++ V) _ hp a i u _ read hor least
  exact ⟨i,u,read,hor,least,by simpa [wK] using score⟩

/-- Repeating an address contributes twice to a submission-indexed count but
only once to the first-occurrence count. -/
theorem repeated_address_count :
    Round227.fcount (fun x : Nat => x) 0 [] [0, 0] = 1 ∧
    ([0, 0] : List Nat).length = 2 := by
  decide

#print axioms selected_pass_fresh_charged
#print axioms repeated_address_count
end AspisRR.Round250
end
