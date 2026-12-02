import V1SemanticPath
import AspisPrivacyCertificate63_68au

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] wideIndex68

theorem pairs_cons_path (n L : Nat) (s v u : State) (ps : List Pair5)
    (tail : PPath (pairsCode5 n v) L ps) :
    PPath (pairsCode5 (n+1) s) (L+2) (⟨s,u,v⟩::ps) := by
  unfold pairsCode5
  apply PPath.ask
  apply PPath.ask
  simpa only [Nat.add_zero] using PPath_bind44 (f := fun ps => .done (⟨s,u,v⟩::ps)) tail (PPath.done (⟨s,u,v⟩::ps))

/-- The native scanner has a full successful answer path from EVERY state
and payload. This proves syntactic occurrence coverage, not Hash consistency. -/
theorem query_success_path (s : State) (payload : Bytes) :
    ∃ q, PPath (queryCode5 s payload) 17 q ∧
      ∃ qs selected, q.outcome = .accepted qs selected := by
  let H : Hash := fun _ => 0
  let ps := pairsAnswers5 H 5 0
  have tail : PPath (pairsCode5 5 0) 10 ps := by
    have h := ppath_eval44 H (pairsCode5 5 0)
    simpa only [pairsCode5_eval,pairsReads5_length,pairsAnswers5_length] using h
  let p0 : Pair5 := ⟨0,wideIndex68 0,0⟩
  let p1 : Pair5 := ⟨0,wideIndex68 2,0⟩
  let p2 : Pair5 := ⟨0,wideIndex68 4,0⟩
  have hp := pairs_cons_path 7 14 0 0 (wideIndex68 0) (p1::p2::ps)
    (pairs_cons_path 6 12 0 0 (wideIndex68 2) (p2::ps)
      (pairs_cons_path 5 10 0 0 (wideIndex68 4) ps tail))
  let q : QueryReceipt5 := ⟨s,payload,0,p0::p1::p2::ps⟩
  refine ⟨q,?_,?_⟩
  · unfold queryCode5
    apply PPath.ask
    simpa only [Nat.add_zero] using PPath_bind44 (f := fun ps => .done (⟨s,payload,0,ps⟩ : QueryReceipt5)) hp (PPath.done q)
  · obtain ⟨qs,hq⟩ := scanPairs_wide_success68 0 (by norm_num) p0 p1 p2 ps 0 rfl rfl rfl
    exact ⟨qs,0,hq⟩

#print axioms pairs_cons_path
#print axioms query_success_path
end V1Close
