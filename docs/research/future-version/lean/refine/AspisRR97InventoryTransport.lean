import AspisRR97CutTransport

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round97
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace

/-- Available' depends on call data, not the continuation log. The cut
coordinate is retained, including repeated calls. -/
theorem available_extend (calls : List (Invocation SRun)) (tail : List (Bytes × State))
    (cut : Nat) (id : CommitmentId) (position : Nat) :
    Round69.Available' (calls.map (extendCall tail)) cut id position ↔
      Round69.Available' calls cut id position := by
  constructor
  · rintro ⟨k,w,l,bound,hit,visible,li,lp⟩
    rw [List.getElem?_map] at hit
    cases read : calls[k]? with
    | none => simp [read] at hit
    | some v =>
      have eq : extendCall tail v = w := by simpa [read] using hit
      subst w
      exact ⟨k,v,l,bound,read,visible,li,lp⟩
  · rintro ⟨k,v,l,bound,hit,visible,li,lp⟩
    exact ⟨k,extendCall tail v,l,bound,by simp [List.getElem?_map,hit],visible,li,lp⟩

/-- Exact inventory congruence, at every cut, without a freshness assumption. -/
theorem inventory_extend (calls : List (Invocation SRun)) (tail : List (Bytes × State))
    (cut : Nat) (id : CommitmentId) :
    Round69.openedPositions (calls.map (extendCall tail)) cut id =
      Round69.openedPositions calls cut id := by
  ext position
  rw [← Round69.available_exact,← Round69.available_exact,available_extend]

theorem opened_extend (f : Round72.QueryCut) (tail : List (Bytes × State))
    (id : CommitmentId) (kind : Nat) :
    Round73.opened (extendCut tail f) (id,kind) = Round73.opened f (id,kind) := by
  unfold Round73.opened
  simp only [extendCut,List.length_map,inventory_extend]

/-- A root publication before a game cut is the SAME publication before
its transported experiment cut, in both directions. -/
theorem publication_extend (f : Round72.QueryCut) (tail : List (Bytes × State)) (root : State) :
    (∃ w ∈ (extendCut tail f).beforeCalls,
      root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ↔
    (∃ w ∈ f.beforeCalls,
      root ∈ (Round47.drawn w.publicInput w.history w.call).roots) := by
  simp only [extendCut,List.mem_map]
  constructor
  · rintro ⟨w,⟨v,mem,eq⟩,drawn⟩
    subst w
    exact ⟨v,mem,drawn⟩
  · rintro ⟨v,mem,drawn⟩
    exact ⟨extendCall tail v,⟨v,mem,rfl⟩,drawn⟩

#print axioms available_extend
#print axioms inventory_extend
#print axioms opened_extend
#print axioms publication_extend
end AspisRR.Round97
end
