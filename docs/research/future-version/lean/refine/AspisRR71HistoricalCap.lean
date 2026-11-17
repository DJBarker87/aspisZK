import AspisRR70AcceptedCarrier

/-! The brief's fixed honest-call source envelope is stated syntactically:
at most 22*3 opening events in the entire returned run, including refused
work and internal retries. This is not inferred from S2+'s ADDRESS bound.
Its client attachment and W-INSTANCE-OWNERSHIP remain source obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round71
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- All opening occurrences, before the saved-observer filter. -/
def openings (r : SRun) : List Leaf :=
  r.erase.events.filterMap fun e => match e with | .opening l => some l | _ => none

/-- Syntactic source-envelope precondition named in obligation 7. Counts
occurrences, not distinct addresses, and imposes no instance/root agreement. -/
def OpeningBudget (r : SRun) : Prop := (openings r).length ≤ 22*3

def positions (v : Invocation SRun) (id : CommitmentId) : Finset Nat :=
  ((Round58.visibleLeaves v.publicInput v.history v.call).filter
    (fun l => l.instanceId = id)).toFinset.image Leaf.position

def traceAt (calls : List (Invocation SRun)) (i : Nat) : AspisRR.Repaired.CompletionTrace :=
  match calls[i]? with
  | none => []
  | some v => Round47.trace v.publicInput v.history v.call

def positionsAt (calls : List (Invocation SRun)) (id : CommitmentId) (i : Nat) : Finset Nat :=
  match calls[i]? with | none => ∅ | some v => positions v id

/-- Exactly Round42's saving-call occurrence count, clipped at this cut.
Private saves count; an opening without a save cannot contribute. -/
def savingCalls (calls : List (Invocation SRun)) (cut : Nat) (id : CommitmentId) : Finset Nat :=
  Round42.savingCalls (Finset.range (min cut calls.length)) (traceAt calls) id

def k (calls : List (Invocation SRun)) (cut : Nat) (id : CommitmentId) : Nat :=
  (savingCalls calls cut id).card

theorem position_mem (v : Invocation SRun) (id : CommitmentId) (p : Nat) :
    p ∈ positions v id ↔ ∃ l, Round56.Visible v l ∧ l.instanceId = id ∧ l.position = p := by
  simp only [positions,Finset.mem_image,List.mem_toFinset,List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨l,⟨vis,hi⟩,hp⟩
    exact ⟨l,(Round58.visible_exact _ _ _ l).mp vis,hi,hp⟩
  · rintro ⟨l,vis,hi,hp⟩
    exact ⟨l,⟨(Round58.visible_exact _ _ _ l).mpr vis,hi⟩,hp⟩

theorem per_call_positions (v : Invocation SRun) (id : CommitmentId)
    (budget : OpeningBudget v.call.privateRun) : (positions v id).card ≤ 66 := by
  calc
    _ ≤ ((Round58.visibleLeaves v.publicInput v.history v.call).filter
        (fun l => l.instanceId = id)).toFinset.card := Finset.card_image_le
    _ ≤ ((Round58.visibleLeaves v.publicInput v.history v.call).filter
        (fun l => l.instanceId = id)).length := List.toFinset_card_le _
    _ ≤ (Round58.visibleLeaves v.publicInput v.history v.call).length := List.length_filter_le _ _
    _ ≤ (openings v.call.privateRun).length := List.length_filter_le _ _
    _ ≤ 66 := budget

/-- Uniform across kinds; kind 2 pays its four raw preimages. -/
theorem per_call_raw (v : Invocation SRun) (id : CommitmentId) (kind : Nat)
    (budget : OpeningBudget v.call.privateRun) :
    (Round70.pullback kind (positions v id)).card ≤ 264 := by
  have h := Round70.pullback_card kind (positions v id)
  have b := per_call_positions v id budget
  split_ifs at h <;> omega

/-- Exact union, preserving repeated calls/roots, all kinds and refused work.
No metadata association, uniqueness or successful-reply premise is needed. -/
theorem union_exact (calls : List (Invocation SRun)) (cut : Nat) (id : CommitmentId) :
    Round69.openedPositions calls cut id =
      (savingCalls calls cut id).biUnion (positionsAt calls id) := by
  ext p
  rw [← Round69.available_exact]
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨i,v,l,prior,hit,vis,hi,hp⟩
    have ilt : i < calls.length := List.getElem?_eq_some_iff.mp hit |>.1
    refine ⟨i,?_,?_⟩
    · simp only [savingCalls,Round42.savingCalls,Finset.mem_filter,Finset.mem_range]
      refine ⟨by omega,?_⟩
      rw [traceAt,hit]
      exact ⟨l.root,l.position,l.label,by simpa only [Leaf.saved,hi] using vis.2.2⟩
    · rw [positionsAt,hit,position_mem]
      exact ⟨l,vis,hi,hp⟩
  · rintro ⟨i,mem,hp⟩
    have prior : i < min cut calls.length := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
    have ilt : i < calls.length := by omega
    let v := calls[i]
    have hit : calls[i]? = some v := by simp [v]
    rw [positionsAt,hit,position_mem] at hp
    obtain ⟨l,vis,hi,hp⟩ := hp
    exact ⟨i,v,l,by omega,hit,vis,hi,hp⟩

/-- Pullback commutes with the union on the actual raw carrier. -/
theorem raw_union_exact (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (kind : Nat) :
    Round70.pullback kind (Round69.openedPositions calls cut id) =
      (savingCalls calls cut id).biUnion
        (fun i => Round70.pullback kind (positionsAt calls id i)) := by
  rw [union_exact]
  ext u
  simp [Round70.pullback]

/-- m <= 264*k, with k the SAME actual saving-call count as Round42.
The only source envelope is a count of syntactic opening occurrences. -/
theorem historical_cap (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (kind : Nat)
    (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun) :
    (Round70.pullback kind (Round69.openedPositions calls cut id)).card ≤
      264 * k calls cut id := by
  rw [raw_union_exact]
  calc
    _ ≤ ∑ i ∈ savingCalls calls cut id,
        (Round70.pullback kind (positionsAt calls id i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ savingCalls calls cut id, 264 := by
      apply Finset.sum_le_sum
      intro i mem
      have ilt : i < calls.length := by
        have h : i < min cut calls.length := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
        omega
      let v := calls[i]
      have hit : calls[i]? = some v := by simp [v]
      rw [positionsAt,hit]
      exact per_call_raw v id kind (budget v (List.mem_of_getElem? hit))
    _ = 264 * k calls cut id := by simp [k,Nat.mul_comm]

/-- Direct input to obligation 9's unchanged counting kernel. No Q22 law. -/
theorem historical_counting (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (kind : Nat)
    (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun) :
    ((AspisRR.RootCoverage.covered 22
      (Round70.pullback kind (Round69.openedPositions calls cut id))).card : ℚ) /
      (AspisRR.RootCoverage.choices (Pos := Round70.Raw) 22).card ≤
        Round44.coverage (k calls cut id) :=
  Round44.coverage_le _ _ (historical_cap calls cut id kind budget)

/-- Numeric policies are implications, not wallet source discharge. -/
theorem policy_cap (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (kind K : Nat)
    (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun)
    (ownership : k calls cut id ≤ K) :
    (Round70.pullback kind (Round69.openedPositions calls cut id)).card ≤ 264*K :=
  (historical_cap calls cut id kind budget).trans (Nat.mul_le_mul_left 264 ownership)

theorem query42 (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (kind : Nat)
    (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun)
    (ownership : k calls cut id ≤ 42) :
    (Round70.pullback kind (Round69.openedPositions calls cut id)).card ≤ 11088 :=
  policy_cap calls cut id kind 42 budget ownership

theorem target8 (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (kind : Nat)
    (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun)
    (ownership : k calls cut id ≤ 8) :
    (Round70.pullback kind (Round69.openedPositions calls cut id)).card ≤ 2112 :=
  policy_cap calls cut id kind 8 budget ownership

#print axioms position_mem
#print axioms per_call_positions
#print axioms per_call_raw
#print axioms union_exact
#print axioms raw_union_exact
#print axioms historical_cap
#print axioms historical_counting
#print axioms policy_cap
#print axioms query42
#print axioms target8
end AspisRR.Round71
end
