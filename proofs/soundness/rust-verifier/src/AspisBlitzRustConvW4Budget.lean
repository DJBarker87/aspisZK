import AspisBlitzRustConvW4Allocation

set_option autoImplicit false
namespace AspisBlitzRustConvW4

/-- Static request inventory for the S2 verify_unobserved path, in call order.
This data and its arithmetic are separate from the still-open emitted-call-graph
coverage proof. Counts are additional elements on fresh empty vectors. -/
def reservationPlan : List (ReservationElement × Nat) :=
  [(.byte,14759), (.qm31x29,3), (.qm31x6,22), (.qm31x4,22),
   (.qm31,22), (.u64,416), (.qm31x4,26)]

def reservationPayloadTotal : Nat :=
  (reservationPlan.map (fun request => request.1.bytes * request.2)).sum

/-- Exact sum, not a maximum-live-heap or allocator-overhead claim. -/
theorem reservation_payload_total : reservationPayloadTotal = 25015 := by rfl

theorem reservation_each_fits (e : ReservationElement) (n : Nat)
    (member : (e,n) ∈ reservationPlan) : e.bytes * n ≤ 25015 := by
  simp only [reservationPlan,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with h|h|h|h|h|h|h
  all_goals rcases h with ⟨rfl,rfl⟩; decide

/-- Exact proposed owner-adoption row at the static cumulative payload budget.
No theorem here asserts that this row holds. It does not cover implicit Vec or
Box allocations, allocator metadata, alignment, or process memory limits. -/
def ProposedVerifierTryReserveExactSuccess25015 : Prop :=
  TryReserveExactSucceedsUpTo 25015

#check reservation_payload_total
#print axioms reservation_payload_total
#check reservation_each_fits
#print axioms reservation_each_fits
#check ProposedVerifierTryReserveExactSuccess25015
end AspisBlitzRustConvW4

#print Aeneas.Std.Array.clone
#check @Aeneas.Std.List.clone_spec
