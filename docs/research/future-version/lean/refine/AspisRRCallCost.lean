import AspisRRComposition

/-! Arithmetic projection of the cited digest inventory. These are bounds on
an explicit ledger, not a refinement of the emitted prover or its retry loop.
The source obligations for filling this ledger remain named in the record. -/
set_option autoImplicit false
namespace AspisRR.CallCost

/-- Producer, sampler refills, conservative full publication finish, and
one reservation-hash allowance, charged at EVERY entered attempt. -/
def attemptEnvelope (maskRefills dRefills : Nat) : Nat :=
  12*262144 + 118 + maskRefills + dRefills + 1526 + 1

/-- Source-reading candidate only; not the value of the endpoint's c_P. -/
def proverEnvelope : Nat := 8 * 3225197

theorem refill_projection (maskCells maskRefills dRefills : Nat)
    (cells : maskCells ≤ 16*1024)
    (mask : maskRefills ≤ 2*(maskCells+18432))
    (d : dRefills ≤ 8192) :
    attemptEnvelope maskRefills dRefills ≤ 3225197 := by
  unfold attemptEnvelope
  omega

theorem ledger_sum (costs : List Nat) (cap : Nat)
    (bounded : ∀ c ∈ costs, c ≤ cap) : costs.sum ≤ costs.length*cap := by
  induction costs with
  | nil => simp
  | cons c cs ih =>
    have hc := bounded c (by simp)
    have hs := ih (fun a ha => bounded a (by simp [ha]))
    simp only [List.sum_cons, List.length_cons]
    nlinarith

/-- At most eight ledger entries, each bounded by the per-attempt envelope.
Neither the source eight-attempt cap nor source ledger correspondence is
assumed proved by this generic arithmetic statement. -/
theorem eight_attempt_projection (costs : List Nat)
    (attempts : costs.length ≤ 8)
    (perAttempt : ∀ c ∈ costs, c ≤ 3225197) :
    costs.sum ≤ proverEnvelope := by
  have hs := ledger_sum costs 3225197 perAttempt
  unfold proverEnvelope
  nlinarith

theorem proverEnvelope_value : proverEnvelope = 25801576 := by
  norm_num [proverEnvelope]

#check @refill_projection
#print axioms refill_projection
#check @ledger_sum
#print axioms ledger_sum
#check @eight_attempt_projection
#print axioms eight_attempt_projection
#check @proverEnvelope_value
#print axioms proverEnvelope_value
end AspisRR.CallCost
