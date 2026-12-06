import ComposeInterface21P

/-! Named envelope from the existing, selected call-capacity proof. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend.Capacity
open PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- All eight native attempts, every rejection candidate included. -/
def providerReadCap : Nat := N_call

theorem providerReadCap_eq : providerReadCap = 28423216 := call_capacity_numbers.2

theorem providerReadCap_origin :
    providerReadCap = 8 * (N3 + 36 + 4 * 2^18 + 32) := rfl

/-- Chronological reads, on every table and every early-exit path. -/
theorem native_read_envelope {C D : Type} (H : Bytes → State)
    (s : CallInputs21 C D) (store : Store) :
    (eval H (honestCallGuarded21 s store)).1.length ≤ providerReadCap := by
  rw [providerReadCap_eq]
  exact (read_counts21 H s store).2

/-- Bound for the sum of reads of any list of later native calls. The calls
may have different adaptively reached inputs/stores; only the envelope matters. -/
theorem continuation_envelope (reads : List Nat)
    (h : ∀ q ∈ reads, q ≤ providerReadCap) : reads.sum ≤ reads.length * providerReadCap := by
  induction reads with
  | nil => simp
  | cons q qs ih =>
    have hq := h q (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end ManySpend.Capacity
end
#print axioms ManySpend.Capacity.providerReadCap_eq
#print axioms ManySpend.Capacity.providerReadCap_origin
#print axioms ManySpend.Capacity.native_read_envelope
#print axioms ManySpend.Capacity.continuation_envelope
