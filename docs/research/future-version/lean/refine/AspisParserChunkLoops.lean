import AspisX1.Funs
import AspisParserRanges
import AspisParserBytes

/-! Accepted-run invariants of the pinned chunk loops. These characterize
emitted decoder success; they do not assume or establish byte-codec fidelity. -/
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- Pinned `check_values` loop accepts exactly when each reached QM31 reader
returns `some`. This includes arbitrary chunk lists and short/erroring chunks. -/
theorem check_values_loop_accepts
    (chunks : List (Slice U8)) (remainder : Slice U8) :
    compact.check_values_loop ⟨chunks,remainder⟩ = .ok (.Ok ()) ↔
      ∀ c ∈ chunks, ∃ x, aspis_core.field.QM31.from_le_bytes c = .ok (some x) := by
  induction chunks with
  | nil =>
    unfold compact.check_values_loop
    rw [loop.eq_1]
    simp [compact.check_values_loop.body, core.slice.iter.IteratorChunksExact.next]
  | cons c cs ih =>
    unfold compact.check_values_loop
    rw [loop.eq_1]
    simp only [compact.check_values_loop.body, core.slice.iter.IteratorChunksExact.next,
      bind_ok]
    try dsimp only
    cases hr : aspis_core.field.QM31.from_le_bytes c with
    | vis e k => simp [hr]
    | div => simp [hr]
    | ret o =>
      cases o with
      | none => simp [hr]
      | some x =>
        simp [hr]
        change compact.check_values_loop ⟨cs,remainder⟩ = .ok (.Ok ()) ↔ _
        rw [ih]

/-- With `k=false` as in pinned canonical_scan, the echeck loop accepts
exactly when every wide-field reader succeeds. -/
theorem echeck_loop_false_accepts
    (chunks : List (Slice U8)) (remainder : Slice U8) :
    verifier.echeck_loop ⟨chunks,remainder⟩ false = .ok (.Ok ()) ↔
      ∀ c ∈ chunks, ∃ x,
        aspis_core.field.wide_exact.WideExact.from_le_bytes c = .ok (some x) := by
  induction chunks with
  | nil =>
    unfold verifier.echeck_loop
    rw [loop.eq_1]
    simp [verifier.echeck_loop.body, core.slice.iter.IteratorChunksExact.next]
  | cons c cs ih =>
    unfold verifier.echeck_loop
    rw [loop.eq_1]
    simp only [verifier.echeck_loop.body, core.slice.iter.IteratorChunksExact.next,
      bind_ok]
    try dsimp only
    cases hr : aspis_core.field.wide_exact.WideExact.from_le_bytes c with
    | vis e k => simp [hr]
    | div => simp [hr]
    | ret o =>
      cases o with
      | none => simp [hr]
      | some x =>
        simp [hr]
        change verifier.echeck_loop ⟨cs,remainder⟩ false = .ok (.Ok ()) ↔ _
        rw [ih]

#print axioms check_values_loop_accepts
#print axioms echeck_loop_false_accepts
end AspisRefine.Parser
