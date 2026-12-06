import FiniteRestOracle

/-! The common carrier covers complete observer programs as well as statement
carriers. All query-answer branches are included symbolically; arbitrary outside
answers therefore cannot influence an actual supported program's result. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.FiniteLaw
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold PTOP.PrivacyGame PTOP.PrivacyGame.Chain
variable {R Q A Z : Type} [Fintype A]

def programCarrier (L : Law R) (U : R → Finset Q) (p : R → Program Q A Z) : Finset Q :=
  carrier L (fun r => U r ∪ addresses (p r))

theorem programCarrier_source (L : Law R) (U : R → Finset Q) (p : R → Program Q A Z)
    (r : R) (hr : r ∈ support L) : U r ⊆ programCarrier L U p := by
  intro q hq
  exact subset_carrier L _ r hr (Finset.mem_union_left _ hq)

theorem programCarrier_queries (L : Law R) (U : R → Finset Q) (p : R → Program Q A Z)
    (r : R) (hr : r ∈ support L) : addresses (p r) ⊆ programCarrier L U p := by
  intro q hq
  exact subset_carrier L _ r hr (Finset.mem_union_right _ hq)

/-- One complete program result is independent of every answer outside the
common carrier. This includes function-valued continuation receipts. -/
theorem programCarrier_exact (L : Law R) (U : R → Finset Q) (p : R → Program Q A Z)
    (r : R) (hr : r ∈ support L) (fixed H : Q → A) :
    evalProgram (extendTable (programCarrier L U p) fixed (fun q => H q.val)) (p r) =
      evalProgram H (p r) := by
  apply supported_congr (addresses (p r)) (p r) (supported_addresses (p r))
  intro q hq
  exact extendTable_inside (programCarrier L U p) fixed (fun q => H q.val)
    ⟨q,programCarrier_queries L U p r hr hq⟩

/-- Oracle-law splitting with source and full-program coverage supplied by
construction, not by an assumed agreement of sampled outside answers. -/
theorem programCarrier_split (L : Law R) (U : R → Finset Q) (p : R → Program Q A Z)
    (fixed : Q → A) (test : R → (Q → A) → ℚ) :
    average (fun table : ↥(programCarrier L U p) → A =>
      expectation L (fun r => test r (extendTable (programCarrier L U p) fixed table))) =
    expectation L (fun r => average (fun outside : Outside (programCarrier L U p) (U r) → A =>
      average (fun inside : ↥(U r) → A =>
        test r (extendTable (U r) (outsideTable (programCarrier L U p) (U r) fixed outside) inside)))) :=
  expectation_split L U _ (programCarrier_source L U p) fixed test

end ManySpend.FiniteLaw
end
#print axioms ManySpend.FiniteLaw.programCarrier_exact
#print axioms ManySpend.FiniteLaw.programCarrier_split
