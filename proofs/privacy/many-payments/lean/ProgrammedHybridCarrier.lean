import ProgrammedCampaignCarrier

/-! One finite table covers all candidate carriers and every full campaign
receipt at every hybrid index. The source union is a typing construction and
is formed over finite law support before sampling any oracle answers. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.CampaignCarrier
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.FiniteTree ManySpend.FiniteLaw
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R J : Type}
variable [Fintype A] [Fintype J]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

 def hybridCarrier (L : Law R) (U : J → R → Finset Q)
    (modes : J → Nat → World) (draw : R → Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) : Finset Q :=
  carrier L (fun r => (Finset.univ : Finset J).biUnion (fun j =>
    U j r ∪ addresses (program RP E (fun _ => modes j) draw C c r)))

 theorem hybridCarrier_source (L : Law R) (U : J → R → Finset Q)
    (modes : J → Nat → World) (draw : R → Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (r : R) (hr : r ∈ support L) (j : J) :
    U j r ⊆ hybridCarrier RP E L U modes draw C c := by
  intro q hq
  apply subset_carrier L _ r hr
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_union_left _ hq⟩

 theorem hybridCarrier_queries (L : Law R) (U : J → R → Finset Q)
    (modes : J → Nat → World) (draw : R → Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (r : R) (hr : r ∈ support L) (j : J) :
    addresses (program RP E (fun _ => modes j) draw C c r) ⊆ hybridCarrier RP E L U modes draw C c := by
  intro q hq
  apply subset_carrier L _ r hr
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_union_right _ hq⟩

 theorem hybrid_receipt_restrict (L : Law R) (U : J → R → Finset Q)
    (modes : J → Nat → World) (draw : R → Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (r : R) (hr : r ∈ support L) (j : J) (fixed H : Q → A) :
    let D := hybridCarrier RP E L U modes draw C c
    let restricted := extendTable D fixed (fun q => H q.val)
    (pscheduled RP E (modes j) {draw r with oracle := restricted} C c
      RP.base.initial RP.base.simInitial 0 0 0).runFrom restricted OracleState.empty =
    (pscheduled RP E (modes j) {draw r with oracle := H} C c
      RP.base.initial RP.base.simInitial 0 0 0).runFrom H OracleState.empty := by
  dsimp only
  conv_lhs => rw [scheduled_oracle]
  conv_rhs => rw [scheduled_oracle]
  have exactProgram : evalProgram
      (extendTable (hybridCarrier RP E L U modes draw C c) fixed (fun q => H q.val))
      (program RP E (fun _ => modes j) draw C c r) =
      evalProgram H (program RP E (fun _ => modes j) draw C c r) := by
    apply supported_congr _ _ (supported_addresses _)
    intro q hq
    exact extendTable_inside _ fixed (fun q => H q.val)
      ⟨q,hybridCarrier_queries RP E L U modes draw C c r hr j hq⟩
  simpa only [program,fold_run] using exactProgram

end ManySpend.CampaignCarrier
end
#print axioms ManySpend.CampaignCarrier.hybridCarrier_source
#print axioms ManySpend.CampaignCarrier.hybrid_receipt_restrict
