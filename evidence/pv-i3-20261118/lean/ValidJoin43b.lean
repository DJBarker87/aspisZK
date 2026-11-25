import ValidJoin43a

noncomputable section
namespace I3
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- ADDED structural obligation: the exact MaskValidity2Pivot.lean:92-109
interface, including witness/mask balance, terminal decomposition, read
support and padding support/weight. It is not the oracle mask summand. -/
def MaskNoninterference43 {F E B Ch : Type} [Field F] [Field E] [AddCommGroup B]
    {n m nq : ℕ} (pivot : Fin n → Bool)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (bSource : B →+ Columns F n) (T : Columns F n) : Prop :=
  Nonempty (PTOP.MaskValidity2Pivot.MaskNoninterferenceAt pivot terminal c bSource T)

/-- Exact reduction of the all-mask first boundary, via
MaskValidity2Pivot.lean:159-190 (also ConcreteSources2Pivot.lean:173-182). -/
theorem boundary_iff_zero43 {F E A B Ch : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
    (pivot : Fin n → Bool) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (T : Columns F n)
    (hpivot : pivot ∉ c.inactive)
    (added_mask_noninterference43 : MaskNoninterference43 pivot terminal c bSource T) :
    boundaryValid pivot aSource bSource terminal c T ↔
      cube n (fun x => terminal
        ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
          (sourceColumns pivot c.inactive aSource bSource T 0 0))).1) x c.challenge) = 0 := by
  constructor
  · intro h
    exact h 0 0
  · intro hzero
    obtain ⟨h⟩ := added_mask_noninterference43
    exact PTOP.MaskValidity2Pivot.all_masks aSource hpivot h hzero

#print axioms boundary_iff_zero43
end I3
