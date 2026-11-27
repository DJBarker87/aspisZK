import ValidJoin43b
noncomputable section
namespace I3
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- With the ADDED structural noninterference at each clear passing challenge,
the actual validClear is equivalent to precisely the zero-mask cube statement.
The required pivot exclusion follows from specPassT. -/
theorem valid_clear_iff_zero43 {F E A B Ch C : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : C → Public F E Ch n m nq) (clear : C → Prop) (W : C → Columns F n)
    (added_mask_noninterference43 : ∀ i, clear i →
      specPassT pivot base aSource bSource (issued i) bTyped →
      MaskNoninterference43 pivot terminal (issued i) bSource (W i)) :
    PTOP.CausalWitness20V.validClear pivot base aSource bSource terminal bTyped issued clear W ↔
      ∀ i, clear i → specPassT pivot base aSource bSource (issued i) bTyped →
        cube n (fun x => terminal
          ((traceClaims (row25 (extraCoefficients (issued i).order (issued i).first) (issued i).shift x
            (sourceColumns pivot (issued i).inactive aSource bSource (W i) 0 0))).1) x (issued i).challenge) = 0 := by
  constructor
  · intro hv i hc hp
    exact (hv i hc hp) 0 0
  · intro hz i hc hp
    have hpivot : pivot ∉ (issued i).inactive := by
      rcases hp with ⟨_, _, _, hgeo, _⟩
      exact hgeo.1
    exact (boundary_iff_zero43 pivot aSource bSource terminal (issued i) (W i)
      hpivot (added_mask_noninterference43 i hc hp)).2 (hz i hc hp)

#print axioms valid_clear_iff_zero43
end I3
