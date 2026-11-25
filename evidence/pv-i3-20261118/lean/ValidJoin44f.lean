import ValidJoin44a

noncomputable section
namespace I3
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- Zero masks require only witness balance, not MaskNoninterference43.
This is a view identity for every list point, so it precedes any oracle join. -/
theorem zero_mask_view44 {F E A B Ch : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
    (pivot : Fin n → Bool) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (c : Public F E Ch n m nq) (T : Columns F n)
    (witnessBalanced : ∀ i, inactiveLAt pivot c.inactive (T (uLane i)) = 0) (x : List F) :
    (traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
      (sourceColumns pivot c.inactive aSource bSource T 0 0))).1 =
    PTOP.MaskValidity2.view c.shift T x := by
  have hs : sourceColumns pivot c.inactive aSource bSource T 0 0 =
      sourceColumns pivot c.inactive aSource (0 : B →+ Columns F n) T 0 0 := by
    simp only [sourceColumns, map_zero, add_zero]
  rw [hs]
  have hv := PTOP.MaskValidity2Pivot.source_view pivot c.inactive aSource
    (0 : B →+ Columns F n) T witnessBalanced (by intro b i; simp) c.shift 0 0 x
  unfold PTOP.MaskValidity2.view at hv
  simp only [map_zero, add_zero] at hv
  unfold traceClaims row25 PTOP.MaskValidity2.view
  exact hv

theorem zero_mask_cube44 {F E A B Ch : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
    (pivot : Fin n → Bool) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (T : Columns F n)
    (witnessBalanced : ∀ i, inactiveLAt pivot c.inactive (T (uLane i)) = 0) :
    cube n (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns pivot c.inactive aSource bSource T 0 0))).1) x c.challenge) =
    cube n (fun x => terminal (PTOP.MaskValidity2.view c.shift T x) x c.challenge) := by
  congr 1
  funext x
  rw [zero_mask_view44 pivot aSource bSource c T witnessBalanced x]

/-- The requested zero-mask reduction for witnessAt23 is unconditional on
MaskNoninterference43. TerminalShape and pivot exclusion are RETAINED. -/
theorem zero_mask_witness44 {F E A B : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B]
    (pivot : Fin 10 → Bool)
    (g : Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (terminal : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
    (shape : PTOP.TraceReadsP.TerminalShape pivot g) (hpivot : pivot ∉ g.inactive)
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) (lambda chi : F) :
    cube 10 (fun x => terminal
      ((traceClaims (row25 (extraCoefficients g.order g.first) g.shift x
        (sourceColumns pivot g.inactive aSource bSource
          (PTOP.ComposeArithmetic23P.witnessAt23 pivot g pre index variant lambda chi) 0 0))).1) x g.challenge) =
    cube 10 (fun x => terminal (PTOP.MaskValidity2.view g.shift
      (PTOP.ComposeArithmetic23P.witnessAt23 pivot g pre index variant lambda chi) x) x g.challenge) :=
  zero_mask_cube44 pivot aSource bSource terminal g _
    (witness_at_balanced43 pivot g shape hpivot pre index variant lambda chi)

#print axioms zero_mask_view44
#print axioms zero_mask_cube44
#print axioms zero_mask_witness44
end I3
