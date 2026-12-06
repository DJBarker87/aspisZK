import EndDesignPivot

/-! Exact terminal algebra on the specification's zero-chart/boundary
section. This is deliberately not a factorization of the raw terminal family
on every arbitrary Full record: EndDesignPivot.no_terminal_factor rules out
that stronger assertion for the physical erasing projection. -/
noncomputable section
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable Classical.decEq
namespace PTOP.GuardSufficiencyTerminalSection
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.TypedSpecPivot
variable {K E Ch : Type*} [Field K] [Field E]

/-- Boundary consistency reconstructs all early coordinates from their chart.
At chart zero the entire initial/round head is zero, without geometry. -/
theorem early_head_zero (alpha : Fin 10 → K) (w : Fin 29 → List K → K)
    (x : Full K E 10 64 22)
    (AddedZeroChart : chartP x=0)
    (AddedZeroBoundaries : boundaries 10 alpha x.1.1 x.1.2.1=0) :
    (x.1.1,x.1.2.1)=(0,0) := by
  have hq : boundaries 10 alpha 0 0=0 :=
    congrArg Prod.fst (map_zero (earlyV alpha w))
  exact PTOP.EndDesign.head_injective alpha x.1.1 0 x.1.2.1 0
    AddedZeroChart AddedZeroBoundaries hq

/-- Use the actual additive early map's zero law, avoiding normalization
of a constant-wire function to a function-valued zero. -/
theorem last_eval_zero (alpha : Fin 10 → K) (w : Fin 29 → List K → K) :
    lastEval 10 alpha (0:K) 0=0 := by
  have hz := congrArg Prod.snd (map_zero (earlyV alpha w))
  change lastEval 10 alpha (0:K) 0-maskClaims w (List.ofFn alpha) (0:Claims K)-0=0 at hz
  simpa only [maskClaims,Prod.fst_zero,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,sub_zero] using hz

/-- On that section the specified terminal equation is precisely a functional
of retained claims and D-extra. All29 mask weights are retained here. -/
theorem terminal_on_section (alpha : Fin 10 → K) (w : Fin 29 → List K → K)
    (x : Full K E 10 64 22)
    (AddedZeroChart : chartP x=0)
    (AddedZeroBoundaries : boundaries 10 alpha x.1.1 x.1.2.1=0) :
    (earlyV alpha w x.1).2 =
      -maskClaims w (List.ofFn alpha) x.1.2.2-x.1.2.2.2 28 := by
  have hh := early_head_zero alpha w x AddedZeroChart AddedZeroBoundaries
  have hr : x.1.1=0 := congrArg Prod.fst hh
  have hp : x.1.2.1=0 := congrArg Prod.snd hh
  change lastEval 10 alpha x.1.1 x.1.2.1-_-_ = _
  rw [hr,hp]
  rw [last_eval_zero alpha w]
  simp

/-- No new section premise is needed on the actual typed specification kernel:
its chart and boundary families already supply both zero conditions. -/
theorem typed_kernel_terminal (pivot : Fin 10 → Bool)
    (base : Subfield K) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (x : Full K E 10 64 22) (hx : VPT pivot base c (0,x)=0) :
    -maskClaims c.w (List.ofFn c.alpha) x.1.2.2-x.1.2.2.2 28=0 := by
  have ht : (earlyV c.alpha c.w x.1).2=0 :=
    congrArg (fun r => r.1.2.1.1.2) hx
  rw [terminal_on_section c.alpha c.w x
    (PTOP.EndDesignPivot.kernel_chart pivot c base x hx)
    (PTOP.EndDesignPivot.kernel_boundary pivot c base x hx)] at ht
  exact ht

#print axioms early_head_zero
#print axioms last_eval_zero
#print axioms terminal_on_section
#print axioms typed_kernel_terminal
end PTOP.GuardSufficiencyTerminalSection
