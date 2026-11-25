import ValidJoin46b
noncomputable section
namespace I3
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def copyStep46 {F : Type} [Field F] (o : Fin 16 → F) (b : Fin 1024)
    (lambda : F) (index : Nat) (variant : R0P.Variant)
    (row : R0P.CopyRowExtension F) (link : R0P.CopyLink) : R0P.CopyRowExtension F :=
  let weight := R0P.copyLinkWeight link index variant
  let p := R0P.copyAccumulateEndpoint row.producerValues row.producerWeights
    link.producer link.tag weight (R0P.copyPatternValuesLiteral o lambda)
    (R0P.copySelectors (R0P.rowSel b))
  let c := R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights
    link.consumer link.tag weight (R0P.copyPatternValuesLiteral o lambda)
    (R0P.copySelectors (R0P.rowSel b))
  ⟨p.1,p.2,c.1,c.2⟩

theorem accumulated_filter46 {F : Type} [Field F] (o : Fin 16 → F)
    (b : Fin 1024) (lambda : F) (index : Nat) (variant : R0P.Variant) :
    PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel b)) lambda index variant =
      (R0P.copyLinks.filter (fun l => decide (l.producer.row = b ∨ l.consumer.row = b))).foldl
        (copyStep46 o b lambda index variant) ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ := by
  change R0P.copyLinks.foldl (copyStep46 o b lambda index variant) _ = _
  apply fold_filter_identity46
  intro link miss row
  have hn : ¬ (link.producer.row = b ∨ link.consumer.row = b) := of_decide_eq_false miss
  simp only [copyStep46, endpoint_miss46 b _ _ _ _ _ _ (fun h => hn (Or.inl h)),
    endpoint_miss46 b _ _ _ _ _ _ (fun h => hn (Or.inr h))]

/-- Sparse physical-row table fact; no field fold or terminal is evaluated. -/
theorem row539_links46 :
    R0P.copyLinks.filter (fun l => decide (l.producer.row = 539 ∨ l.consumer.row = 539)) =
      [indexProbeLink45, ⟨1124073497,4,0,⟨539,1,1⟩,⟨544,0,10⟩⟩] := by
  rfl

#print axioms accumulated_filter46
#print axioms row539_links46
end I3
