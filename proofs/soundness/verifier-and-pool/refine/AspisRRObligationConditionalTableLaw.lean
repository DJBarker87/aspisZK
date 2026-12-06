import AspisRRObligationChronologicalProvider

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling

/-- Privacy must prove equality of the WHOLE joint call law at every supplied
prior table, including saved labels carried by the record, bottom, conflicts,
programming, and rejected work. Tests are arbitrary rational functions of the
complete record; they may select a cut before any adaptive continuation.
Previously exposed coordinates are not redrawn. n and code are the SAME
finite-tape causal provider as in ChronologicalProvider. This obligation does
not assert independence after conditioning, or any KS/security estimate. -/
def ConditionalTableLaw (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) : Prop :=
  ∀ x h (f : CallRecord → ℚ),
    ((S x h).map (fun ow => ow.2 * f ow.1)).sum =
      mean (fun t : Fin n => lazyMean (code t x h) h.table (fun r => f r.2))
end AspisRR.Obligations
end
