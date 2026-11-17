import AspisRRObligationSourcePaths

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
open AspisRR.OriginPath

/-- RR-side decoder/source attachment, NOT a privacy security assumption.
For each relevant selected S start, decFinal's success at the chronological
table must attach to an actual final-root path with the same byte suffixes
as the source site's annotation. roots must be exactly the three committed
roots of the final parsed proof; target must be its encoded public statement.
relevant must cover precisely the starts consumed by the final classifier.
This Prop states producing-read syntax, not separation or a probability bound.
It is an additional OPEN RR proof obligation; SourcePaths does not imply it. -/
def DecoderPaths (H : Bytes → State) (log : List (Bytes × State))
    (h : History) (call : CallRecord) (target : Bytes) (roots : List State)
    (path : Nat → Option (State × List Bytes)) (relevant : Nat → Prop) : Prop :=
  ∀ i av, relevant i → call.log[i]? = some av →
    AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (call.log.take i)) ≠ none →
    ∃ sourceRoot targetRoot suffixes,
      path i = some (sourceRoot,suffixes) ∧ targetRoot ∈ roots ∧
      Recorded H log target targetRoot suffixes ∧
      av.1.take 32 = bytes (state H target targetRoot suffixes)
end AspisRR.Obligations
end
