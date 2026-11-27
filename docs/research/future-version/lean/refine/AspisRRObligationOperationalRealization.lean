import AspisRRObligationConditionalTableLaw

set_option autoImplicit false
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Privacy must identify the operational simulator used by the RR hybrids
with the reply projection of the SAME full-record code in the provider and
conditional table law. bind retains every ordinary read in order, including
materialization and rejected work. Equality of replies alone is insufficient.
The campaign tape still needs its stated independent uniform call seeds. -/
def OperationalRealization (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (sim : Fin n → Public → History → Program Bytes State Reply) : Prop :=
  ∀ t x h, sim t x h = bind (code t x h) (fun r => .done r.reply)
end AspisRR.Obligations
