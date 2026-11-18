import AspisRR113Inclusion
import AspisRR114PrefixBound

/-! The authorized prefix-origin replacement. The gate inspects no answer,
completed observation, finalIndex or Invocation.after field. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round115
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.VisitTrace
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

def OriginGate (origin : VisitTrace.Origin) : Prop :=
  origin = .adversary ∨ origin = .sampler ∨ origin = .verifier

/-- Exactly the round-113 chronological event, with the authorized origin
replacement and the unchanged full ChainScannerEvent. -/
def E''_j (iv : State) (Q : Nat) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) : Prop :=
  ∃ (f : Round72.QueryCut) (s : Round105.Selection),
    (Round72.cuts H T [] [])[j]? = some f ∧ f.beforeLog.length = j ∧
    Round110.selector (Round105.prefixOfCut f) = some s ∧
    Round110.Eligible' (Round105.prefixOfCut f) s ∧ OriginGate f.origin ∧
    Round102.ChainScannerEvent iv Q f.beforeLog (Round113.prefixTable f.beforeLog)
      (Round113.selectedAbsorb (Round105.prefixOfCut f) s)
      (Round102.RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val)))
      ((run H T).1.drop j,())

theorem paidOrFinal_origin (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) (f : Round72.QueryCut)
    (old : Round113.PaidOrFinal D H T j f) : OriginGate f.origin := by
  rcases old with (adv | sampler) | ⟨_,verifier,_⟩
  · exact Or.inl adv
  · exact Or.inr (Or.inl sampler)
  · exact Or.inr (Or.inr verifier)

theorem E_prime_subset (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (H : Bytes → State) (T : Trace SRun (Outcome × Bool)) (j : Nat)
    (old : Round113.E'_j D iv Q H T j) : E''_j iv Q H T j := by
  obtain ⟨f,s,atCut,len,selected,eligible,gate,event⟩ := old
  exact ⟨f,s,atCut,len,selected,eligible,paidOrFinal_origin D H T j f gate,event⟩

/-- Explicit prefix invariance, with no completed-run premise. -/
theorem originGate_prefix (f : Round72.QueryCut) :
    OriginGate f.origin = OriginGate (Round105.prefixOfCut f).origin := rfl

#print axioms paidOrFinal_origin
#print axioms E_prime_subset
#print axioms originGate_prefix
end AspisRR.Round115
end
