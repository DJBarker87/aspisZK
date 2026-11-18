import AspisRR116ChainUniqueness
import AspisRR116OperationalBound

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round117
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Count actual chronological occurrences, including cache hits. -/
def gateCount (xs : List Round72.QueryCut) : Nat :=
  (xs.filter (fun f => Round116.Gate (Round105.prefixOfCut f))).length

/-- The verifier contribution is kept explicit until its operational bound
is proved. It is not replaced by the number of submitted proofs. -/
def verifierCount (xs : List Round72.QueryCut) : Nat :=
  (xs.filter (fun f => Round116.Gate (Round105.prefixOfCut f) ∧
    f.origin = .verifier)).length

/-- Paid-origin accounting needs no chain agreement or collision premise.
This is a decomposition, not the requested bound with ONE verifier slot. -/
theorem origin_accounting (xs : List Round72.QueryCut) :
    gateCount xs ≤
      (xs.filter (fun f => f.origin = .adversary)).length +
      (xs.filter (fun f => f.origin = .sampler)).length + verifierCount xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons f xs ih =>
    by_cases gate : Round116.Gate (Round105.prefixOfCut f)
    · have origin := gate
      obtain ⟨s,selected,earliest,origin⟩ := origin
      change Round115.OriginGate f.origin at origin
      cases ho : f.origin <;>
        simp_all [gateCount,verifierCount,List.filter,Round115.OriginGate] <;> omega
    · cases ho : f.origin <;>
        simp_all [gateCount,verifierCount,List.filter] <;> omega

/-- Exact operational adversary and sampler accounting. No verifier count
hypothesis, independence law, or modified prefix gate is introduced. -/
theorem operational_paid_accounting {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (Q_H Q_S : Nat) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (eval H (erase T)).2.1.hashCalls ≤ Q_H →
    Round75.samplerReads H T = Q_S →
    gateCount (Round72.cuts H T [] []) ≤
      Q_H + Q_S + verifierCount (Round72.cuts H T [] []) := by
  intro T hashBudget samplerTotal
  have paid : (Round72.family H T).card = (eval H (erase T)).2.1.hashCalls + 1 :=
    Round72.operational_count H sample code nc pc adv D AspisR33.dV_aspisR33
  simp only [Round72.family,Finset.card_range] at paid
  have advEq : ((Round72.cuts H T [] []).filter
      (fun f => f.origin = .adversary)).length = (eval H (erase T)).2.1.hashCalls := by
    change (Round72.paid H T).length = _
    omega
  have split := origin_accounting (Round72.cuts H T [] [])
  rw [advEq] at split
  change _ + Round75.samplerReads H T + _ ≥ _ at split
  omega

#print operational_paid_accounting
#print axioms origin_accounting
#print axioms operational_paid_accounting
end AspisRR.Round117
end
