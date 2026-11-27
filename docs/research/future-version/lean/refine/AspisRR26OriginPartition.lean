import AspisRR26OperationalVisits

/-! Exact four-way localization of canonical KS starts. This retains the
sampler and verifier arms and makes no claim that they are simulator reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
variable {Tape O X M C Y : Type}
attribute [local instance] Classical.propDecidable

def choose (origin : Origin) : Origin → Bool := fun actual => decide (actual = origin)

/-- Four origins cover the SAME canonical decoder test, with the table before
each start and the entire retained completion suffix. -/
theorem hit_four_way (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (P : Trace Tape O) (H : Bytes → State) (t : Table Bytes State) :
    hitsChain3 dec bad t (eval H (erase P)).1 ↔
      AspisRR.MarkedMass.Hit dec bad (mark (choose .adversary) P) t (eval H (erase P)).1 ∨
      AspisRR.MarkedMass.Hit dec bad (mark (choose .sampler) P) t (eval H (erase P)).1 ∨
      AspisRR.MarkedMass.Hit dec bad (mark (choose .simulator) P) t (eval H (erase P)).1 ∨
      AspisRR.MarkedMass.Hit dec bad (mark (choose .verifier) P) t (eval H (erase P)).1 := by
  induction P generalizing t with
  | done o => simp only [erase, eval, mark, hitsChain3, AspisRR.MarkedMass.Hit, or_self]
  | ask origin a next ih =>
      simp only [erase, eval, mark, hitsChain3, AspisRR.MarkedMass.Hit]
      change (AspisRR.MarkedMass.Start dec bad t a ((a,H a)::(eval H (erase (next (H a)))).1) ∨ _) ↔ _
      rw [ih (H a) (put t a (H a))]
      cases origin <;> simp only [choose, reduceCtorEq, decide_true, decide_false, Bool.false_eq_true,
        true_and, false_and, false_or] <;> tauto
  | visit x h r next ih => exact ih t

/-- The actual all-simulated experiment, not an arbitrary RR-side marking.
Sampler and verifier are explicit residual arms awaiting their own bounds. -/
theorem operational_scan_four_way (n : Nat)
    (sample : Nat → Fin n → Program Bytes State (Public × Witness))
    (valid : ∀ i s, AspisRR.Operational.ValidSample (sample i s))
    (code : Fin n → Public → History → Program Bytes State (AspisRR.Repaired.JointCall Tape))
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (realization : AspisRR.Repaired.OperationalRealizationFixed n code sim)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    let P := experiment D d (game (fun i s => AspisRR.Operational.publicOnly (sample i s))
      code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let log := (eval H (AspisRR.experiment D d (AspisRR.Operational.allSimGame
      sample sim nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩))).1
    (∃ s ∈ AspisRR.KSSelectedScan.scan AspisRows40.FinalStarts.decFinal 0 emptyTable log,
      AspisRR.KSSelectedScan.siteHit AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) s) ↔
      AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .adversary) P) emptyTable log ∨
      AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .sampler) P) emptyTable log ∨
      AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .simulator) P) emptyTable log ∨
      AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .verifier) P) emptyTable log := by
  dsimp only
  rw [← operational_endpoint n sample valid code sim realization nc pc adv D d]
  rw [← AspisRR.KSSelectedScan.hit_iff]
  exact hit_four_way _ _ _ H emptyTable

#check @hit_four_way
#print axioms hit_four_way
#check @operational_scan_four_way
#print axioms operational_scan_four_way
end AspisRR.VisitTrace
end
