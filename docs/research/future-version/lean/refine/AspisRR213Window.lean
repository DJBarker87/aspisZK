import AspisRR211Fresh

/-! Round 213: the window conjunct of `RefBudget`.

`RefBudget C D Q W` has two conjuncts: the first-read count `Q` and the number `W` of distinct label
windows of the reference log.  `distinctW` counts input length minus 31 per distinct input
(`distinctW_le_issuedW`, round 178), so `W` is a bound on the total length of the distinct inputs read,
not on their number.  `refBudget_of_reads_width` below shows that the window conjunct follows from the
first-read conjunct exactly when a bound `L` on the length of every input read is available, with
`W = Q * (L - 31)`; without such a bound `W` is not controlled by a read count. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round213
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
open AspisRR.Round211
attribute [local instance] Classical.propDecidable

/-- `RefBudget` from a first-read bound and a bound `L` on the length of every input of the reference
log; the window figure is `Q * (L - 31)`. -/
theorem refBudget_of_reads_width {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (Q L : Nat)
    (reads : ∀ (ρ : Nat → State) (J : Bytes → State),
      firstReads emptyTable
        (eval J (refProg ρ D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial)))).1 ≤ Q)
    (width : ∀ (ρ : Nat → State) (J : Bytes → State),
      ∀ entry ∈ (eval J (refProg ρ D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial)))).1,
        entry.1.length ≤ L) :
    RefBudget C D Q (Q * (L - 31)) := fun ρ J =>
  ⟨reads ρ J, (distinctW_first_read_cap _ L (width ρ J)).trans
    (Nat.mul_le_mul_right _ (reads ρ J))⟩

#print axioms refBudget_of_reads_width
end AspisRR.Round213
end
