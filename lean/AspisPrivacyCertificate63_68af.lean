import AspisPrivacyCertificate63_68ae

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Symbolic tower associativity; no concrete exponent normalization. -/
theorem qm4_assoc68 (a b c : Q4) : qm4 (qm4 a b) c = qm4 a (qm4 b c) := by
  funext i
  apply scalar_injective68
  rw [scalar_qm4_all68]
  fin_cases i <;> simp only [scalar_qm4_all68] <;> norm_num [scalar68] <;> ring

/-- Addition/doubling prevents linear unfolding of the source exponent. -/
theorem qpow4_add68 (a : Q4) (n m : Nat) :
    qpow4 a (n+m) = qm4 (qpow4 a n) (qpow4 a m) := by
  induction m with
  | zero => simp only [Nat.add_zero,qpow4,qm4_one68]
  | succ m ih => rw [Nat.add_succ,qpow4,ih,qpow4,qm4_assoc68]

theorem qpow4_even68 (a : Q4) (n : Nat) :
    qpow4 a (2*n) = qm4 (qpow4 a n) (qpow4 a n) := by
  rw [two_mul,qpow4_add68]

theorem qpow4_odd68 (a : Q4) (n : Nat) :
    qpow4 a (2*n+1) = qm4 (qm4 (qpow4 a n) (qpow4 a n)) a := by
  rw [qpow4,qpow4_even68]
#print axioms qm4_assoc68
#print axioms qpow4_add68
#print axioms qpow4_even68
#print axioms qpow4_odd68
end PTOP.AspisPrivacyCertificate62
