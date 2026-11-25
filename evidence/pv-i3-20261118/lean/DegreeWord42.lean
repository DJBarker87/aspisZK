import DegreeAssembly42a
import OracleMatch42a
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial completeTerminalPolynomial
attribute [local irreducible] actualMaskPolynomial actualExtraPolynomial sampleSumPolynomial oracle

def roundWord42 (k : Nat) (hk : k < 10) : U32 :=
  UScalar.ofNatCore k (by
    have h : (10:Nat) < 2^UScalarTy.U32.numBits := by decide
    exact Nat.lt_trans hk h)

theorem roundWord42_val (k : Nat) (hk : k < 10) : (roundWord42 k hk).val = k := rfl


#check roundWord42
end I3
