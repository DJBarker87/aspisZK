import GuardBridgeEarlyMGEncode2

/-! Authored scalar table matching the read-only source at c88da9f6fbd.
SOURCE-CHECK-CONT1.md records the syntactic match. These are NOT theorems
about an emitted field reader or about the public record's arbitrary w. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyWeightTable
open PTOP.GuardBridgeEarlyPolynomialCore PTOP.GuardBridgeEarlyMGRound
open PTOP.GuardBridgeEarlyMGEncode2
variable {F : Type*} [Field F]

def mExponent (j : Fin 10) : Nat := ![1,3,5,7,9,11,15,17,19,21] j

def sourceScalar (family : Nat) (i : Fin 10) : F :=
  ((3+22*i.val+family*(17+8*i.val) : Nat) : F)

def coverageScalar (lane : Nat) (i : Fin 10) : F :=
  ((3+22*i.val+(if lane=27 then 16*(17+8*i.val) else 0) : Nat) : F)

theorem mExponent_bound (j : Fin 10) : mExponent j ≤ 26 := by
  fin_cases j <;> decide

theorem coverageScalar_m (j i : Fin 10) :
    coverageScalar (F:=F) (16+j.val) i=sourceScalar 0 i := by
  have h : 16+j.val≠27 := by omega
  simp [coverageScalar,sourceScalar,h]

theorem coverageScalar_g (i : Fin 10) :
    coverageScalar (F:=F) 27 i=sourceScalar 16 i := by
  simp [coverageScalar,sourceScalar]

theorem sourceScalar_shared (i : Fin 10) :
    sourceScalar (F:=F) 0 i=3+22*(i.val : F) := by
  simp [sourceScalar]

theorem sourceScalar_explicit (i : Fin 10) :
    sourceScalar (F:=F) 16 i=275+150*(i.val : F) := by
  simp only [sourceScalar,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem mRound_degree (j : Fin 10) (scale a b : F) (bit : Bool) :
    (roundPolynomial scale a b 0 (mExponent j) bit).natDegree < 28 := by
  have he := mExponent_bound j
  have hd := roundPolynomial_natDegree scale a b 0 (mExponent j) bit
  omega

theorem gRound_degree (scale a b : F) (bit : Bool) :
    (roundPolynomial scale a b 1 26 bit).natDegree < 28 := by
  have hd := roundPolynomial_natDegree scale a b 1 26 bit
  omega

#print axioms mExponent_bound
#print axioms coverageScalar_m
#print axioms coverageScalar_g
#print axioms sourceScalar_shared
#print axioms sourceScalar_explicit
#print axioms mRound_degree
#print axioms gRound_degree
end PTOP.GuardBridgeEarlyWeightTable
