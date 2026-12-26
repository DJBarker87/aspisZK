import Raw12

namespace V2.Prover12.Num
open V2.Sound V2.ProverRefine4
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

structure Inputs where
  a : Point
  b : Circles
  kappa : FNat
  rho : FNat
  lam : FNat
  u : GNat
  v : GNat
  node : Fin 21 → ℕ

variable (w : Inputs)

def mixed (j : ℕ) := sumF fun k : Fin 8 =>
  fMul (weight w.a w.b k.val j) (fPow w.kappa k.val)

theorem mixed_ok (j : ℕ) : evalF (mixed w j) =
    combinedWeightF (unpack w.a) (coords w.b) (evalF w.kappa) j := by
  simp only [mixed,evalSumF,evalF_fMul,weight_ok,powerF,combinedWeightF]

def coeff (s : ℕ) := gMul (gPow w.u (permVal (s%4))) (gPow w.v (permVal (s/4)))

def dual (j : ℕ) := gMulF (fOfM 134217728) (sumG fun s : Fin 16 =>
  gMulF (mixed w (16*j+s.val)) (coeff w s.val))

theorem sixteenth : algebraMap F G (evalF (fOfM 134217728)) = 1 / 16 := by
  have eq : (134217728 : M) = (16 : M)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by decide)
  rw [ofM, Nat.cast_ofNat,eq,map_inv₀,map_ofNat,map_inv₀,map_ofNat,one_div]

theorem dual_ok (j : ℕ) :
    evalG (dual w j) = ∑ k : Fin 8,
      dualRawWeightG (unpack w.a) (coords w.b) k.val j (evalG w.u) (evalG w.v) *
        algebraMap F G (evalF w.kappa ^ k.val) := by
  simp only [dual,evalG_gMulF,sixteenth,evalSumG,mixed_ok,combinedWeightF,
    map_sum,map_mul,coeff,evalG_gMul,powerG,dualRawWeightG,Finset.sum_mul]
  simp only [mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

def qPart (j : ℕ) := fMul w.lam (sumF fun i : Fin 21 =>
  fMul (fPow w.rho i.val)
    (fOfM (V2.ZK3.Concrete.line (w.node i : M) j 6).val))

def result (j : ℕ) := gAdd (dual w j) (gOfF (qPart w j))

theorem query_ok (j : ℕ) : evalG (gOfF (qPart w j)) =
    algebraMap F G (evalF w.lam) * (∑ i : Fin 21,
      algebraMap F G (evalF w.rho ^ i.val) *
      algebraMap M G (V2.ZK3.Concrete.line (w.node i : M) j 6)) := by
  simp only [evalG,gOfF,evalF_fZero,map_zero,mul_zero,add_zero,qPart,evalF_fMul,
    evalSumF,powerF,ofM,ZMod.natCast_zmod_val,map_mul,map_sum,
    ← IsScalarTower.algebraMap_apply M F G]

#print axioms dual_ok
#print axioms query_ok
end
end V2.Prover12.Num
