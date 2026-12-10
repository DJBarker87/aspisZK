import I3TerminalAttachment
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def copyResidualFormula {F : Type*} [CommRing F] (chi helper p0 p1 c0 c1 wp0 wp1 wc0 wc1 : F) : F :=
  let dp0 := chi-p0
  let dp1 := chi-p1
  let dc0 := chi-c0
  let dc1 := chi-c1
  ((dp0*dp1)*(dc0*dc1))*((dp0*dp1)*(helper*(dc0*dc1)+(wc0*dc1+wc1*dc0))-(dc0*dc1)*(wp0*dp1+wp1*dp0))

theorem copyResidualFormula_degree (chi : QM31Exact) (helper p0 p1 c0 c1 wp0 wp1 wc0 wc1 : Polynomial QM31Exact)
    (hh : helper.natDegree≤1) (hp0 : p0.natDegree≤2) (hp1 : p1.natDegree≤2)
    (hc0 : c0.natDegree≤2) (hc1 : c1.natDegree≤2)
    (hwp0 : wp0.natDegree≤1) (hwp1 : wp1.natDegree≤1)
    (hwc0 : wc0.natDegree≤1) (hwc1 : wc1.natDegree≤1) :
    (copyResidualFormula (C chi) helper p0 p1 c0 c1 wp0 wp1 wc0 wc1).natDegree≤17 := by
  have subdeg : ∀ p : Polynomial QM31Exact, p.natDegree≤2 → (C chi-p).natDegree≤2 := by
    intro p hp
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hp)
  have dp0 := subdeg p0 hp0
  have dp1 := subdeg p1 hp1
  have dc0 := subdeg c0 hc0
  have dc1 := subdeg c1 hc1
  have pd : ((C chi-p0)*(C chi-p1)).natDegree≤4 := Polynomial.natDegree_mul_le.trans (by omega)
  have cd : ((C chi-c0)*(C chi-c1)).natDegree≤4 := Polynomial.natDegree_mul_le.trans (by omega)
  have pdcd : (((C chi-p0)*(C chi-p1))*((C chi-c0)*(C chi-c1))).natDegree≤8 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have wdp0 : (wp0*(C chi-p1)).natDegree≤3 := Polynomial.natDegree_mul_le.trans (by omega)
  have wdp1 : (wp1*(C chi-p0)).natDegree≤3 := Polynomial.natDegree_mul_le.trans (by omega)
  have wdc0 : (wc0*(C chi-c1)).natDegree≤3 := Polynomial.natDegree_mul_le.trans (by omega)
  have wdc1 : (wc1*(C chi-c0)).natDegree≤3 := Polynomial.natDegree_mul_le.trans (by omega)
  have pn : (wp0*(C chi-p1)+wp1*(C chi-p0)).natDegree≤3 := (Polynomial.natDegree_add_le _ _).trans (max_le wdp0 wdp1)
  have cn : (wc0*(C chi-c1)+wc1*(C chi-c0)).natDegree≤3 := (Polynomial.natDegree_add_le _ _).trans (max_le wdc0 wdc1)
  have hcd : (helper*((C chi-c0)*(C chi-c1))).natDegree≤5 := Polynomial.natDegree_mul_le.trans (by omega)
  have added : (helper*((C chi-c0)*(C chi-c1))+(wc0*(C chi-c1)+wc1*(C chi-c0))).natDegree≤5 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hcd (by omega))
  have term0 : (((C chi-p0)*(C chi-p1))*(helper*((C chi-c0)*(C chi-c1))+(wc0*(C chi-c1)+wc1*(C chi-c0)))).natDegree≤9 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have term1 : (((C chi-c0)*(C chi-c1))*(wp0*(C chi-p1)+wp1*(C chi-p0))).natDegree≤7 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have unmuted : ((((C chi-p0)*(C chi-p1))*(helper*((C chi-c0)*(C chi-c1))+(wc0*(C chi-c1)+wc1*(C chi-c0)))) -
      (((C chi-c0)*(C chi-c1))*(wp0*(C chi-p1)+wp1*(C chi-p0)))).natDegree≤9 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le term0 (by omega))
  exact Polynomial.natDegree_mul_le.trans (by omega)

#print axioms copyResidualFormula_degree
end I3
