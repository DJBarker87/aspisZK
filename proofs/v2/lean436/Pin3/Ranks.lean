import Pin3.Upper
import Priv.P12.Certificates

noncomputable section
namespace V2.ZK.Pin3
open PMF Sound Sound.RO Honest Honest.Trial Concrete Concrete.Dependence
open Concrete.Fibre Packed Packed.Eval MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

attribute [local irreducible] maskMatrix helperMatrix maskW traceMatrix Base.matrix Packed.matrix

theorem traceAtNodes :
    (traceMatrix (Base.sample Packed.vector)).rank = 119 := by
  have eq : (Base.matrix (Base.sample Packed.vector)).submatrix id (select Trace.columns) =
      Packed.matrix 119 Trace.lhs := Matrix.ext traceEntries
  exact le_antisymm (traceMatrix _).rank_le_height
    (lower _ (Base.traceMinor _ _ (by rw [eq]; exact Trace.nonzero)))

theorem helperAtNodes :
    (helperMatrix (artificial test)).rank = 209 ∧ (maskW (artificial test)).rank = 91 :=
  ⟨le_antisymm (helperUpper _) (lower _ tests.2.1.1),
   le_antisymm (maskUpper _) (lower _ maskMinor)⟩

theorem dAtNodes :
    (maskMatrix (artificial dTest)).rank = 319 ∧ (allMask (artificial dTest)).rank = 320 := by
  have same : maskW (artificial dTest) = maskW (artificial test) := by
    ext i j
    unfold maskW
    rw [front_eq fixedD _ _ (fun _ => zeroWeight _ _),
        front_eq testFixed _ _ (fun _ => zeroWeight _ _)]
  have hi := DOnly.upperFromFront (artificial dTest) (by rw [same,helperAtNodes.2])
  have lo := lower _ (dMinor directEntries)
  have rise : (maskMatrix (artificial dTest)).rank < (allMask (artificial dTest)).rank :=
    mask_strict _
  omega

/-- Each surviving choice of the other challenges has its own polynomial in the line nodes. -/
theorem surviving (p : Points) (h : Concrete.Fibre.Four.allFour (atNodes p fixedNodes)) :
    ∃ f : Poly, f ≠ 0 ∧ f.totalDegree ≤ 188190 ∧ ∀ x, eval x f ≠ 0 →
      (traceMatrix (atNodes p x)).rank = 119 ∧ (helperMatrix (atNodes p x)).rank = 209 ∧
      (maskW (atNodes p x)).rank = 91 ∧ (maskMatrix (atNodes p x)).rank = 319 := by
  obtain ⟨f,nz,deg,ok⟩ := Concrete.Fibre.Four.testNodes p fixedNodes h
  refine ⟨f,nz,deg,fun x hx => ?_⟩
  obtain ⟨⟨t,u,v⟩,w⟩ := ok x hx
  obtain ⟨a,b,c⟩ := exactRanks _ t u v
  exact ⟨a,b,c,(DOnly.dimensions _ b.ge c.ge w).1⟩

theorem failure (e : Fin orderF ≃ F) :
    chance (uniformOfFintype Pool) (fun i => StrictRank.check e Domain.node i ≠ .inr (some i))
      ≤ (Honest.Trial.Four.cost : ℝ) :=
  Honest.Trial.Four.failure e tests

#print axioms traceAtNodes
#print axioms helperAtNodes
#print axioms dAtNodes
#print axioms surviving
#print axioms failure
#print axioms Packed.Eval.uniform
end V2.ZK.Pin3

#print axioms V2.ZK.uniformOfFintype_apply
#print axioms V2.ZK.Concrete.Dependence.secondZero
