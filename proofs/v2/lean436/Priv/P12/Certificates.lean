import Priv.P12.Basis
import Priv.P12.Direct
import Priv.P12.Low
import Priv.P12.High
import Priv.P12.Publication

noncomputable section
namespace V2.ZK.Packed.Eval
open PMF Sound Sound.RO Concrete Concrete.Fibre Honest Honest.Trial
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

attribute [local irreducible] maskMatrix helperMatrix maskW Base.matrix matrix
  fastD fastH dCell hPair Five.trCell

theorem directEntries (i j : Fin 319) :
    maskMatrix (artificial dTest) (select D.rows i) (select D.columns j) =
      algebraMap M F (matrix 319 D.lhs i j) := by
  rw [dEntry,← fastD_eq,cells DirectTo319 i j]

theorem helperEntries (i j : Fin 209) :
    helperMatrix (artificial test) (select Helper.rows i) (select Helper.columns j) =
      algebraMap M G (matrix 209 Helper.lhs i j) := by
  have lo : (fastH i j).1 = matrix 209 Helper.lhs i j := cells LowTo209 i j
  have hi : (fastH i j).2 = 0 := by
    have eq : (fastH i j).2 = matrix 209 (fun _ => 0) i j := cells HighTo209 i j
    rw [eq]
    simp [matrix,digit]
  rw [hEntry,← fastH_eq,show fastH i j = real (matrix 209 Helper.lhs i j) from
    Prod.ext lo hi,embReal]

theorem traceEntries (i j : Fin 119) :
    Base.matrix (Base.sample vector) i (select Trace.columns j) = matrix 119 Trace.lhs i j :=
  (Five.trEntry i j).trans (cells BasisTo119 i j)

theorem tests : Honest.Trial.Four.Tests := by
  have a := three traceEntries helperEntries maskEntries
  exact ⟨a.1,a.2,dTest,dMinor directEntries⟩

theorem uniform (e : Fin orderF ≃ F) :
    let μ := uniformOfFintype Pool
    let g := StrictRank.check e Domain.node
    9102557/10000000 < chance μ (fun i => g i = .inr (some i)) ∧
    yes (retry μ g noPublication 8 []) < 4208/10^12 :=
  Honest.Trial.Four.publication e tests

#print axioms directEntries
#print axioms helperEntries
#print axioms traceEntries
#print axioms tests
#print axioms uniform
end V2.ZK.Packed.Eval
