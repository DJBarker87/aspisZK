import Nodes12
import Weights12
import Circle12
import Six11

namespace V2.Prover12
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover8.Witness
open V2.Prover9 V2.Prover10 V2.Prover11
open V2.ZK3.Honest.Trial V2.ZK3.StrictRank
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
attribute [local irreducible] body

def recorded := Num.fields (vector body (by rw [body_len]; decide)) (Frames.fixture.state 0)

theorem pre : bytes recorded.buf.val = body := vector_bytes body (by rw [body_len]; decide)

theorem ord : Ordered recorded.queries := by
  unfold Ordered
  decide +kernel

theorem node (i : Fin 21) :
    replayNode (Exchange.line (atLine i)).val = (Num.fixed.node i : M) := by
  have eq : ∀ k : Fin 21, (Exchange.line (atLine k)).val = Num.Node.query k := by decide +kernel
  rw [eq]
  exact Num.Node.nodes_ok i

theorem point_eq : xs recorded = Num.unpack Num.fixed.a := by
  have h : ∀ i : Fin 10, Arith.raw
      (recorded.alpha.val[i.val]'(by rw [recorded.alpha.property]; exact i.isLt)) =
      Num.fixed.a i := by decide +kernel
  funext i
  rw [Num.unpack,← h]
  rfl

theorem circle_eq : zs recorded = Num.coords Num.fixed.b := by
  have h : ∀ i : Fin 3, let a := recorded.z.val[i.val]'(by rw [recorded.z.property]; exact i.isLt)
                         (Arith.raw a.x,Arith.raw a.y) = Num.fixed.b i := by decide +kernel
  funext i
  rw [Num.coords,← h i]
  rfl

theorem can : Canonical recorded := by
  constructor
  · unfold CanonF CanonM31
    decide +kernel
  · dsimp only [CanonF,CanonM31]
    decide +kernel
  · unfold CanonF CanonM31
    decide +kernel
  · unfold CanonG CanonF CanonM31
    decide +kernel
  · refine ⟨fun i => Num.evalF (Num.parameters i),fun i => ?_⟩
    rw [circle_eq]
    exact Num.circle i

theorem rho : CanonF recorded.rho := by
  unfold CanonF CanonM31
  decide +kernel

theorem draw : Frames.draw Frames.fixture 0 = Num.evalF Num.fixed.lam := by
  rw [Frames.draw,Arith.evalF_reduceFNat]
  have h : Arith.reduceFNat (value (Frames.fixture.coin 0)).val = Num.fixed.lam := by decide +kernel
  rw [h]
  rfl

theorem weights_ok : Arith.Matches recorded := by
  have h : ∀ k : Fin 64, Num.expected k.val = Arith.u0 k.val := by decide +kernel
  intro j hj
  have e : Num.result Num.fixed j = Arith.u0 j :=
    (Num.checked ⟨j,hj⟩).trans (h ⟨j,hj⟩)
  rw [Frames.weights,point_eq,circle_eq,draw,← e]
  simp only [node]
  change _ = Num.evalG (Num.result Num.fixed j)
  rw [Num.result,Num.evalG_gAdd,Num.dual_ok,Num.query_ok]
  rfl

#print axioms pre
#print axioms ord
#print axioms node
#print axioms can
#print axioms rho
#print axioms weights_ok
end
end V2.Prover12
