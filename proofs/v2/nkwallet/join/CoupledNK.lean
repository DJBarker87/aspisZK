import nkwallet.join.CoupledExecNK
import nkwallet.join.RenderMeasureNK

/-!
# NK Frontier Privacy Assembly (`CoupledNK`)
-/

noncomputable section
namespace V2.NKWallet.Join.CoupledNK

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.IOP.Payment (baseNK)
open V2.ZK3 V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model.NK V2Model.NK.Privacy
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.MatchNK
open V2.NKWallet.Join.ReplayJoinNK (integratedNK)
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.RenderInjectNK
open V2.NKWallet.Join.RenderFrontierNK V2.NKWallet.Join.RenderHybridNK
open V2.NKWallet.Join.RenderMeasureNK V2.NKWallet.Join.CoupledInvNK V2.NKWallet.Join.CoupledExecNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

attribute [local irreducible] report8NK renderPaymentNK realArithNK realFamilyNK
  GoodIdealNK interact12NK integratedNK

theorem observableFrontierNK_real {I V : Type} {n0 r0 : ℕ}
    (U : Finset Bytes) (e : Fin orderF ≃ F)
    (family : I → PublicPayment)
    (D : I → Geometry M F G)
    (vt : ∀ i, V2.ZK5.Honest.ValidTrace (baseNK (statement (family i)).statement (D i)))
    (arith : I → Online.Arithmetic)
    (actOf : ∀ _ : I, ActiveFnNK)
    (t0 : Client I V n0 r0)
    (all : TrialHash.complete U)
    (hreal : RealWitnessesNK e family D vt actOf arith)
    (harith : ∀ idx, arith idx = realArithNK e (statement (family idx)) (coeffWitness (vt idx).1) (actOf idx)) :
    Close
      (integratedNK U e (instantiateNK (reqOf family arith) t0) start)
      (interact12NK U e (statement ∘ family) t0 start)
      (samplingNK n0 + (publicationNK n0 r0 + treeCostNK n0 r0)) := by
  let w8' := witness8OfNK e family D vt actOf (witness8OfNK_of_real e family D vt actOf arith hreal)
  have hfront := observableFrontierNK_coupled U e family D vt arith actOf t0
    (fun idx {_ _} hagr => report8NK_deepAgreeNK e (statement (family idx)) (D idx) (toCoeffTraceNK (vt idx)) (actOf idx) hagr)
    all hreal harith
  have hbad := goodIdealNK_compl_bound U e family w8' actOf t0 (fun _ => rfl)
  exact hfront.mono (by linarith)

#print axioms observableFrontierNK_real

end V2.NKWallet.Join.CoupledNK
