import AspisRRBlitzGlueWeighted
import AspisRRRealAssembleFinal
import AspisRRRealSwap

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzGlue
attribute [local instance] Classical.propDecidable
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealSwap
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
variable {Secrets Q A Seed : Type}

section Product
variable {X Y : Type}

def ind (p : Prop) : ℚ := if p then 1 else 0

theorem mass_ws (law : HonestCall.Law X) (ev : X → Prop) : law.mass ev = ws law.weights (fun x => ind (ev x)) := by
  unfold Law.mass ws
  congr 1
  apply List.map_congr_left
  intro z _
  by_cases h : ev z.1 <;> simp [ind, h]

theorem pairW_nonneg (r : List (Y × ℚ)) (hr : ∀ z ∈ r, 0 ≤ z.2) :
    ∀ l : List (X × ℚ), (∀ z ∈ l, 0 ≤ z.2) → ∀ z ∈ pairW r l, 0 ≤ z.2
  | [], _, z, hz => by simp [pairW] at hz
  | a :: l, hl, z, hz => by
    simp only [pairW, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨b, hb, rfl⟩ | hz
    · exact mul_nonneg (hl a (List.mem_cons_self ..)) (hr b hb)
    · exact pairW_nonneg r hr l (fun b hb => hl b (List.mem_cons_of_mem a hb)) z hz

/-- Independent product of two arbitrary finite laws. -/
def pairLaw (l : HonestCall.Law X) (r : HonestCall.Law Y) : HonestCall.Law (X × Y) where
  weights := pairW r.weights l.weights
  nonnegative := pairW_nonneg r.weights r.nonnegative l.weights l.nonnegative
  normalized := by
    have h1 (xs : List ((X × Y) × ℚ)) : (xs.map Prod.snd).sum = ws xs (fun _ => 1) := by simp [ws]
    rw [h1, ws_pair]
    simp only [ws_const, r.normalized, one_mul, l.normalized, mul_one]

theorem ws_prodLaw (claw : HonestCall.Law (Draw Secrets Q A Seed)) (olaw : HonestCall.Law (Q → A))
    (f : Draw Secrets Q A Seed → ℚ) :
    ws (prodLaw claw olaw).weights f = ws claw.weights (fun d => ws olaw.weights (fun H => f {d with oracle := H})) :=
  prodW_sum (fun d x => x * f d) (fun _ _ _ => mul_assoc _ _ _) olaw.weights claw.weights

/-- Existing coin independence is preserved when adjoining an independent oracle. -/
theorem prodLaw_coin (claw : HonestCall.Law (Draw Secrets Q A Seed)) (olaw : HonestCall.Law (Q → A))
    (slaw : Nat → HonestCall.Law (Seed × Seed)) (hC : CoinResample claw slaw) :
    CoinResample (prodLaw claw olaw) slaw := by
  intro k ev
  have hc (H : Q → A) :
      ws claw.weights (fun d => ind (ev {d with oracle := H})) =
        ws claw.weights (fun d => ws (slaw k).weights (fun σ => ind (ev (setCoins {d with oracle := H} k σ)))) := by
    simpa only [mass_ws, ws, setCoins, setOC] using hC k (fun d => ev {d with oracle := H})
  change (prodLaw claw olaw).mass ev = ws (prodLaw claw olaw).weights (fun d => (slaw k).mass (fun σ => ev (setCoins d k σ)))
  simp only [mass_ws, ws_prodLaw]
  rw [ws_swap claw.weights olaw.weights]
  calc
    _ = ws olaw.weights (fun H => ws claw.weights (fun d => ws (slaw k).weights
          (fun σ => ind (ev (setCoins {d with oracle := H} k σ))))) := congrArg (ws olaw.weights) (funext hc)
    _ = _ := (ws_swap claw.weights olaw.weights _).symm

/-- No conflict: separate oracle and coin resampling imply JOINT resampling for
that same law, with the product marginal. No campaign or provider premise. -/
theorem swapResample_of (law : HonestCall.Law (Draw Secrets Q A Seed)) (olaw : HonestCall.Law (Q → A))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (hI : OracleResample law olaw) (hC : CoinResample law slaw) :
    SwapResample law (fun k => pairLaw olaw (slaw k)) := by
  intro k ev
  have hc (H : Q → A) :
      ws law.weights (fun d => ind (ev {d with oracle := H})) =
        ws law.weights (fun d => ws (slaw k).weights (fun σ => ind (ev (setOC d k (H,σ))))) := by
    simpa only [mass_ws, ws, setCoins, setOC] using hC k (fun d => ev {d with oracle := H})
  change law.mass ev = ws law.weights (fun d => (pairLaw olaw (slaw k)).mass (fun u => ev (setOC d k u)))
  rw [hI ev]
  change ws law.weights (fun d => olaw.mass (fun H => ev {d with oracle := H})) = _
  simp only [mass_ws, pairLaw, ws_pair]
  rw [ws_swap law.weights olaw.weights]
  calc
    _ = ws olaw.weights (fun H => ws law.weights (fun d => ws (slaw k).weights
          (fun σ => ind (ev (setOC d k (H,σ)))))) := congrArg (ws olaw.weights) (funext hc)
    _ = _ := (ws_swap law.weights olaw.weights _).symm
end Product

/-- All three resamplings and the KS guard hold together under one carrier product.
Only coin independence of the family-and-coins factor is needed. -/
theorem joint_guard_law_exists
    {Witness Request Ctx Store SimStore Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Input Bytes State Ctx) (D : Decoder) (pad : Input) (k : Nat)
    (claw : HonestCall.Law (Draw Secrets Bytes State Seed))
    (slaw : Nat → HonestCall.Law (Seed × Seed)) (hC : CoinResample claw slaw) :
    ∃ olaw : HonestCall.Law (Bytes → State),
      OracleResample (prodLaw claw olaw) olaw ∧
      CoinResample (prodLaw claw olaw) slaw ∧
      SwapResample (prodLaw claw olaw) (fun i => pairLaw olaw (slaw i)) ∧
      ∀ d ∈ (prodLaw claw olaw).weights.map Prod.fst,
        RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] []) := by
  let olaw := carrierLaw (carrierOf D pad k (claw.weights.map fun z => coupledOf RP E ctx C z.1))
  have hI := prodLaw_resample claw olaw
  have hCoin := prodLaw_coin claw olaw slaw hC
  refine ⟨olaw, hI, hCoin, swapResample_of _ olaw slaw hI hCoin, ?_⟩
  intro d hd
  obtain ⟨z, hz, H, rfl⟩ := mem_prodLaw claw olaw d hd
  apply realizesLazyFor_sub
  apply sub_carrierOf D pad k
  rw [coupledOf_oracle]
  exact List.mem_map.mpr ⟨z, hz, rfl⟩
end AspisRR.BlitzGlue

#check @AspisRR.BlitzGlue.prodLaw_coin
#check @AspisRR.BlitzGlue.swapResample_of
#check @AspisRR.BlitzGlue.joint_guard_law_exists
#print axioms AspisRR.BlitzGlue.prodLaw_coin
#print axioms AspisRR.BlitzGlue.swapResample_of
#print axioms AspisRR.BlitzGlue.joint_guard_law_exists
end
