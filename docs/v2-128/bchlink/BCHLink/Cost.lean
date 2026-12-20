import BCHLink.Proximity
import Cost2.Security

open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

namespace V2.Cost2

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom

theorem v2_costed_campaign_transform_proved {X : Type} [Fintype X] [Nonempty X]
    (k : ℕ) (scan : Scan)
    (submit : Log Exchange.Bytes X → Submission v2Geometry Exchange.Bytes X → Prop)
    (sample : Sampler (Game v2Geometry Record.excluded) X)
    (book : Book (Game v2Geometry Record.excluded) Exchange.Bytes X)
    (restore : Restoration v2Geometry v2Layout submit sample book v2Codes)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * Sound.cost i ≤ ε) (policy : Policy Exchange.Bytes X) (Q : ℕ) :
    prob (event fun w => v2CampaignWin k scan submit (RO.run policy Q [] w)) ≤ Q * ε + J Q :=
  v2_costed_campaign_transform k scan submit sample book restore v2_proximity
    b nonneg density cap policy Q

theorem v2_costed_transform_proved {X : Type} [Fintype X] [Nonempty X]
    (scan : Scan)
    (submit : Log Exchange.Bytes X → Submission v2Geometry Exchange.Bytes X → Prop)
    (sample : Sampler (Game v2Geometry Record.excluded) X)
    (book : Book (Game v2Geometry Record.excluded) Exchange.Bytes X)
    (restore : Restoration v2Geometry v2Layout submit sample book v2Codes)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * Sound.cost i ≤ ε) (policy : Policy Exchange.Bytes X) (Q : ℕ) :
    prob (event fun w => v2CampaignWin 1 scan submit (RO.run policy Q [] w)) ≤ Q * ε + J Q :=
  v2_costed_transform scan submit sample book restore v2_proximity
    b nonneg density cap policy Q

theorem v2_costed_campaign_byteOracle_proved (u : Exchange.User) (k : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (Q : ℕ) :
    prob (event fun y => v2CostedCampaignWireFailure u (fun _ : Fin k => p) env scan Q
      (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_costed_campaign_byteOracle u k p env scan v2_proximity Q

theorem v2_costed_byteOracle_proved (u : Exchange.User)
    (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (scan : Scan) (Q : ℕ) :
    prob (event fun y => v2CostedCampaignWireFailure u (fun _ : Fin 1 => p) (fun _ => env) scan Q
      (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_costed_byteOracle u p env scan v2_proximity Q

#print axioms v2_costed_campaign_transform_proved
#print axioms v2_costed_transform_proved
#print axioms v2_costed_campaign_byteOracle_proved
#print axioms v2_costed_byteOracle_proved

end V2.Cost2

namespace V2.Cost2.Security

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Cost V2.Cost2

theorem byteOracle_security_with_extractor_proved (u : Exchange.User) (k h U Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan)
    (semFail : Finset (Exchange.Words Q))
    (glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp))) (hglog : glog.length ≤ Q)
    (wsubs : Fin k → WireSubmission)
    (hsem : prob semFail ≤
      poseidonBound (U + (extractCampaignV2M v2TableA v2TableB glog wsubs scan).cost.total) h) :
    prob ((event fun y => v2CostedCampaignWireFailure u (fun _ : Fin k => p) env scan Q
        (Exchange.byteRun u Q [] y)) ∪ semFail) ≤
      Q * (factor * readLimit) + J Q + poseidonBound (U + C_log * Q + C_acc * k) h :=
  byteOracle_security_with_extractor u k h U Q p env scan v2_proximity semFail glog hglog wsubs hsem

#print axioms byteOracle_security_with_extractor_proved

end V2.Cost2.Security
