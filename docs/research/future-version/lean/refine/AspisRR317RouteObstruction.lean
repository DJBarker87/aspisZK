import AspisRR317ChainRoute

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round317
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisRR.RoundKSC3 AspisRR.RoundKSW4 AspisRR.RoundKS14
open AspisRR.Round216 AspisRR.Round223
attribute [local instance] Classical.propDecidable


open FS2.Duplex AspisR1.CanonicalAddressEmbedding
open AspisRR.RoundKS6 AspisRR.RoundKS9 AspisCharge40 AspisPerStep.RowCharge


theorem chainRoute_table_covered : ∀ b w, Tb9 0 b = some w → (b,w) ∈ chainRouteLog := by
  intro b w hw
  simp only [Tb9] at hw
  split_ifs at hw with ha hb hc
  · cases Option.some.inj hw
    subst b
    simp [chainRouteLog]
  · cases Option.some.inj hw
    subst b
    simp [chainRouteLog]
  · cases Option.some.inj hw
    subst b
    simp [chainRouteLog]

/-- A pure inertness-to-route estimate fails even when every table cell and live read is in L. -/
theorem routeWeight_not_controlled_by_Ev (c : ℚ) :
    ¬ (∀ (L : List (Bytes × State)) (T : Table Bytes State) (a : Bytes) (v : State),
      NodeInert L → (∀ b w, T b = some w → (b,w) ∈ L) → (a,v) ∈ L →
      routeWeightDec NodeDec T [(false,(a,v))] ≤ c * indicator (Ev L)) := by
  intro bound
  obtain ⟨hI, hE, hW, hpos⟩ := chainRoute_counterexample
  have hb := bound chainRouteLog (Tb9 0) (addrD9 0).toBytes (st 3)
    hI chainRoute_table_covered (by simp [chainRouteLog])
  rw [hW] at hb
  simp only [indicator, hE, ite_false, mul_zero] at hb
  have hn : (0:ℚ) < (324/100000:ℚ)/(2:ℚ)^100 := by positivity
  linarith

/-- The inertness route does apply to the node-address part. -/
theorem node_singleton_route_zero (L : List (Bytes × State)) (T : Table Bytes State)
    (a : Bytes) (v : State) (hI : NodeInert L) (hA : NodeAddr L a)
    (hT : ∀ b w, T b = some w → (b,w) ∈ L) :
    routeWeightDec NodeDec T [(false,(a,v))] = 0 := by
  have hd := NodeInert_NodeDec L hI a hA T hT
  simp [routeWeightDec, hd]

#print axioms chainRoute_table_covered
#print axioms routeWeight_not_controlled_by_Ev
#print axioms node_singleton_route_zero
end AspisRR.Round317
end
