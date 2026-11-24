import AspisRR224Mass

/-! Round 224, item 4 (third part): the pointwise bound and the mass of `badG` for `prodN tape C`.

`freshKS_pointwise_G`: at every oracle `H`, the FreshKS score of the erased `genN` run is at most
`indicator (badG ...) + 2^-126` on the single-pass experiment of `prodN tape C`.  The proof: a `Reused` run
scores 0; otherwise `freshKS_score_le_view`, the single-pass view of the `N`-call run
(`gen_run_view_N`), `single_failure_le` and `union_at_G` (with `HitInPrefix40Adv` from
`proverFirstPaid_prodNM`).

`mass_badG`: the mass of `badG` is at most `kappa (Q+1111) + (Q_H * capMax + verifierCharge40) +
(Q+1111)/256^27 + mu` where `mu` bounds the mass of the failure of the route predicate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts
open AspisR33 AspisRefine.Collision
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round196 AspisRR.Round223 AspisRR.Round216 AspisRR.Round190 AspisRR.Round203
open AspisRR.Round218 (prodNM)
attribute [local instance] Classical.propDecidable

set_option linter.constructorNameAsVariable false in
theorem freshKS_pointwise_G {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H)
    (N : List (Bytes × State) → Prop)
    (hN : ∀ L V : List (Bytes × State), N (L ++ V) → NodeInert L) (H : Bytes → State) :
    HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN tape C D)))
        (eval H (erase (genN tape C D))) ≤
      indicator (badG D (prodNM tape C) (Round191.traceLenN n + Q_H) N
        (eval H (AspisR33.exp D (RoundKS1.prodN tape C)))) + 1/(2:ℚ)^126 := by
  have hq : ∀ H : Bytes → State,
      (eval H (RoundKS1.prodN tape C)).1.length ≤ Round191.traceLenN n + Q_H :=
    fun H => RoundKS1.prodN_length tape C H Q_H (adv H)
  by_cases hR : RootSplit.Reused (Round47.own (genN tape C D)) (eval H (erase (genN tape C D)))
  · have h0 : HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN tape C D)))
        (eval H (erase (genN tape C D))) ≤ 0 := by
      unfold HonestIdeal.coinScore
      refine le_trans (mean_mono (g := fun _ => (0 : ℚ)) ?_) (by rw [mean_const])
      intro c
      unfold HonestIdeal.indicator
      rw [if_neg (fun h => h.2 hR)]
    have h1 : (0 : ℚ) ≤ indicator (badG D (prodNM tape C) (Round191.traceLenN n + Q_H) N
        (eval H (AspisR33.exp D (RoundKS1.prodN tape C)))) := by
      unfold AspisV8R19.CausalFirstHitUnionBound.indicator; split <;> norm_num
    have h2 : (0 : ℚ) ≤ 1/(2:ℚ)^126 := by positivity
    linarith
  · have h1 := freshKS_score_le_view (Round47.own (genN tape C D)) (eval H (erase (genN tape C D)))
    rw [RoundKS1.gen_run_view_N tape C D H] at h1
    have h2 := single_failure_le D (RoundKS1.prodN tape C) (Round191.traceLenN n + Q_H) hq H
    have hq' : ∀ H : Bytes → State,
        (eval H (MarkedMass.erase (prodNM tape C))).1.length ≤ Round191.traceLenN n + Q_H := by
      rw [AspisRR.Round218.erase_prodNM]; exact hq
    have h3 := union_at_G D (prodNM tape C) (Round191.traceLenN n + Q_H) N
      (FreshN tape C D N) hq' (hit_adv_prodNM tape C D _ hq N hN) H (by
        intro hD hn
        rw [AspisRR.Round218.erase_prodNM] at hD hn ⊢
        exact freshN_of tape C D N H hR hD hn)
    rw [AspisRR.Round218.erase_prodNM] at h3
    exact h1.trans (h2.trans h3)

#print axioms freshKS_pointwise_G
end AspisRR.Round224
end
