# Round 44 checked statements

Partial prerequisites only; the requested accepted-reuse probability join is not established.

Source: `lean/refine/AspisRR44CoverageKernel.lean`, SHA256 `e4a3861659494ddea002dc048d3637b05d32b79d16753b10d18aef049cc2f149`.

```text
'AspisRR.Round44.accepted_reuse_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
accepted_reuse_receipt : ∀ (T : VisitTrace.Trace PVSim.Round23.Run (Outcome × Bool))
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (coins : HonestIdeal.Coins),
  RootSplit.ReusedAccept (Round40.own T) (AspisV8R19.MemoizedProgramLaw.eval H (VisitTrace.erase T)) coins →
    ∃ p,
      AspisOneTx.parseSummed (AspisV8R19.MemoizedProgramLaw.eval H (VisitTrace.erase T)).2.1.forgery.stored = some p ∧
        ∃ tree < 3,
          ∃ v ∈ (VisitTrace.run H T).2.2.2,
            AspisR1.OraclePortBatchDraft.committedRoot p tree ∈
              (PVSim.Round23.drawn v.publicInput v.history v.call).roots
'AspisRR.Round44.coverage_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round44.coverage_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round44.conditional_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round44.coverage_campaign' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.Round44.sha256_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
coverage_nonneg : ∀ (k : ℕ), 0 ≤ coverage k
coverage_le : ∀ (k : ℕ) (opened : Finset (Fin 262144)),
  opened.card ≤ 264 * k → ↑(covered 22 opened).card / ↑(choices 22).card ≤ coverage k
@conditional_coverage : ∀ {History Root : Type} [inst : Fintype History] (k : ℕ) (weight : History → ℚ),
  (∀ (h : History), 0 ≤ weight h) →
    ∑ h, weight h = 1 →
      ∀ (chosen : History → Root) (opened : History → Root → Finset (Fin 262144)),
        (∀ (h : History), (opened h (chosen h)).card ≤ 264 * k) →
          ∑ h, weight h * ↑(covered 22 (opened h (chosen h))).card / ↑(choices 22).card ≤ coverage k
@coverage_campaign : ∀ {Candidate History Root : Type} [inst : Fintype History] (k : ℕ) (candidates : Finset Candidate)
  (Q_H : ℕ),
  candidates.card ≤ Q_H + 1 →
    ∀ (weight : Candidate → History → ℚ),
      (∀ (i : Candidate) (h : History), 0 ≤ weight i h) →
        (∀ (i : Candidate), ∑ h, weight i h = 1) →
          ∀ (chosen : Candidate → History → Root) (opened : Candidate → History → Root → Finset (Fin 262144)),
            (∀ (i : Candidate) (h : History), (opened i h (chosen i h)).card ≤ 264 * k) →
              ∑ i ∈ candidates, ∑ h, weight i h * ↑(covered 22 (opened i h (chosen i h))).card / ↑(choices 22).card ≤
                (↑Q_H + 1) * coverage k
sha256_envelope : ∀ (k Q : ℕ) (opened : Finset (Fin 262144)) (G : Finset (Fin (2 ^ 256))),
  G.card ≤ Q →
    opened.card ≤ 264 * k →
      ↑(openingEnvelope 22 opened G).card / (↑(choices 22).card * 2 ^ 256) ≤ coverage k + ↑Q / 2 ^ 256
```
