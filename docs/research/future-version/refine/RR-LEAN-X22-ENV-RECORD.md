Compiled: 266 / Failed: 1 / Blocked: 0 / Missing-source: 0 (ordered closure: 267).
Failures by class: LEGACY — AspisRR333Routing: AspisRR333Routing.lean:37:42: error(lean.unknownIdentifier): Unknown identifier `RoundKS60.old_child_target_rejects_nodeC`
FIXTURE SCOPE: every honest call of this lane's many-call model is at one fixed EMPTY public input (a transcript fixture, not a spend)
Target not yet established

Merge: no conflicted paths. Source revision: `eec58859632e61bc2d6b858b74fcce770dab82c4`. The order covers the project-import closure of 108 round 320–336 source roots, excluding fresh X22 objects. No Lean sources were changed by this job. Each attempted module has exit, wall time, peak RSS, swap, source hash and attempt ID in [RR-LEAN-X22-RECEIPTS.json](RR-LEAN-X22-RECEIPTS.json).

The ordered environment is [RR-LEAN-X22-LEAN-PATH.txt](RR-LEAN-X22-LEAN-PATH.txt); the import order is [RR-LEAN-X22-ORDER.tsv](RR-LEAN-X22-ORDER.tsv). The lane overlay and read-only fresh X22 objects precede the nine pinned base roots. The compile wrapper uses Lean 4.36.0-rc2, `-j1 -M7000 -DElab.async=false`, one 8 GiB capped scope and zero swap.

Audit target: scratch `audit.lean`, importing `AspisRR325End`; attempt `rrx22-audit-0001`, exit 0, wall 2.506 s, peak RSS 4,906,127,360 bytes, swap 0, source SHA-256 `65eab298f9a8c32a974ba5c473604ce8f06286d5652dd88c01ec97e4cd875f76`, source revision `eec58859632e61bc2d6b858b74fcce770dab82c4`.

```text
AspisRR.Round325.RR_end_NK {n k : ℕ} (C : AspisRR.Round226.CampNK n k) (D : AspisR1.LiteralByteProtocol.Decoder)
  (fallback : AspisR1.OraclePortStoredExperimentC4.Input) (Q_H : ℕ)
  (budget :
    AspisRR.Round320.AdvBudgetNK AspisRR.Round320.item29Node C D
      (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) Q_H) :
  (AspisV8R19.OracleResampling.mean fun t =>
      AspisRR.Round325.terminalKMass AspisRR.Round320.item29Node (AspisRR.Round196.extTape t) C D
        (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode)) ≤
    (9063 / 320000 * ↑Q_H + 152 / 1000 * ↑k + 16365 / 100000 * ↑n) / 2 ^ 100 +
          6 * ↑(AspisRR.Round320.totalReadBound Q_H k n + (k + 1) * 1111) ^ 2 / 2 ^ 256 +
        AspisR1.BinCombinedMerkleCollision.kappa (AspisRR.Round320.totalReadBound Q_H k n + (k + 1) * 1111) +
      ↑(n.choose 2) / 2 ^ 256
'AspisRR.Round325.RR_end_NK' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRR.Round325.RR_end_NK_work {n k : ℕ} (C : AspisRR.Round226.CampNK n k) (D : AspisR1.LiteralByteProtocol.Decoder)
  (fallback : AspisR1.OraclePortStoredExperimentC4.Input) (Q_H : ℕ)
  (budget :
    AspisRR.Round320.AdvBudgetNK AspisRR.Round320.item29Node C D
      (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) Q_H) :
  (AspisV8R19.OracleResampling.mean fun t =>
      AspisRR.Round325.terminalKMass AspisRR.Round320.item29Node (AspisRR.Round196.extTape t) C D
        (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode)) ≤
    ↑(Q_H + k + n) / 2 ^ 100 + ↑(n.choose 2) / 2 ^ 256
'AspisRR.Round325.RR_end_NK_work' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Not verified: `AspisRR333Routing` did not compile in X22; no repair or new theorem was attempted. This is a compile walk and an axiom inspection, not a full manifest replay or proof of the target. Runtime, adversarial, and reproducible-build suites were not run.
