# Round 43 prerequisite audit

Full X20 output; no RR_honest round-43 endpoint is declared.

```text
AspisRR.Round41.sharper_freshKS : ∀ (B Q_H Q_P n c c_sample : ℕ)
  (sample :
    ℕ →
      Fin n →
        AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
          AspisRR.Public),
  AspisRR.VisitTrace.SamplerQueryCap sample c_sample →
    ∀ (runs : AspisRR.Public → AspisRR.History → AspisRR.Law PVSim.Round23.Run)
      (code :
        Fin n →
          AspisRR.Public →
            AspisRR.History →
              AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
                (AspisRR.Repaired.JointCall PVSim.Round23.Run)),
      AspisRR.Repaired.ChronologicalProviderFixed n c code →
        AspisRR.Repaired.ConditionalTableLawFixed (PVSim.Round23.simulator runs) n code →
          AspisRR.Repaired.SourcePathsFixed (PVSim.Round23.simulator runs) PVSim.Round23.drawn PVSim.Round23.path →
            ∀ (nc pc : ℕ → Fin n) (adv : AspisRR.Adversary) (D : AspisR1.LiteralByteProtocol.Decoder),
              have P :=
                AspisRR.VisitTrace.erase
                  (AspisRR.VisitTrace.game sample code nc pc adv 0 [] [] 0
                    { table := FS.emptyTable, log := [], replies := [] });
              have T :=
                AspisRR.VisitTrace.experiment D AspisR33.dV_aspisR33
                  (AspisRR.VisitTrace.game sample code nc pc adv 0 [] [] 0
                    { table := FS.emptyTable, log := [], replies := [] });
              have whole := AspisRR.Round35.exactWhole D (AspisRR.Round34.forgeryProver P);
              (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                  (AspisV8R19.MemoizedProgramLaw.eval H P).1.length ≤ B) →
                (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                    (AspisV8R19.MemoizedProgramLaw.eval H (AspisRR.VisitTrace.erase T)).2.1.hashCalls ≤ Q_H ∧
                      (AspisV8R19.MemoizedProgramLaw.eval H (AspisRR.VisitTrace.erase T)).2.1.proverCalls ≤ Q_P) →
                  (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                      ∀ v ∈ (AspisRR.VisitTrace.run H T).2.2.2,
                        AspisRR.Repaired.DecoderPathsFixed H (AspisRR.VisitTrace.run H T).1 v.history v.call
                          (PVSim.Round23.path v.publicInput v.history v.call)
                          (AspisRR.Repaired.ParsedAttachment.finalObserver (AspisRR.VisitTrace.run H T).2.1.1.forgery
                            (whole (AspisRR.VisitTrace.snapshot H T)) v.history v.after)) →
                    AspisV8R19.MemoizedProgramLaw.lazyMean (AspisRR.VisitTrace.erase T) FS.emptyTable
                        (AspisRR.HonestIdeal.coinScore (AspisRR.RootSplit.FreshKS (AspisRR.Round40.own T))) ≤
                      AspisR1.BinCombinedMerkleCollision.kappa (B + 1111) + ↑Q_H * AspisPerStep.RowStarts.capMax +
                              AspisRowStarts40.verifierCharge40 +
                            1 / 2 ^ 126 +
                          AspisRR.Round41.simulatorTerm (B + 1111) +
                        AspisRR.Round41.samplerTerm c_sample Q_P
'AspisRR.Round41.sharper_freshKS' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRR.RootSplit.root_split_score : ∀ (produced : AspisRR.Run → List AspisV8R19.SourceDuplexStep.State)
  (r : AspisRR.Run),
  AspisRR.Operational.honestTest r ≤
    AspisRR.HonestIdeal.coinScore (AspisRR.RootSplit.FreshKS produced) r +
      (AspisRR.HonestIdeal.coinScore (AspisRR.RootSplit.ReusedAccept produced) r +
        AspisRR.HonestIdeal.coinScore AspisRR.HonestIdeal.WHSuccess r)
'AspisRR.RootSplit.root_split_score' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisRR.RootSplit.RR_honest_round7_split : ∀ {Seed Tape : Type} [inst : Fintype Tape] [Nonempty Tape]
  (sample :
    ℕ →
      Seed →
        AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
          (AspisRR.Public × AspisRR.Witness)),
  (∀ (i : ℕ) (seed : Seed), AspisRR.Operational.ValidSample (sample i seed)) →
    ∀
      (entry :
        AspisRR.Public →
          AspisRR.Witness →
            Seed →
              AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
                AspisRR.Reply)
      (sim :
        Seed →
          AspisRR.Public →
            AspisRR.History →
              AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
                AspisRR.Reply)
      (nc pc : Tape → ℕ → Seed) (D : AspisR1.LiteralByteProtocol.Decoder)
      (d : AspisR1.OraclePortStoredExperimentC4.Decision) (adv : AspisRR.Adversary) (Q_P : ℕ),
      AspisRR.Operational.CallLimit Q_P adv 0 →
        ∀ (δ : ℚ) (εSim εErase εAlias : ℕ → ℚ),
          0 ≤ δ →
            δ < 1 →
              (∀ j < Q_P, 0 ≤ εSim j + εErase j + εAlias j) →
                AspisRR.Operational.PublicHybridDensity Q_P sample entry sim nc pc D d adv δ εSim εErase εAlias →
                  ∀ (produced : AspisRR.Run → List AspisV8R19.SourceDuplexStep.State),
                    have P := AspisRR.Operational.publicIdealRunFamily sample sim nc pc D d adv;
                    (AspisV8R19.OracleResampling.mean fun t =>
                        AspisRR.honestMass (AspisRR.realExperiment sample entry nc pc D d adv t)) ≤
                      AspisRR.poleFactor δ ^ (8 * Q_P) *
                        ((AspisV8R19.OracleResampling.mean fun t =>
                              AspisV8R19.MemoizedProgramLaw.lazyMean (P t) (fun x => none)
                                (AspisRR.HonestIdeal.coinScore (AspisRR.RootSplit.FreshKS produced))) +
                            ((AspisV8R19.OracleResampling.mean fun t =>
                                AspisV8R19.MemoizedProgramLaw.lazyMean (P t) (fun x => none)
                                  (AspisRR.HonestIdeal.coinScore (AspisRR.RootSplit.ReusedAccept produced))) +
                              AspisV8R19.OracleResampling.mean fun t =>
                                AspisV8R19.MemoizedProgramLaw.lazyMean (P t) (fun x => none)
                                  (AspisRR.HonestIdeal.coinScore AspisRR.HonestIdeal.WHSuccess)) +
                          ∑ j ∈ Finset.range Q_P, (εSim j + εErase j + εAlias j))
'AspisRR.RootSplit.RR_honest_round7_split' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisRR.Operational.honest_public_campaign_transport : ∀ {Seed Tape : Type} [inst : Fintype Tape] [Nonempty Tape]
  (sample :
    ℕ →
      Seed →
        AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
          (AspisRR.Public × AspisRR.Witness))
  (entry :
    AspisRR.Public →
      AspisRR.Witness →
        Seed →
          AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
            AspisRR.Reply)
  (sim :
    Seed →
      AspisRR.Public →
        AspisRR.History →
          AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
            AspisRR.Reply)
  (nc pc : Tape → ℕ → Seed) (D : AspisR1.LiteralByteProtocol.Decoder)
  (d : AspisR1.OraclePortStoredExperimentC4.Decision) (adv : AspisRR.Adversary) (Q_P : ℕ),
  AspisRR.Operational.CallLimit Q_P adv 0 →
    ∀ (δ : ℚ) (εSim εErase εAlias : ℕ → ℚ),
      0 ≤ δ →
        δ < 1 →
          (∀ j < Q_P, 0 ≤ εSim j + εErase j + εAlias j) →
            AspisRR.Operational.PublicHybridDensity Q_P sample entry sim nc pc D d adv δ εSim εErase εAlias →
              (AspisV8R19.OracleResampling.mean fun t =>
                  AspisRR.honestMass (AspisRR.realExperiment sample entry nc pc D d adv t)) ≤
                AspisRR.poleFactor δ ^ (8 * Q_P) *
                  ((AspisV8R19.OracleResampling.mean fun t =>
                      AspisRR.honestMass
                        (AspisRR.experiment D d
                          (AspisRR.Operational.allSimGame sample sim (nc t) (pc t) adv 0 [] [] 0
                            { table := fun x => none, log := [], replies := [] }))) +
                    ∑ j ∈ Finset.range Q_P, (εSim j + εErase j + εAlias j))
'AspisRR.Operational.honest_public_campaign_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisRR.Round33.coverage_campaign : ∀ {Candidate History Root : Type} [inst : Fintype History]
  (candidates : Finset Candidate) (Q_H : ℕ),
  candidates.card ≤ Q_H + 1 →
    ∀ (weight : Candidate → History → ℚ),
      (∀ (i : Candidate) (h : History), 0 ≤ weight i h) →
        (∀ (i : Candidate), ∑ h, weight i h = 1) →
          ∀ (chosen : Candidate → History → Root) (opened : Candidate → History → Root → Finset (Fin 262144)),
            (∀ (i : Candidate) (h : History), (opened i h (chosen i h)).card ≤ 88) →
              ∑ i ∈ candidates,
                  ∑ h,
                    weight i h * ↑(AspisRR.RootCoverage.covered 22 (opened i h (chosen i h))).card /
                      ↑(AspisRR.RootCoverage.choices 22).card ≤
                (↑Q_H + 1) * AspisRR.Round33.coverage88
'AspisRR.Round33.coverage_campaign' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRR.RootCoverage.aspis_reused_root_opening_bound : ∀ (Q : ℕ) (opened : Finset (Fin 262144))
  (G : Finset (Fin (2 ^ 256))),
  G.card ≤ Q →
    ↑(AspisRR.RootCoverage.openingEnvelope 22 opened G).card / (↑(AspisRR.RootCoverage.choices 22).card * 2 ^ 256) ≤
      ↑(opened.card.choose 22) / ↑(Nat.choose 262144 22) + ↑Q / 2 ^ 256
'AspisRR.RootCoverage.aspis_reused_root_opening_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRR.CostedPreimage.extracted_preimage : ∀ (x : AspisRR.Public) (w : AspisRR.Witness)
  (n : AspisRR.CostedPreimage.Key),
  AspisRR.HonestIdeal.NullifierKey x w →
    (∀ (p : R0P.Public AspisR1.SemanticPublicWire.M31),
        AspisR1.SemanticPublicWire.parsePublic x.pubBytes = some p → p.nullifier = n) →
      ∀ (work budget : ℕ),
        work ≤ budget → AspisRR.CostedPreimage.success n budget { preimage := some (w.sk, w.salt), work := work }
'AspisRR.CostedPreimage.extracted_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
```
