Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved.

All statements below are model theorems or model bookkeeping helpers. The exact observable, assumptions, limits and remaining consumer ports are classified in `RR-LEAN-ROUND325-RECORD.md`.

`AspisRR325Campaign.lean:35` — `AspisRR.Round325.terminal_entry_event`.

```lean
theorem terminal_entry_event (node : NodeAddress) (ctx : List (Invocation SRun))
    (r : RunView) (coins : HonestIdeal.Coins) :
    (r.2.1.statement ∉ ctx.map Invocation.publicInput ∧ recordedFails node r coins) ↔
      WinRR node (r.1,(⟨r.2.1,ctx.map Invocation.publicInput,ctx.map Invocation.publicInput,
        0,ctx.length⟩,r.2.2)) coins
```

`AspisRR325Campaign.lean:44` — `AspisRR.Round325.terminal_entry_old`.

```lean
theorem terminal_entry_old (ctx : List (Invocation SRun)) (r : RunView)
    (coins : HonestIdeal.Coins) :
    (r.2.1.statement ∉ ctx.map Invocation.publicInput ∧ recordedFails Fixed.nodeAddress r coins) ↔
      AspisRR.WinRR (r.1,(⟨r.2.1,ctx.map Invocation.publicInput,ctx.map Invocation.publicInput,
        0,ctx.length⟩,r.2.2)) coins
```

`AspisRR325Campaign.lean:52` — `AspisRR.Round325.campaign_recordedFails`.

```lean
theorem campaign_recordedFails (node : NodeAddress)
    (verifyNode : BinMerkle32Path.Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (A : RoundKS2.Adv) (k : Nat) (H : Bytes → State) (r : RunView)
    (hr : r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision verifyNode) A k [] [])).2)
    (coins : HonestIdeal.Coins) :
    recordedFails node r coins ↔ nodeFailsAt node D r coins
```

`AspisRR325Campaign.lean:75` — `AspisRR.Round325.terminalFailureK_campaign`.

```lean
theorem terminalFailureK_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (coins : HonestIdeal.Coins)
    (fail : terminalFailureK node
      (blocks node tape C D (RoundKS14.decision (childrenNode node)) H) coins) :
    ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision (childrenNode node))
      (prodNK node tape C D (RoundKS14.decision (childrenNode node)) fallback) k [] [])).2,
      nodeFailsAt node D r coins
```

`AspisRR325Campaign.lean:91` — `AspisRR.Round325.item29_terminal_campaign_mass`.

```lean
theorem item29_terminal_campaign_mass {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    terminalKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) ≤
      RoundKSC2.nodeCampaignWin D (prodNK item29Node tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k
```

`AspisRR325Campaign.lean:112` — `AspisRR.Round325.terminal_seed_averaged`.

```lean
theorem terminal_seed_averaged {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H) :
    mean (fun t : Fin n → State => terminalKMass item29Node (Round196.extTape t) C D
      (RoundKS14.decision RoundKS14.separatedNode)) ≤ campaignBound Q_H k n + Round321.seedCollision n
```

`AspisRR325End.lean:18` — `AspisRR.Round325.positive_indicator_le_count`.

```lean
theorem positive_indicator_le_count (m : Nat) :
    (if 0 < m then (1:ℚ) else 0) ≤ (m:ℚ)
```

`AspisRR325End.lean:25` — `AspisRR.Round325.item29_fresh_indicator`.

```lean
theorem item29_fresh_indicator (tape : Nat → State) {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (coins : HonestIdeal.Coins) :
    (if 0 < blockFreshScore (Round321.drawn item29Node) (nodeFailsAt item29Node D)
        (Round272.cut (blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H)) coins
      then (1:ℚ) else 0) ≤
      if ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision RoundKS14.separatedNode)
        (prodNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2,
        RoundKSC2.nodeFails D r coins then 1 else 0
```

`AspisRR325End.lean:39` — `AspisRR.Round325.RR_end_NK`.

```lean
theorem RR_end_NK {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H) :
    mean (fun t : Fin n → State => terminalKMass item29Node (Round196.extTape t) C D
      (RoundKS14.decision RoundKS14.separatedNode)) ≤
      ((9063/320000:ℚ)*Q_H + (152/1000:ℚ)*k + (16365/100000:ℚ)*n)/(2:ℚ)^100 +
      6 * ((totalReadBound Q_H k n + (k+1)*1111 : Nat):ℚ)^2/(2:ℚ)^256 +
      BinCombinedMerkleCollision.kappa (totalReadBound Q_H k n + (k+1)*1111) +
      (n.choose 2 : ℚ)/(2:ℚ)^256
```

`AspisRR325End.lean:54` — `AspisRR.Round325.RR_end_NK_work`.

```lean
theorem RR_end_NK_work {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H) :
    mean (fun t : Fin n → State => terminalKMass item29Node (Round196.extTape t) C D
      (RoundKS14.decision RoundKS14.separatedNode)) ≤
      ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100 + (n.choose 2:ℚ)/(2:ℚ)^256
```

`AspisRR325End.lean:67` — `AspisRR.Round325.table_zero_honest`.

```lean
theorem table_zero_honest : terminalBound 0 1 0 =
    (152/1000:ℚ)/(2:ℚ)^100 + 12*4444^2/(2:ℚ)^256
```

`AspisRR325End.lean:72` — `AspisRR.Round325.table_one_honest`.

```lean
theorem table_one_honest : terminalBound 0 1 1 =
    (31565/100000:ℚ)/(2:ℚ)^100 + 12*790951^2/(2:ℚ)^256
```

`AspisRR325End.lean:77` — `AspisRR.Round325.table_large`.

```lean
theorem table_large : terminalBound (2^40) (2^20) (2^20) =
    (19462851166208/625:ℚ)/(2:ℚ)^100 +
      12*1926553929902^2/(2:ℚ)^256 + 549755289600/(2:ℚ)^256
```

`AspisRR325Frames.lean:17` — `AspisRR.Round325.recordedWords_erasure`.

```lean
theorem recordedWords_erasure (node : NodeAddress) (a b : RawCutProverCompiler.RunView)
    (same : R16CanonExtractor.Same a b) : recordedWords node a = recordedWords node b
```

`AspisRR325Frames.lean:36` — `AspisRR.Round325.protocolWords_erasure`.

```lean
theorem protocolWords_erasure (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (a b : RawCutProverCompiler.RunView) (same : R16CanonExtractor.Same a b) :
    RoundKS79.wordsFromRun (childrenNode node) D a =
      RoundKS79.wordsFromRun (childrenNode node) D b
```

`AspisRR325Frames.lean:46` — `AspisRR.Round325.accepted_canonical_valid`.

```lean
theorem accepted_canonical_valid (verifyNode : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D (RoundKS14.decision verifyNode) P)).2.2 = true) :
    RawCutWordsFromRunExecutableBin.ValidPrefix
      (view (eval H (HitMass.original D (RoundKS14.decision verifyNode) (canon P))))
```

`AspisRR325Frames.lean:68` — `AspisRR.Round325.recordedWords_accepted`.

```lean
theorem recordedWords_accepted (node : NodeAddress) (verifyNode : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D (RoundKS14.decision verifyNode) P)).2.2 = true) :
    recordedWords node (view (eval H (HitMass.original D (RoundKS14.decision verifyNode) P))) =
      RoundKS79.wordsFromRun (childrenNode node) D
        (view (eval H (HitMass.original D (RoundKS14.decision verifyNode) P)))
```

`AspisRR325Fresh.lean:17` — `AspisRR.Round325.recordedFreshScore_campaign`.

```lean
theorem recordedFreshScore_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : HonestIdeal.Coins) :
    blockFreshScore (Round321.drawn node) (recordedFails node)
      (Round272.cut (blocks node tape C D d H)) coins =
      campaignFreshCount (Round321.drawn node) (recordedFails node)
        ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins
```

`AspisRR325Fresh.lean:31` — `AspisRR.Round325.recordedFresh_campaign`.

```lean
theorem recordedFresh_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (fallback : Input)
    (H : Bytes → State) (coins : HonestIdeal.Coins)
    (hp : 0 < blockFreshScore (Round321.drawn node) (recordedFails node)
      (Round272.cut (blocks node tape C D (RoundKS14.decision (Round322.childrenNode node)) H)) coins) :
    ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision (Round322.childrenNode node))
      (prodNK node tape C D (RoundKS14.decision (Round322.childrenNode node)) fallback) k [] [])).2,
      nodeFailsAt node D r coins
```

`AspisRR325Fresh.lean:51` — `AspisRR.Round325.item29_fresh_campaign_mass`.

```lean
theorem item29_fresh_campaign_mass {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    freshKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) ≤
      RoundKSC2.nodeCampaignWin D (prodNK item29Node tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k
```

`AspisRR325Observable.lean:61` — `AspisRR.Round325.childrenNode_old`.

```lean
theorem childrenNode_old : childrenNode Fixed.nodeAddress = BinMerkle32Path.nodeInput
```

`AspisRR325Observable.lean:65` — `AspisRR.Round325.recordedWords_old`.

```lean
theorem recordedWords_old (r : RawCutProverCompiler.RunView) :
    recordedWords Fixed.nodeAddress r = RawCutWordsFromRunExecutableBin.wordsFromRun r
```

`AspisRR325Observable.lean:74` — `AspisRR.Round325.extract_old`.

```lean
theorem extract_old (r : Run) (coins : HonestIdeal.Coins) :
    extract Fixed.nodeAddress r coins =
      RawRecordedPublicSpendExtractorBin.extract (extractorView r) coins
```

`AspisRR325Observable.lean:81` — `AspisRR.Round325.KSFailure_old`.

```lean
theorem KSFailure_old (r : Run) (coins : HonestIdeal.Coins) :
    KSFailure Fixed.nodeAddress r coins ↔ HonestIdeal.KSFailure r coins
```

`AspisRR325Observable.lean:85` — `AspisRR.Round325.WinRR_old`.

```lean
theorem WinRR_old (r : Run) (coins : HonestIdeal.Coins) :
    WinRR Fixed.nodeAddress r coins ↔ AspisRR.WinRR r coins
```

`AspisRR325Observable.lean:89` — `AspisRR.Round325.weakMass_old`.

```lean
theorem weakMass_old (P : Program Bytes State (Outcome × Bool)) :
    weakMass Fixed.nodeAddress P = AspisRR.weakMass P
```

`AspisRR325Observable.lean:94` — `AspisRR.Round325.terminalMass_old`.

```lean
theorem terminalMass_old (D : LiteralByteProtocol.Decoder) (G : Trace SRun Outcome) :
    terminalMass Fixed.nodeAddress D AspisR33.dV_aspisR33 G =
      AspisRR.weakMass (erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G))
```

`AspisRR325Observable.lean:99` — `AspisRR.Round325.reused_old`.

```lean
theorem reused_old (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : Round56.Observation) :
    reused Fixed.nodeAddress T coins z ↔ Round154.reused T coins z
```

`AspisRR325Observable.lean:105` — `AspisRR.Round325.failure_root_split`.

```lean
theorem failure_root_split (node : NodeAddress) (produced : Run → List State)
    (r : Run) (coins : HonestIdeal.Coins) (win : WinRR node r coins) :
    FreshKS node produced r coins ∨ RootSplit.ReusedAccept produced r coins
```

`AspisRR325Observable.lean:113` — `AspisRR.Round325.recordedWords_eq`.

```lean
theorem recordedWords_eq (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (r : RawCutProverCompiler.RunView) (valid : RawCutWordsFromRunExecutableBin.ValidPrefix r) :
    recordedWords node r = RoundKS79.wordsFromRun (childrenNode node) D r
```

`AspisRR325Replay.lean:16` — `AspisRR.Round325.blocksAt_congr`.

```lean
theorem blocksAt_congr {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H J : Bytes → State) {n k : Nat} (C : CampNK n k) (j : Nat) (h : History)
    (agree : ∀ a ∈ ((blocksAt sample code nc pc D d H C j h).flatMap KBlk.log).map Prod.fst,
      J a = H a) :
    blocksAt sample code nc pc D d J C j h = blocksAt sample code nc pc D d H C j h
```

`AspisRR325Replay.lean:85` — `AspisRR.Round325.blocks_replay`.

```lean
theorem blocks_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    blocks node tape C D d (OracleProgramReplay.oracleOf
      (eval H (erase (genNK node tape C D d))).1) = blocks node tape C D d H
```

`AspisRR325Residuals.lean:27` — `AspisRR.Round325.acceptedResidual_old`.

```lean
theorem acceptedResidual_old (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) (z : Round56.Observation) :
    acceptedResidual Fixed.nodeAddress D AspisR33.dV_aspisR33 iv Q T coins z ↔
      Round165.TerminalOnly.Round117.acceptedResidual D iv Q T coins z
```

`AspisRR325Residuals.lean:35` — `AspisRR.Round325.TerminalMissingTarget_old`.

```lean
theorem TerminalMissingTarget_old (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps : ℚ) :
    TerminalMissingTarget Fixed.nodeAddress T D AspisR33.dV_aspisR33 eps ↔
      Round165.TerminalOnly.TerminalMissingTarget T D eps
```

`AspisRR325Residuals.lean:45` — `AspisRR.Round325.reused_inclusion_with_reuse`.

```lean
theorem reused_inclusion_with_reuse (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (iv : State) (Q : Nat) (T : Trace SRun (Outcome × Bool))
    (coins : HonestIdeal.Coins) (z : Round56.Observation) (hit : reused node T coins z) :
    acceptedResidual node D d iv Q T coins z ∨ Semantics.TerminalArm node D d z ∨
      Semantics.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Semantics.Outside2 node D z ∨ Semantics.Reuse node D z
```

`AspisRR325Residuals.lean:55` — `AspisRR.Round325.reused_mass_with_reuse`.

```lean
theorem reused_mass_with_reuse (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (iv : State) (Q : Nat) (T : Trace SRun (Outcome × Bool))
    (coins : HonestIdeal.Coins) :
    Round154.mass T (reused node T coins) ≤
      Round154.mass T (acceptedResidual node D d iv Q T coins) +
      Round154.mass T (Semantics.TerminalArm node D d) +
      Round154.mass T (Semantics.Collision iv Q) + Round154.mass T Round67.DuplicateHonestLeaf +
      Round154.mass T (Semantics.Outside2 node D) + Round154.mass T (Semantics.Reuse node D)
```

`AspisRR325Semantics.lean:170` — `AspisRR.Round325.Semantics.events_old`.

```lean
theorem events_old (D : LiteralByteProtocol.Decoder) (z : Observation) :
    (Owned Fixed.nodeAddress D z ↔ Round56.Owned D z) ∧
    (Reuse Fixed.nodeAddress D z ↔ Round56.Reuse D z) ∧
    (Outside2 Fixed.nodeAddress D z ↔ Round80.Outside2 D z) ∧
    (MissingLabelSHA Fixed.nodeAddress D z ↔ Round56.MissingLabelSHA D z) ∧
    (TerminalArm Fixed.nodeAddress D AspisR33.dV_aspisR33 z ↔ Round164.TerminalArm D z)
```
