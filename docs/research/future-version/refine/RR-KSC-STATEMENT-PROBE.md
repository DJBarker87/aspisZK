# Statement closure probe

The output below is verbatim from attempt `rr-final-statement-probe-001`. The closure starts with constants occurring in the theorem type, excludes the root itself, and follows each encountered type; definitions and opaques contribute their values, inductives their constructors, and recursors their constructor and rule data. Theorem proofs are never traversed. Edges are labeled, and breadth-first discovery gives a shortest chain measured in constant-to-constant edges. A `value` edge can contain embedded proof terms; it does not imply all occurrences on that edge are computational.

For these results, `Byte` (`Fin 256`), `Digest` (32 bytes), and `Children` (two digests) are layout-neutral shapes. `Path` and its constructors describe slot-indexed paths, and `fillChild` updates a selected child; these are also layout-neutral and do not appear in these statement closures. In contrast, `childByte`, `nodeBytes`, and `nodeInput` specify child-major bytes and the old `0x12` node tag; `readChildren` and `parse` implement that layout, and `BinRawByteCollisionTargets.pred` includes that parser. The four `_proof_` constants in the single-pass result enter through embedded proof terms in these layout-dependent definitions; they are counted with the layout-associated constants, though they are proof auxiliaries rather than separate byte encoders. `foldPath` and `inputTrace` are layout-dependent because they use `nodeInput`, but neither appears here. This classification is scoped to the requested names, and absence of emitted constants does not establish item-29 fidelity.

```text
THEOREM AspisRR.RoundKSC5.single_pass_final
statement closure constants: 6014
previous-layout constants: 13
  AspisR1.BinMerkle32Path.Byte [BinMerkle32Path]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS79.wordsFromRun --value--> AspisR1.BinMerkle32Path.Byte
  AspisR1.BinMerkle32Path.Children [BinMerkle32Path]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS79.wordsFromRun --type--> AspisR1.BinMerkle32Path.Children
  AspisR1.BinMerkle32Path.Digest [BinMerkle32Path]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS79.wordsFromRun --type--> AspisR1.BinMerkle32Path.Children --value--> AspisR1.BinMerkle32Path.Digest
  AspisR1.BinMerkle32Path.childByte [BinMerkle32Path]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred --value--> AspisR1.BinRawByteCollisionTargets.child --value--> AspisR1.BinMerkleNodeCodec.parse --value--> AspisR1.BinMerkle32Path.nodeInput --value--> AspisR1.BinMerkle32Path.nodeBytes --value--> AspisR1.BinMerkle32Path.childByte
  AspisR1.BinMerkle32Path.nodeBytes [BinMerkle32Path]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred --value--> AspisR1.BinRawByteCollisionTargets.child --value--> AspisR1.BinMerkleNodeCodec.parse --value--> AspisR1.BinMerkle32Path.nodeInput --value--> AspisR1.BinMerkle32Path.nodeBytes
  AspisR1.BinMerkle32Path.nodeInput [BinMerkle32Path]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred --value--> AspisR1.BinRawByteCollisionTargets.child --value--> AspisR1.BinMerkleNodeCodec.parse --value--> AspisR1.BinMerkle32Path.nodeInput
  AspisR1.BinMerkleNodeCodec.parse [BinMerkleNodeCodec]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred --value--> AspisR1.BinRawByteCollisionTargets.child --value--> AspisR1.BinMerkleNodeCodec.parse
  AspisR1.BinMerkleNodeCodec.readChildren [BinMerkleNodeCodec]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred --value--> AspisR1.BinRawByteCollisionTargets.child --value--> AspisR1.BinMerkleNodeCodec.parse --value--> AspisR1.BinMerkleNodeCodec.readChildren
  AspisR1.BinRawByteCollisionTargets.pred [BinRawByteCollisionTargets]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred
  AspisR1.BinMerkle32Path.childByte._proof_3 [BinMerkle32Path]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred --value--> AspisR1.BinRawByteCollisionTargets.child --value--> AspisR1.BinMerkleNodeCodec.parse --value--> AspisR1.BinMerkle32Path.nodeInput --value--> AspisR1.BinMerkle32Path.nodeBytes --value--> AspisR1.BinMerkle32Path.childByte --value--> AspisR1.BinMerkle32Path.childByte._proof_3
  AspisR1.BinMerkle32Path.childByte._proof_4 [BinMerkle32Path]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred --value--> AspisR1.BinRawByteCollisionTargets.child --value--> AspisR1.BinMerkleNodeCodec.parse --value--> AspisR1.BinMerkle32Path.nodeInput --value--> AspisR1.BinMerkle32Path.nodeBytes --value--> AspisR1.BinMerkle32Path.childByte --value--> AspisR1.BinMerkle32Path.childByte._proof_4
  AspisR1.BinMerkle32Path.nodeInput._proof_1 [BinMerkle32Path]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred --value--> AspisR1.BinRawByteCollisionTargets.child --value--> AspisR1.BinMerkleNodeCodec.parse --value--> AspisR1.BinMerkle32Path.nodeInput --value--> AspisR1.BinMerkle32Path.nodeInput._proof_1
  AspisR1.BinMerkleNodeCodec.readChildren._proof_1 [BinMerkleNodeCodec]
    AspisRR.RoundKSC5.single_pass_final --statement--> AspisRR.RoundKSW4.SinglePassDecAt --value--> AspisRR.RoundKS60.nodeCTarget --value--> AspisR1.BinRawByteCollisionTargets.pred --value--> AspisR1.BinRawByteCollisionTargets.child --value--> AspisR1.BinMerkleNodeCodec.parse --value--> AspisR1.BinMerkleNodeCodec.readChildren --value--> AspisR1.BinMerkleNodeCodec.readChildren._proof_1
emitted constants: 0

direct statement constants: 3
  AspisRR.RoundKSC5.iv0 [AspisRRKSC5Final]
  AspisRR.RoundKSW4.NodeDec [AspisRRKSW4Statement]
  AspisRR.RoundKSW4.SinglePassDecAt [AspisRRKSW4Statement]
THEOREM AspisRR.RoundKSC5.campaign_D4_final
statement closure constants: 5074
previous-layout constants: 3
  AspisR1.BinMerkle32Path.Byte [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_D4_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --value--> AspisR1.BinMerkle32Path.Byte
  AspisR1.BinMerkle32Path.Children [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_D4_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --type--> AspisR1.BinMerkle32Path.Children
  AspisR1.BinMerkle32Path.Digest [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_D4_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --type--> AspisR1.BinMerkle32Path.Children --value--> AspisR1.BinMerkle32Path.Digest
emitted constants: 0

direct statement constants: 33
  Bool [Init.Prelude]
  Nat [Init.Prelude]
  Prod [Init.Prelude]
  Rat [Init.Data.Rat.Basic]
  instHAdd [Init.Prelude]
  instHDiv [Init.Prelude]
  instHPow [Init.Prelude]
  instLENat [Init.Prelude]
  instOfNatNat [Init.Prelude]
  HAdd.hAdd [Init.Prelude]
  HDiv.hDiv [Init.Prelude]
  HPow.hPow [Init.Prelude]
  LE.le [Init.Prelude]
  List.nil [Init.Prelude]
  Monoid.toNPow [Mathlib.Algebra.Group.Monoid]
  NPow.toPow [Mathlib.Algebra.Group.Monoid]
  Nat.cast [Init.Data.Cast]
  OfNat.ofNat [Init.Prelude]
  Rat.instAdd [Init.Data.Rat.Basic]
  Rat.instDiv [Init.Data.Rat.Basic]
  Rat.instLE [Init.Data.Rat.Basic]
  Rat.instNatCast [Init.Data.Rat.Basic]
  Rat.instOfNat [Init.Data.Rat.Basic]
  Rat.monoid [Mathlib.Data.Rat.Defs]
  AspisR1.LiteralByteProtocol.Decoder [R1LiteralByteProtocol]
  AspisR1.OraclePortStoredExperimentC4.Input [OraclePortStoredExperimentC4]
  AspisRR.RoundKS14.decision [AspisRRKS14Decision]
  AspisRR.RoundKS14.separatedNode [AspisRRKS14Decision]
  AspisRR.RoundKS2.Adv [AspisRRKS2Campaign]
  AspisRR.RoundKS4.advReads [AspisRRKS4Origin]
  AspisRR.RoundKSC2.nodeCampaignWin [AspisRRKSC2Observable]
  AspisV8R19.DuplexFrames.Bytes [AspisV8R19.DuplexFrames]
  AspisV8R19.SourceDuplexStep.State [AspisV8R19.SourceDuplexStep]
THEOREM AspisRR.RoundKSC5.campaign_bound_final
statement closure constants: 5074
previous-layout constants: 3
  AspisR1.BinMerkle32Path.Byte [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_bound_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --value--> AspisR1.BinMerkle32Path.Byte
  AspisR1.BinMerkle32Path.Children [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_bound_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --type--> AspisR1.BinMerkle32Path.Children
  AspisR1.BinMerkle32Path.Digest [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_bound_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --type--> AspisR1.BinMerkle32Path.Children --value--> AspisR1.BinMerkle32Path.Digest
emitted constants: 0

direct statement constants: 37
  Bool [Init.Prelude]
  Nat [Init.Prelude]
  Prod [Init.Prelude]
  Rat [Init.Data.Rat.Basic]
  instHAdd [Init.Prelude]
  instHDiv [Init.Prelude]
  instHMul [Init.Prelude]
  instHPow [Init.Prelude]
  instLENat [Init.Prelude]
  instOfNatNat [Init.Prelude]
  HAdd.hAdd [Init.Prelude]
  HDiv.hDiv [Init.Prelude]
  HMul.hMul [Init.Prelude]
  HPow.hPow [Init.Prelude]
  LE.le [Init.Prelude]
  List.nil [Init.Prelude]
  Monoid.toNPow [Mathlib.Algebra.Group.Monoid]
  NPow.toPow [Mathlib.Algebra.Group.Monoid]
  Nat.cast [Init.Data.Cast]
  Nat.instMonoid [Mathlib.Algebra.Group.Nat.Defs]
  OfNat.ofNat [Init.Prelude]
  Rat.instAdd [Init.Data.Rat.Basic]
  Rat.instDiv [Init.Data.Rat.Basic]
  Rat.instLE [Init.Data.Rat.Basic]
  Rat.instMul [Init.Data.Rat.Basic]
  Rat.instNatCast [Init.Data.Rat.Basic]
  Rat.instOfNat [Init.Data.Rat.Basic]
  Rat.monoid [Mathlib.Data.Rat.Defs]
  AspisR1.LiteralByteProtocol.Decoder [R1LiteralByteProtocol]
  AspisR1.OraclePortStoredExperimentC4.Input [OraclePortStoredExperimentC4]
  AspisRR.RoundKS14.decision [AspisRRKS14Decision]
  AspisRR.RoundKS14.separatedNode [AspisRRKS14Decision]
  AspisRR.RoundKS2.Adv [AspisRRKS2Campaign]
  AspisRR.RoundKS4.advReads [AspisRRKS4Origin]
  AspisRR.RoundKSC2.nodeCampaignWin [AspisRRKSC2Observable]
  AspisV8R19.DuplexFrames.Bytes [AspisV8R19.DuplexFrames]
  AspisV8R19.SourceDuplexStep.State [AspisV8R19.SourceDuplexStep]
THEOREM AspisRR.RoundKSC5.campaign_count_final
statement closure constants: 5122
previous-layout constants: 3
  AspisR1.BinMerkle32Path.Byte [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_count_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --value--> AspisR1.BinMerkle32Path.Byte
  AspisR1.BinMerkle32Path.Children [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_count_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --type--> AspisR1.BinMerkle32Path.Children
  AspisR1.BinMerkle32Path.Digest [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_count_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --type--> AspisR1.BinMerkle32Path.Children --value--> AspisR1.BinMerkle32Path.Digest
emitted constants: 0

direct statement constants: 41
  Bool [Init.Prelude]
  Nat [Init.Prelude]
  Prod [Init.Prelude]
  Rat [Init.Data.Rat.Basic]
  instAddNat [Init.Prelude]
  instHAdd [Init.Prelude]
  instHDiv [Init.Prelude]
  instHMul [Init.Prelude]
  instHPow [Init.Prelude]
  instLENat [Init.Prelude]
  instMulNat [Init.Prelude]
  instOfNatNat [Init.Prelude]
  AspisRowStarts40.verifierCharge40 [AspisRowStarts40]
  HAdd.hAdd [Init.Prelude]
  HDiv.hDiv [Init.Prelude]
  HMul.hMul [Init.Prelude]
  HPow.hPow [Init.Prelude]
  LE.le [Init.Prelude]
  List.nil [Init.Prelude]
  Monoid.toNPow [Mathlib.Algebra.Group.Monoid]
  NPow.toPow [Mathlib.Algebra.Group.Monoid]
  Nat.cast [Init.Data.Cast]
  OfNat.ofNat [Init.Prelude]
  Rat.instAdd [Init.Data.Rat.Basic]
  Rat.instDiv [Init.Data.Rat.Basic]
  Rat.instLE [Init.Data.Rat.Basic]
  Rat.instMul [Init.Data.Rat.Basic]
  Rat.instNatCast [Init.Data.Rat.Basic]
  Rat.instOfNat [Init.Data.Rat.Basic]
  Rat.monoid [Mathlib.Data.Rat.Defs]
  AspisPerStep.RowStarts.capMax [AspisRowStarts]
  AspisR1.BinCombinedMerkleCollision.kappa [BinCombinedMerkleCollision]
  AspisR1.LiteralByteProtocol.Decoder [R1LiteralByteProtocol]
  AspisR1.OraclePortStoredExperimentC4.Input [OraclePortStoredExperimentC4]
  AspisRR.RoundKS14.decision [AspisRRKS14Decision]
  AspisRR.RoundKS14.separatedNode [AspisRRKS14Decision]
  AspisRR.RoundKS2.Adv [AspisRRKS2Campaign]
  AspisRR.RoundKS4.advReads [AspisRRKS4Origin]
  AspisRR.RoundKSC2.nodeCampaignWin [AspisRRKSC2Observable]
  AspisV8R19.DuplexFrames.Bytes [AspisV8R19.DuplexFrames]
  AspisV8R19.SourceDuplexStep.State [AspisV8R19.SourceDuplexStep]
THEOREM AspisRR.RoundKSC5.campaign_split_final
statement closure constants: 5580
previous-layout constants: 3
  AspisR1.BinMerkle32Path.Byte [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_split_final --statement--> AspisRR.RoundKSC2.nodeCampaignWin --value--> AspisRR.RoundKSC2.nodeCampMass --value--> AspisRR.RoundKSC2.nodeFails --value--> AspisRR.RoundKS79.wordsFromRun --value--> AspisR1.BinMerkle32Path.Byte
  AspisR1.BinMerkle32Path.Children [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_split_final --statement--> AspisRR.RoundKSW4.NodeDec --value--> AspisRR.RoundKSW4.NodeDecOf --type--> AspisR1.BinMerkle32Path.Children
  AspisR1.BinMerkle32Path.Digest [BinMerkle32Path]
    AspisRR.RoundKSC5.campaign_split_final --statement--> AspisRR.RoundKSW4.NodeDec --value--> AspisRR.RoundKSW4.NodeDecOf --type--> AspisR1.BinMerkle32Path.Children --value--> AspisR1.BinMerkle32Path.Digest
emitted constants: 0

direct statement constants: 51
  Bool [Init.Prelude]
  List [Init.Prelude]
  Nat [Init.Prelude]
  Prod [Init.Prelude]
  Rat [Init.Data.Rat.Basic]
  instAddNat [Init.Prelude]
  instHAdd [Init.Prelude]
  instHDiv [Init.Prelude]
  instHMul [Init.Prelude]
  instHPow [Init.Prelude]
  instLENat [Init.Prelude]
  instMulNat [Init.Prelude]
  instOfNatNat [Init.Prelude]
  AspisRowStarts40.verifierCharge40 [AspisRowStarts40]
  HAdd.hAdd [Init.Prelude]
  HDiv.hDiv [Init.Prelude]
  HMul.hMul [Init.Prelude]
  HPow.hPow [Init.Prelude]
  LE.le [Init.Prelude]
  List.nil [Init.Prelude]
  Monoid.toNPow [Mathlib.Algebra.Group.Monoid]
  NPow.toPow [Mathlib.Algebra.Group.Monoid]
  Nat.cast [Init.Data.Cast]
  OfNat.ofNat [Init.Prelude]
  Prod.snd [Init.Prelude]
  Rat.instAdd [Init.Data.Rat.Basic]
  Rat.instDiv [Init.Data.Rat.Basic]
  Rat.instLE [Init.Data.Rat.Basic]
  Rat.instMul [Init.Data.Rat.Basic]
  Rat.instNatCast [Init.Data.Rat.Basic]
  Rat.instOfNat [Init.Data.Rat.Basic]
  Rat.monoid [Mathlib.Data.Rat.Defs]
  AspisPerStep.RowStarts.capMax [AspisRowStarts]
  AspisR1.BinCombinedMerkleCollision.kappa [BinCombinedMerkleCollision]
  AspisR1.LiteralByteProtocol.Decoder [R1LiteralByteProtocol]
  AspisR1.OraclePortStoredExperimentC4.Input [OraclePortStoredExperimentC4]
  AspisR1.OraclePortStoredExperimentC4.RunView [OraclePortStoredExperimentC4]
  AspisRR.RoundKS14.decision [AspisRRKS14Decision]
  AspisRR.RoundKS14.separatedNode [AspisRRKS14Decision]
  AspisRR.RoundKS4.advReads [AspisRRKS4Origin]
  AspisRR.RoundKSC2.OriginAdv [AspisRRKSC2OriginCampaign]
  AspisRR.RoundKSC2.Segments [AspisRRKSC2OriginCampaign]
  AspisRR.RoundKSC2.campOrigins [AspisRRKSC2OriginCampaign]
  AspisRR.RoundKSC2.eraseAdv [AspisRRKSC2OriginCampaign]
  AspisRR.RoundKSC2.nodeCampaignWin [AspisRRKSC2Observable]
  AspisRR.RoundKSC2.segmentAsks [AspisRRKSC2OriginCampaign]
  AspisRR.RoundKSC3.routeMassDec [AspisRRKSC3Route]
  AspisRR.RoundKSW4.NodeDec [AspisRRKSW4Statement]
  AspisV8R19.DuplexFrames.Bytes [AspisV8R19.DuplexFrames]
  AspisV8R19.MemoizedProgramLaw.eval [AspisV8R19.MemoizedProgramLaw]
  AspisV8R19.SourceDuplexStep.State [AspisV8R19.SourceDuplexStep]
'AspisRR.RoundKSC5.single_pass_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKSC5.campaign_D4_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKSC5.campaign_bound_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKSC5.campaign_count_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.RoundKSC5.campaign_split_final' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`single_pass_final`: the statement’s definitional closure contains 10: `BinMerkle32Path.childByte`, `nodeBytes`, `nodeInput`, `BinMerkleNodeCodec.parse`, `readChildren`, `BinRawByteCollisionTargets.pred`, `BinMerkle32Path.childByte._proof_3`, `childByte._proof_4`, `nodeInput._proof_1`, and `BinMerkleNodeCodec.readChildren._proof_1`, entering through `RoundKSW4.SinglePassDecAt` and `RoundKS60.nodeCTarget`.

`campaign_D4_final`: the statement’s definitional closure contains no layout-dependent previous-format constant.

`campaign_bound_final`: the statement’s definitional closure contains no layout-dependent previous-format constant.

`campaign_count_final`: the statement’s definitional closure contains no layout-dependent previous-format constant.

`campaign_split_final`: the statement’s definitional closure contains no layout-dependent previous-format constant.
