Proved: the corrected decoder-parameterised interfaces compile. NodeDecOf_old proves that the old-node instance equals the legacy decoder. Open: rows 0..32. The classifier event is now parameterised by the decoder as instructed; no additional event or premise is introduced, and capMax and verifierCharge40 are unchanged. This advances the D4 campaign theorem obligation.

AspisRRKSW4Statement.lean defines decR1, NodeDecOf, NodeDec, DecodesRowsDecAt and SinglePassDecAt in namespace AspisRR.RoundKSW4. NodeDec uses RoundKS23.node, the node function used by wordsFromRun and separatedNode. The definitions follow the corrected text without a name, type, or argument-order repair. The X20 compile and axiom audits appear in RR-KSW-ROUND4-RECEIPTS.json.

The real program and any bit figure are out of scope. Status: target not yet established.

NodeDecOf_old has the exact statement `NodeDecOf BinMerkle32Path.nodeInput = AspisRows40.FinalStarts.decFinal` and no hypotheses. It uses choose_old and fin_old with symbolic dispatch equality. The first attempt left a reflexive symbolic goal open; the corrected proof closes it, and the second attempt exits 0.

Landing check exits 0.
