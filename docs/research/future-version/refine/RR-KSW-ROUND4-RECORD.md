Proved: the corrected decoder-parameterised interfaces compile. NodeDecOf_old proves that the old-node instance equals the legacy decoder. Proved: row 0 in the exact corrected interface for every iv. Open: rows 1..32. The classifier event is now parameterised by the decoder as instructed; no additional event or premise is introduced, and capMax and verifierCharge40 are unchanged. This advances the D4 campaign theorem obligation.

AspisRRKSW4Statement.lean defines decR1, NodeDecOf, NodeDec, DecodesRowsDecAt and SinglePassDecAt in namespace AspisRR.RoundKSW4. NodeDec uses RoundKS23.node, the node function used by wordsFromRun and separatedNode. The definitions follow the corrected text without a name, type, or argument-order repair. The X20 compile and axiom audits appear in RR-KSW-ROUND4-RECEIPTS.json.

The real program and any bit figure are out of scope. Status: target not yet established.

NodeDecOf_old has the exact statement `NodeDecOf BinMerkle32Path.nodeInput = AspisRows40.FinalStarts.decFinal` and no hypotheses. It uses choose_old and fin_old with symbolic dispatch equality. The first attempt left a reflexive symbolic goal open; the corrected proof closes it, and the second attempt exits 0.

Landing check exits 0.

`AspisRRKSW4Zero.lean:69`, `decodes_row_zero`, proves the full statement
`∀ iv, DecodesRowsDecAt NodeDec iv 0 1`. It retains exactly the acceptance,
first-read budget and two event exclusions of the requested interface; it
adds no hypothesis. It does not require RecoveryAt31. The row's C1 word is
restored from the nodeC table at the same commitment cut used by wordsFromRun.
The generic helpers `initial_erased_decodes`, `choose_initial_c1`, and
`initial_node_decodes` separate the raw completion, word equality and literal
restoration. Their local read and word-equality antecedents are derived in
decodes_row_zero; they are not added to its interface.

The initial erased-completion helper uses the existing collision exclusion
at the supplied iv by changing only the auxiliary collision-check parameters;
the actual decoder remains SelectedTranscriptParams.params. Only the
initial sampler projections, which do not read that IV, are identified.
The real protocol parameters are unchanged.

The first initial-row composition attempt used a frame theorem about the
shorter WordRun trace and attempted concrete initial-frame normalisation.
The replacement uses the actual run's frame theorem and a symbolic byte-frame
rewrite in initial_root. The focused replacement exits 0 at unchanged limits.
All successful new theorem audits report only propext, Classical.choice and
Quot.sound (initial_root uses only propext and Quot.sound).

Merged the main lane through de363efc49b, which includes the unconditional
recovery_at31 theorem. Earlier compiled dependencies are reused.
No full manifest or unchanged compile was repeated.
