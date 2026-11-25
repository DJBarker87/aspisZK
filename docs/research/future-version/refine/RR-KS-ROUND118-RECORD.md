# RR-KS round 118: corrected-decoder range join

Proved f1, single_pass_of_ranges, with the three requested decoding ranges as explicit premises. Open: f2, concrete NodeDec decoding downward from row 30. No new event, no premise beyond the requested three ranges, and no change to capMax or verifierCharge40. RoundKS23.node remains the node function shared by NodeDec, wordsFromRun and decision separatedNode.

Obligation: this model theorem advances the D4 campaign theorem by joining the three decoding lanes at the corrected decoder interface. It establishes neither unconditional decoding nor the campaign theorem. The real program and any bit figure are out of scope. The model is against the item-29 emission: source c88da9f6fbd, extraction 6e52deafce8, lexical call-graph check c00a8de6d66. This is not a pin of record; fixtures and devnet deployment remain open.

Read round 117 first; round 118 did not exist. Reused round 117's decoder-generic assembly and the exact round-4 shared definitions. Fetched and merged future-version and the rr-ksw, rr-ksp and rr-ksh branches; all were already included. No earlier file was edited. The currently available lane records leave concrete row decoding open.

`lean/refine/AspisRRKS118Join.lean:11`:

```lean
theorem decodes_rows_split_join (dec : AspisRows40.Starts.BDec) (iv : State)
    (early : DecodesRowsDecAt dec iv 0 31)
    (middle : DecodesRowsDecAt dec iv 31 33)
    (late : DecodesRowsDecAt dec iv 33 40) : DecodesRowsDecAt dec iv 0 40
```

`lean/refine/AspisRRKS118Join.lean:23`:

```lean
theorem single_pass_of_ranges (iv : State)
    (early : DecodesRowsDecAt NodeDec iv 0 31)
    (middle : DecodesRowsDecAt NodeDec iv 31 33)
    (late : DecodesRowsDecAt NodeDec iv 33 40) : SinglePassDecAt NodeDec iv
```

The first theorem splits at row 31 and applies round 117's join at row 33. The second applies round 117's single_pass_NodeDec. All D, P, H and Q quantifiers, acceptance, read budget, two event exclusions and exact decoding/bfollow obligations are those of DecodesRowsDecAt. The early range is assigned jointly to rr-ksw's upward and this lane's downward work; rr-ksp supplies rows 31–32; rr-ksh supplies rows 33–39. The theorem is CONDITIONAL on precisely those Prop-valued range definitions, not on any adversary restriction.

Focused X20 validation and both axiom audits are recorded in RR-KS-ROUND118-RECEIPTS.json. The first attempt failed to resolve the State namespace; the replacement source compiled successfully. The successful audits contain only propext, Classical.choice and Quot.sound. Existing dependency objects were reused by reference. No full replay or unchanged compile was repeated.

Landing check exits 0.

Status: target not yet established.
