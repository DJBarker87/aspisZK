# RR-KS round 13: client digest helper, partial

Proved: a client host digest helper for four slices with arbitrary one-byte tag and separator arrays. Open: the emitted merged-loop call-site derivation, client prover and client verifier call-site separation, and the campaign figure. Work stops within item (1). This is a local source-helper theorem, not an execution-history or source-to-model refinement.

Obligation note: this advances the node-separation attachment of the D4 campaign theorem. The real program and any bit figure are out of scope. The subject is item-29 extraction 6e52deafce8 of source c88da9f6fbd; fixtures and devnet deployment are owed and it is not a pin of record. The call-graph record c00a8de6d66 is lexical, not a Lean proof. Measured public lengths are 1520 and 1524. The deployed on-chain verifier is a separate emission and has not yet been re-extracted for item 29.

## Statement

`AspisRRKS13ClientDigest.lean:10`, namespace `AspisRR.RoundKS13`:

```lean
client_host_digest_into_parts (oracle : List U8 → Label)
    (sharedOracle : HostHashvReadsOracle oracle) (tag sep : Array U8 1#usize)
    (left right : Slice U8) (out : Label) :
    prover.HostSha256.Insts.Aspis_coreDigestDigest32.digest_into ()
      (clientParts tag sep left right) out =
      ok (oracle (tag.val ++ left.val ++ sep.val ++ right.val))
```

`clientParts` forms the four slices in that order. The theorem proves the concrete host digest operation for arbitrary slice lengths and tag and separator values. It does not prove that the emitted body reaches the call with particular arguments, that the successful sibling slice has length 32, or that all client path calls are covered. Its only proposition hypothesis is `HostHashvReadsOracle`, the owner-approved client SHA-256 row: the external returns the oracle value on the concatenated slices. The printed external `aspis_prover.host_hashv` is governed by that row, as accepted in the round 12 lead review.

The body itself accepts tag and separator parameters; their values must be established at the caller. The client verifier entries in this extraction are generic over `Digest32`, so the concrete instance and its oracle contract must also be connected at the call sites. `campaign_D4_sep` is a model theorem with the old model's `NodeSep` premise, which round 9 disproves for that model's node input. Applying the separated layout theorem to the emitted client verifier does not itself discharge that premise or transport the campaign experiment. No campaign figure is claimed.

`MissingTarget` and `AverageMissingTarget` retain both arms of `MissingLabelSHA2`. The round 160 pre-sampling law is a law for its stated fresh salt inventory; no full hidden-label transport or campaign attachment is claimed here.

## Verification and handoff

The focused X20 compile receipt is `RR-KS-ROUND13-RECEIPTS.json`; the ordered path-list file is `RR-KS-ROUND11-LEAN-PATH.txt`. Existing dependency objects were reused. The next deliverable is a body-level proof covering the occupied and sibling branches, including the slice-length and caller-constant facts, followed by client path reachability and a model transport. The terminal arm of item (2) was not reached.

The landing check exits 0.

Status: target not yet established.
