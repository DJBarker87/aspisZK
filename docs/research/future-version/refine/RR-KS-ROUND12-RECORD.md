# RR-KS round 12: concrete prover digest, partial

Proved: the concrete host `binary_parent` and the host `digest_into` applied to four node parts return the shared oracle value at the flattened node input, under `HostHashvReadsOracle`. Open: the emitted merged-loop call-site derivation, verifier call sites and node separation, and the campaign figure. Work stops within item (1); the verifier terminal arm and item (3) are not delivered. These are source-helper results, not an execution-history proof or a source-to-model refinement.

Obligation note: this advances the node-separation attachment of the D4 campaign theorem. The real program and any bit figure are out of scope. The subject is item-29 extraction 6e52deafce8 of source c88da9f6fbd; fixtures and devnet deployment are owed and it is not a pin of record. The call-graph record c00a8de6d66 is lexical, not a Lean proof. Measured public lengths are 1520 and 1524.

## Statements

`AspisRRKS12Prover.lean:13`, namespace `AspisRR.RoundKS12`:

```lean
host_binary_parent (oracle : List U8 → Label)
    (sharedOracle : HostHashvReadsOracle oracle) (left right : Label) :
    multiproof.binary_parent prover.HostSha256.Insts.Aspis_coreDigestDigest32 () left right =
      ok (oracle ([18#u8] ++ left.val ++ [255#u8] ++ right.val))
```

`AspisRRKS12Into.lean:12`, same namespace:

```lean
host_node_digest_into (oracle : List U8 → Label)
    (sharedOracle : HostHashvReadsOracle oracle) (left right : Slice U8) (out : Label) :
    prover.HostSha256.Insts.Aspis_coreDigestDigest32.digest_into () (nodeParts left right) out =
      ok (oracle ([18#u8] ++ left.val ++ [255#u8] ++ right.val))
```

`nodeParts` forms the four slices `[18]`, left, `[255]`, right. The latter theorem permits arbitrary slice lengths and proves the digest operation, not that every loop branch supplies those slices or that a sibling has length 32. The sole proposition hypothesis is the named `HostHashvReadsOracle`, the owner-approved client SHA-256 row: for every list of slices the external returns one oracle value on their concatenation. It does not constrain submissions or queries. The printed external `aspis_prover.host_hashv` is the client external governed by that row; it is not among the pinned verifier or pool external declarations enumerated in the general axiom rule, so acceptance of this client external under the lead's explicit row instruction remains a review point.

The extraction's `verify_unobserved` and `verify_hooked` are generic over `Digest32`; its publication path passes `prover.HostSha256`. In the separate pinned program source, `SolanaDigest` uses `solana_sha256_hasher::hashv` and `solana_hash::Hash::to_bytes` on the host, and the direct `sol_sha256` syscall for `digest_into` on Solana. The adopted verifier trust map names `RuntimeSha256Value` and `SdkTypeModels` respectively. The row states ordered-slice SHA-256 subject to its boundary and fidelity conditions; connecting the on-chain instance and every emitted node site to the shared-oracle experiment is still owed. No verifier call-site theorem is claimed.

`MissingTarget` and `AverageMissingTarget` retain both arms of `MissingLabelSHA2`. The round 160 pre-sampling law is a law for its stated fresh salt inventory; no full hidden-label transport or campaign attachment is claimed here.

## Verification and handoff

The focused X20 compile receipts are `RR-KS-ROUND12-RECEIPTS.json`; the ordered path-list file is `RR-KS-ROUND11-LEAN-PATH.txt`. Existing dependency objects were reused. The next work is to prove the merged-loop branches' exact node inputs and then attach the verifier instance and terminal call sites, before any campaign instantiation. No campaign figure was derived.

The landing check exits 0.

Status: target not yet established.
