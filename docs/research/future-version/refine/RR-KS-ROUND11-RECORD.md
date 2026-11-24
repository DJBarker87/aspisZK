# RR-KS round 11: digest delegation, partial

Proved: the emitted default `digest_into` delegates to the instance's `digest` with the same slice list. Open: the concrete host external's flattened-input oracle semantics, the merged loop and verifier call-site refinement, node separation for the emitted paths, and the campaign figure. Work stopped within item (1). This local helper does not establish a one-oracle-call property.

Obligation note: this advances the D4 campaign theorem's node-separation attachment. The real program and any bit figure are out of scope. The subject is item-29 extraction 6e52deafce8 of source c88da9f6fbd; fixtures and devnet deployment are owed and it is not a pin of record. Call-graph record c00a8de6d66 is lexical, not a Lean proof. Measured public lengths are 1520 and 1524.

## Statement and scope

`AspisRRKS11Digest.lean:7`, in `AspisRR.RoundKS11`:

```
default_digest_into {H : Type} (d : ProverAspis.aspis_core.digest.Digest32 H)
    (hash : H) (parts : Slice (Slice Std.U8))
    (out : Aeneas.Std.Array Std.U8 32#usize) :
    ProverAspis.aspis_core.digest.Digest32.digest_into.default d hash parts out =
      d.digest hash parts
```

This source-helper theorem has no propositional hypotheses. It describes the default method; an arbitrary instance may override it. It does not establish the behavior of `d.digest`, any call site, or a security experiment.

The emitted `prover.HostSha256.Insts.Aspis_coreDigestDigest32` selects that default method and its digest delegates to `aspis_prover.host_hashv`. The latter is an opaque external in the extraction. The generic verifier entries `verify_unobserved` and `verify_hooked` take a caller-supplied `Digest32`; the publication path supplies the host instance. The declaration alone does not prove that the external hashes flattened slices in one oracle call. An exploratory theorem mentioning this external prints `aspis_prover.host_hashv` among its axioms; that prover external is outside the explicitly accepted pinned verifier and pool external lists, so it is not a validated result here. A supported external contract and an oracle execution bridge remain necessary. No restriction on adversarial inputs or queries was introduced.

The END experiment's `MissingTarget` and `AverageMissingTarget` retain both arms of `MissingLabelSHA2`. Round 160's salt pre-sampling law covers the named salt inventory; its use does not itself establish the full hidden-label transport, stored-arm routing, or their campaign attachment.

## Verification and handoff

The focused X20 receipts and ordered path list are `RR-KS-ROUND11-RECEIPTS.json` and `RR-KS-ROUND11-LEAN-PATH.txt`. The round 10 source was compiled to restore its absent lane object; the extraction objects were reused. The next deliverable is the concrete hash contract and oracle-call bridge, then the merged-loop and verifier call sites. No campaign instantiation was reached.

The landing check exits 0.

Status: target not yet established.
