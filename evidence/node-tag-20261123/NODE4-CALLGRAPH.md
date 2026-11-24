Tool record, nothing proved. Four-child node reachability: not reachable

Lead ruling on extraction comparison: PASSES in substance. Of 54 changed declarations, 50 differ only in Source line numbers; the four substantive changes are multiproof::binary_parent and multiproof::merged_level (body, loop, and loop body), the node-hash sites.

Compile first: source c88da9f6fbd, extraction recorded at 6e52deafce8; emitted Types and Funs each compiled once, with both external templates compiled in dependency order, then the two axiom queries. PIN3 admission runner, one scope: MemoryHigh 7G, MemoryMax 8G, MemorySwapMax 0. Exit 0; wall 1:35.85; GNU time peak RSS 5,555,828 KiB; cgroup peak 4,464,816,128 bytes; swap peak 0. Exact target: emitted ProverAspis/{TypesExternal,Types,FunsExternal,Funs}.lean, followed by #print axioms of ProverAspis.multiproof.binary_parent and ProverAspis.multiproof.merged_level. Each reports [propext, Classical.choice, Quot.sound]. No import-only cap breach.

Graph input: OFFLOADS/node-tag-20261123/union/raw/ProverAspis/Funs.lean, SHA256 1b83828b21773166d165e871e3a5e008df5e8b44c93fd74c4f492aa038cab75c.
Script: node4_callgraph.py, SHA256 ec42d64097df12ae404e6d8bc16c14a7db8c4577742eec0bce7e1e51c9ddb4d6; run `python3 node4_callgraph.py Funs.lean > node4-callgraph-results.json`.
Results: node4-callgraph-results.json, SHA256 bb790e86c803264588f31e684d5067d06424837d0642ed7044c8510e10c2d10a; 3,373 definitions, 2,101 reachable; full reachable set and tag paths therein.

Roots (all prefixed ProverAspis.):
- verifier.candidate.one_tx.verify_unobserved: retained verifier entry in extraction roots.
- verifier.candidate.one_tx.verify_hooked: its emitted verification implementation, also included directly to cover that entry.
- publication_binding.prove_payment_for_publication_os: requested prover spend entry, retained explicitly in extraction roots.

No emitted definition name contains node_hash4, DOM_NODE4, or radix4; in particular aspis_core.merkle.node_hash4 is absent from the entire emitted module, hence from the reachable set. The inlined four-child source site in merkle.rs is likewise not emitted. The emitted code contains no 129#usize input construction. The tag scan found one explicit 18#u8 node tag, multiproof.BINARY_NODE_TAG, and exactly two references to it.

Reachable explicit 0x12-prefixed node-hash constructions:
- multiproof.binary_parent: 0x12 || left[32] || 0xFF || right[32], 66 bytes.
- multiproof.merged_level passes that tag and separator to multiproof.merged_level_loop.body, whose digest_into branches hash the same 66-byte layout (including 32-byte sibling slices).

The script conservatively follows lexical references between emitted definitions, including references used as projection prefixes; it is not a Lean proof or a general higher-order/dataflow analysis. Digest32 is a generic interface: arbitrary caller-provided digest implementations and arbitrary data that happen to begin with 0x12 are outside the explicit node-domain construction inventory. The conclusion is scoped to the emitted extraction and these roots.
