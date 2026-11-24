# RR-KS round 10: partial item-29 emission and widths

Proved: the emitted `binary_parent` supplies four slices to `digest`, whose flattened bytes are `0x12 || left || 0xFF || right`; the public-width restatement holds for every `P % 4 = 0` and at 1520 and 1524. Open: the conversion to round 9's `nodeC` state representation, the verifier loop and call-site substitution, `NodeTagSeparated` for the emitted paths, and the campaign re-attachment. No campaign figure is established here.

Obligation note: this advances the D4 campaign theorem's node-separation attachment. The real program and any bit figure are out of scope. The results concern the item-29 extraction at 6e52deafce8 of source c88da9f6fbd, with call-graph record c00a8de6d66; fixtures and devnet deployment are still owed and this is not a pin of record. The call-graph check is lexical, not a Lean proof.

## Statements

All names below are in `AspisRR.RoundKS10`. `AspisRRKS10Emission.lean` imports the extraction's `ProverAspis.Funs`, whose Funs source SHA256 is `1b83828b21773166d165e871e3a5e008df5e8b44c93fd74c4f492aa038cab75c`; its precompiled object is reused by reference. Its `Digest32` argument is arbitrary; no claim about the digest implementation is made. The statements are source-helper refinements, not a complete prover or verifier refinement.

- `AspisRRKS10Emission.lean:7`: `emitted_node_tag : ProverAspis.multiproof.BINARY_NODE_TAG = 18#u8`.
- `AspisRRKS10Emission.lean:11`: `emitted_node_separator : ProverAspis.multiproof.BINARY_NODE_SEP = 255#u8`.
- `AspisRRKS10Emission.lean:22`: `binary_parent_parts {H : Type} (d : ProverAspis.aspis_core.digest.Digest32 H) (hash : H) (left right : Aeneas.Std.Array Std.U8 32#usize) : ProverAspis.multiproof.binary_parent d hash left right = d.digest hash (parts left right)`.
- `AspisRRKS10Emission.lean:27`: `parts_bytes (left right : Aeneas.Std.Array Std.U8 32#usize) : ((parts left right).val.map Slice.val).flatten = [18#u8] ++ left.val ++ [255#u8] ++ right.val`.

These have no hypotheses. `parts` is the four-slice argument defined at line 15. The byte-flattening equation does not itself prove that an arbitrary digest implementation hashes its input, nor that the verifier's loop calls use this argument.

- `AspisRRKS10Width.lean:6`: `width_not_public_family (P : Nat) (hP : P % 4 = 0) : P ≠ 66 ∧ 112 + P ≠ 66 ∧ 75 + P ≠ 66`. The sole hypothesis is the requested divisibility condition.
- `AspisRRKS10Width.lean:9`: `width_transfer : 1520 ≠ 66 ∧ 112 + 1520 ≠ 66 ∧ 75 + 1520 ≠ 66`.
- `AspisRRKS10Width.lean:12`: `width_withdrawal : 1524 ≠ 66 ∧ 112 + 1524 ≠ 66 ∧ 75 + 1524 ≠ 66`.
- `AspisRRKS10Width.lean:15`: `init_lengths : 75 + 1520 = 1595 ∧ 75 + 1524 = 1599`.

The three concrete statements have no hypotheses. These are model arithmetic statements, not proof of a statement serialization length. Round 9's `decFinal_grammar` allows an initialization frame starting with 85 and of length `75 + P`; for the two measured post-binding lengths those lengths are 1595 and 1599, not 66. The other grammar arm remains relevant separately; the width calculation alone does not prove separation.

## Verification and handoff

The focused compile receipts are in `RR-KS-ROUND10-RECEIPTS.json`; the path list is `RR-KS-ROUND10-LEAN-PATH.txt`. The pre-existing extraction objects and round 9 model object were reused; no whole manifest replay was run. The next deliverable is the representation bridge to `nodeC`, followed by the verifier loop and call-site proof, then a campaign instantiation with the unchanged attacker work metric. The `MissingTarget` transports and other END attachments remain open; the salt pre-sampling law does not by itself establish them.

The landing check exits 0.

Status: target not yet established.
