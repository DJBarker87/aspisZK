Item-29 client parent source, immutable emission bytes at 49088c61414.

The four input slices are tag, left child, separator, right child. The separator constant is 255; the tag constant is 18. The intended model match is BinMerkle32Path.nodeInput / AspisRR.Fixed.nodeAddress: [18] ++ left ++ [255] ++ right, length 66, right offset 34. This source comparison does not establish the dependent refinement theorem.

```lean
/-- [aspis_r1_cost_probe::multiproof::BINARY_NODE_TAG]
    Source: 'src/multiproof.rs', lines 21:0-21:37
    Visibility: public -/
@[global_simps, irreducible] def multiproof.BINARY_NODE_TAG : Std.U8 := 18#u8

/-- [aspis_r1_cost_probe::multiproof::BINARY_NODE_SEP]
    Source: 'src/multiproof.rs', lines 24:0-24:37
    Visibility: public -/
@[global_simps, irreducible] def multiproof.BINARY_NODE_SEP : Std.U8 := 255#u8

/-- [aspis_r1_cost_probe::multiproof::binary_parent]:
    Source: 'src/multiproof.rs', lines 52:0-54:1
    Visibility: public -/
def multiproof.binary_parent
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  (hash : H) (left : Array Std.U8 32#usize) (right : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice (Array.make 1#usize [ multiproof.BINARY_NODE_TAG ]))
  let s1 ← lift (Array.to_slice left)
  let s2 ←
    lift (Array.to_slice (Array.make 1#usize [ multiproof.BINARY_NODE_SEP ]))
  let s3 ← lift (Array.to_slice right)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  aspis_coredigestDigest32Inst.digest hash s4
```

Client versus verifier declaration shapes, compared with the soundness lane's
D-EMISSION-DECLARATIONS.tsv:

| Declaration | Comparison |
|---|---|
| `BINARY_NODE_SEP` | Both provide `Std.U8` separator 255. |
| `binary_parent` | Client provides the standalone function above; the packaged verifier has no standalone counterpart. Its four digest slices match the verifier's node construction. |
| `merged_level_loop.body` | Heads agree in argument and result shape, including the one-byte `sep` argument. Both construct four slices in tag, left, separator, right order; sibling placement depends on child order. |
| `merged_level_loop` | Heads agree in argument and result shape, including `sep`, passed to the body. |
| `merged_level` | Heads agree in argument and result shape; both initialize the tag and separator arrays and pass them to the loop. |

This compares declaration and buffer shapes, not an execution refinement.
The newer soundness scratch tree was compared against every module in this
privacy manifest: its only three present modules are `BinGrammar`,
`BinSharedGrammarBridge`, and `AspisRR51HistoricalPath`, and all three
already match the selected scratch hashes. No lane-specific shared patch was
duplicated or dropped.
