Previous format: this record is of the compile and replay before the switch to the item-29 node layout and verifier emission (future-version 06c7f8c01ba). The theorem's five statements are unchanged across the switch; the evidence at the current format is ROOT-SWITCH-20261125-RECORD.md and refine/fresh-clone-x22-20261126/.

# RR final replay 1b

The committed source revision replayed is `6531f57da06f56a11dbecc9555708891aa922f49`. The 206 lane modules in `RR-KSC-ROUND5-IMPORTS.tsv`, including `AspisRRKSC5Final` last, were compiled together in dependency order into a fresh overlay. Their committed source hashes matched the manifest. All 206 compiles exited 0; there were no missing landed objects. The receipts give the ordered search path relative to the shared workspace and the resource measurements. Total replay wall time was 517.034 seconds; maximum per-compile peak RSS was 6,067,908 KiB. Each scope had an 8 GiB cap and no swap.

The 1,495 landed modules and the library were reused, not rebuilt. Of the landed modules, 662 objects were reused from `p0/rr/objs-x20`; their committed sources at `origin/future-version` matched the manifest hashes. The correspondence of those objects to the landed sources rests on their own landing receipts, not this replay. The remaining 833 landed objects came from the recorded environment roots. No other lane overlay was used. This is not a fresh-clone rebuild of the whole dependency closure.

All five final axiom audits report exactly `propext`, `Classical.choice`, and `Quot.sound`; the verbatim lines are in the receipts. These are model campaign and single-pass statements; this replay does not establish source-to-model refinement, discharge their hypotheses, or establish the security release target. The statements retain the decoder and adversary parameters and the stated campaign budgets. `hk1` requires at least one submission; `hQ` and `hk` bound the read and submission budgets by 2^100; `hadv` and `readBudget` impose the stated universal read bounds; and `askBudget` bounds the stated segment asks. No new hypotheses were introduced by this replay.

The full statements, in the namespace and notation of the cited file, are:

`docs/research/future-version/lean/refine/AspisRRKSC5Final.lean:20`

```lean
theorem single_pass_final : SinglePassDecAt NodeDec iv0
```

`docs/research/future-version/lean/refine/AspisRRKSC5Final.lean:24`

```lean
theorem campaign_D4_final
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100
```

`docs/research/future-version/lean/refine/AspisRRKSC5Final.lean:30`

```lean
theorem campaign_bound_final
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100
```

`docs/research/future-version/lean/refine/AspisRRKSC5Final.lean:39`

```lean
theorem campaign_count_final
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
      BinCombinedMerkleCollision.kappa (Q+(k+1)*1111) +
      (Q:ℚ)*capMax + (k:ℚ)*verifierCharge40 + (k:ℚ)/(2:ℚ)^126
```

`docs/research/future-version/lean/refine/AspisRRKSC5Final.lean:49`

```lean
theorem campaign_split_final
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z : Nat)
    (readBudget : ∀ H : Bytes → State, advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State, segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    nodeCampaignWin D (eraseAdv A) k ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMassDec NodeDec D A k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126
```

landing check exits 0.

Status: target not yet established.
