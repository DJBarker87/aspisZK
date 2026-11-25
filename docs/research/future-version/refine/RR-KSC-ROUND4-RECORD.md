Proved g1: campaign_final_of_ranges and its coefficient form, conditional exactly on the three NodeDec decoding ranges and budgets. No new event, no change to capMax or verifierCharge40. The g2 middle-row work is superseded by the other decoding lanes; no further decoding work is claimed here.

# RR-KSC round 4: final campaign join

Obligation: advances the D4 campaign theorem as a conditional model theorem. RoundKS23.node is unchanged and is the same node used by NodeDec, wordsFromRun and decision separatedNode. The shared interface is imported verbatim without repairs.

Read the round-3 record first; no round-4 record existed. Reused the accepted chooser-parametric campaign, mass and size-table results without replay. Fetched and merged all four soundness lanes and confirmed origin/future-version is included. Imported the corrected statement and round-117 hit and assembly into this lane's overlay; all other compiled dependencies are reused by reference.

## g1

AspisRRKSC4Join.lean:20 decodes_ranges_join composes arbitrary adjacent ranges for every decoder and IV, keeping exactly the shared pointwise premises. Line 30 single_pass_of_ranges applies round 117's single_pass_of_decodes to the joins 0–31, 31–33 and 33–40.

AspisRRKSC4Join.lean:39 campaign_final_of_ranges takes DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 31, the same at 31 33, and the same at 33 40; for every D, A, k and Q, with 1 ≤ k and the total adversary-read budget, it proves nodeCampaignWin D A k ≤ (Q+k)/2^100. Line 49 campaign_coefficients_of_ranges takes the same three decoding statements, Q ≤ 2^100, k ≤ 2^100 and the read budget, and proves the coefficient form (0.03 Q + 0.152 k + 0.1)/2^100. No SinglePassDecAt premise survives. Acceptance, existing event exclusions, arbitrary D/P/H/Q and the bfollow output remain inside the unchanged decoding propositions. The budget restricts only read counts, not submissions or query bytes.

The three decoding ranges remain named explicit premises, assigned to rr-ksw and rr-ks (0–30), rr-ksp (31–32), and rr-ksh (33–39), with this lane filling the middle. There is no new structural or protocol premise. The round-3 numerical table is unchanged, and the figure remains conditional, not the contract figure.

The result concerns the item-29 emission 6e52deafce8 from c88da9f6fbd, with lexical call-graph evidence c00a8de6d66 and node layout 0x12 || left || 0xFF || right. Measured P is 1520 for transfer and 1524 for withdrawal. This is not a pin of record; fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope; the deployed-verifier refinement remains paused.

## Validation

RR-KSC-ROUND4-RECEIPTS.json contains the four focused exit-0 compiles, exact source hashes and revision, resource measurements, relative ordered X20 search path, path-list hash and axiom output. All new theorems use only propext, Classical.choice and Quot.sound. Each compile used the unchanged 8 GiB cap and zero swap. No full manifest or unchanged successful compile was repeated.

The landing check exits 0. Status: target not yet established.

## Full g1 statements

```lean
theorem decodes_ranges_join (dec : AspisRows40.Starts.BDec) (iv : State)
    (lo mid hi : Nat) (left : DecodesRowsDecAt dec iv lo mid)
    (right : DecodesRowsDecAt dec iv mid hi) : DecodesRowsDecAt dec iv lo hi := by
  intro D P H Q
  dsimp only
  intro ha budget hc hb n a hlo hhi hf
  by_cases hn : n < mid
  · exact left D P H Q ha budget hc hb n a hlo hn hf
  · exact right D P H Q ha budget hc hb n a (by omega) hhi hf

theorem single_pass_of_ranges (dec : AspisRows40.Starts.BDec) (iv : State)
    (early : DecodesRowsDecAt dec iv 0 31)
    (query : DecodesRowsDecAt dec iv 31 33)
    (late : DecodesRowsDecAt dec iv 33 40) : SinglePassDecAt dec iv :=
  AspisRR.RoundKS117.single_pass_of_decodes dec iv
    (decodes_ranges_join dec iv 0 33 40
      (decodes_ranges_join dec iv 0 31 33 early query) late)

/-- The D4 campaign needs only the three decoding ranges and the stated budgets. -/
theorem campaign_final_of_ranges
    (early : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 31)
    (query : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 31 33)
    (late : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 33 40)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 :=
  campaign_D4NodeDec AspisRR.RoundKS23.node
    (single_pass_of_ranges NodeDec _ early query late) D A k Q hk1 hadv

theorem campaign_coefficients_of_ranges
    (early : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 31)
    (query : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 31 33)
    (late : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 33 40)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100 :=
  campaign_boundNodeDec AspisRR.RoundKS23.node
    (single_pass_of_ranges NodeDec _ early query late) D A k Q hQ hk hadv

```

## Round-4 closeout

The lead stopped g2 because decoding was closed by the other lanes. The g1 theorem campaign_final_of_ranges compiled in attempt rr-ksc-r4-join-20261125-1 (exit 0). The round-4 sources with exit-0 receipts matching their current hashes are AspisRRKSC4Join, AspisRRKSC4Witness, AspisRRKSC4Stable, AspisRRKSC4Later, AspisRRKSC4Ordinary, AspisRRKSC4Raw, AspisRRKSC4IV and AspisRRKSC4Reads. Their focused evidence is retained in RR-KSC-ROUND4-RECEIPTS.json. AspisRRKSC4Erased is an unfinished attempt and is retained as attempts/AspisRRKSC4Erased.lean.txt, outside the Lean module set. No unfinished attempt is used as proof evidence. The landing check exits 0.
