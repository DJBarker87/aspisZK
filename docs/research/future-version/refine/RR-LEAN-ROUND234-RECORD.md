Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target for a campaign is not proved.

## Round 234

Item 1 is partial: `AspisRR.Round234.prefix_verifier_owner` (`lean/refine/AspisRR234PrefixVerifier.lean:15`) identifies the earlier verifier pass containing a verifier-origin read strictly before a selected submission, and identifies that pass with its verifier evaluation. This is a model theorem. It does not establish first-read charging, prefix-local honest/forged binding, or a probability bound. Full statement:

```lean
theorem prefix_verifier_owner {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        ∀ i, i < plenK pre →
        (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.verifier →
        ∃ (before between : List KBlk) (L' V' : List (Bytes × State))
          (inp' : Input) (ok' : Bool),
          pre = before ++ KBlk.sub L' inp' ok' V' :: between ∧
          plenK before + L'.length ≤ i ∧ i < plenK before + L'.length + V'.length ∧
          (V', ok') = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp')
```

The parameters are arbitrary; the block equality selects a submission and the origin and index hypotheses select a read in its prefix. These do not constrain adversary submissions or queries. There are no additional hypotheses. No earlier premise or theorem changed.

Stopped in item 1 before connecting the honest visit to its chain and the accepted forged rows. The five-case first-read argument and the charge for the earlier verifier pass remain open. Item 2 (`FreshKS`, `ProverFirstPaid`, and the `kScore_le` and `genNK_once_blocks` links) and item 3 (the sep campaign bound and comparisons) are not delivered. The existing round 226 counterexample already refutes the four-case port. No new counterexample is claimed.

Focused X20 compile and axiom audit: `RR-LEAN-ROUND234-RECEIPTS.json`; ordered search path: `RR-LEAN-ROUND234-LEAN-PATH.txt`. Earlier imports are reused. Attempts a1 and a2 failed elaboration; a3 exits 0. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
