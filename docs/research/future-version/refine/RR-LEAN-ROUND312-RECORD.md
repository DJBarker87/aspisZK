Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

The following are model-level helpers, not source refinements. No hypotheses restrict adversary queries or submissions. The definitions and complete statements are in the cited sources.

`lean/refine/AspisRR312Replay.lean:20` proves `erase_replayOrigin`: erasing origin tags commutes with occurrence-aware replay, for every origin program and prior log. It does not establish that the prior log is an actual execution prefix.

`lean/refine/AspisRR312Segment.lean:40` proves `erase_originSegment`: the constructor-marked segment erases exactly to `countedSegment`, for arbitrary sample and call code, campaign, history, and index. Direct asks and submission-program reads use ask tags; honest sample and call-code reads use honest tags. Earlier verifier reads are marked ask before replay, so their removal on actual campaign prefixes remains an obligation.

`lean/refine/AspisRR312Prover.lean:24` proves `erase_originProdNK`: the origin-marked prover erases to `prodNK`. `lean/refine/AspisRR312Campaign.lean:15` proves `origin_campaign_projection`: its recorded campaign projects to the actual `prodNK` campaign log and run list at `decision separatedNode`. Neither theorem proves the origin-count budget or the route-mass bound.

Full statements:

```lean
theorem erase_replayOrigin {O : Type} (p : OriginProgram O) :
    ∀ L, eraseOrigin (replayOrigin L p) = Round285.replay L (eraseOrigin p)
```

```lean
theorem erase_originSegment {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    eraseOrigin (originSegment sample code nc pc D C j h i) =
      countedSegment sample code nc pc D C j h i
```

```lean
theorem erase_originProdNK {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    eraseAdv (originProdNK tape C D fallback) = prodNK tape C D fallback
```

```lean
theorem origin_campaign_projection {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (m : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) :
    ((eval H (campOrigins D (originProdNK tape C D fallback) m L h)).1,
      (eval H (campOrigins D (originProdNK tape C D fallback) m L h)).2.1) =
      eval H (camp D (decision separatedNode) (prodNK tape C D fallback) m L h)
```

The source and compiled dependencies for the KSC interface are from `origin/aspis/rr-ksc-20261125` at `0450d6c4242bd5482584f4c3293a0c678138ed68`; those sources are not yet present on this branch. Focused receipts and axiom results are in `RR-LEAN-ROUND276-RECEIPTS.json`.

L1 remains open at the proof that the replayed verifier reads are consumed on actual prefixes, the structural ask count including submission-program reads, and its budget. `AdvBudgetN` is defined on `CampN`, whereas this campaign has type `CampNK`; a corresponding interleaved count budget and its relationship to any intended `AdvBudgetN` instance must be made explicit. L2 remains open at the transport of the honest route to `NodeInert` and `mu_ev`; no per-call numerical figure is established. L3 and items (4a) and (4b) remain open. The named `SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv` hypothesis has not been used to claim a campaign bound. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
