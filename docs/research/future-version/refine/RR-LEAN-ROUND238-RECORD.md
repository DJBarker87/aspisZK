Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved.

## Round 238

Item 1 is partial. The following model theorems are in `lean/refine/AspisRR238Prefix.lean`. They neither refine the real program nor bound probability.

`sampler_prefix_impossible` (line 16) repeats the round 237 sampler exclusion using the imported entry classification. Full statement:

```lean
theorem sampler_prefix_impossible {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (a : Bytes) (u : State)
    (hl : (run H (genNK tape C D)).1[i]? = some (a,u))
    (hs : (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler)
    (prelog : List (Bytes × State)) (T : Table Bytes State)
    (hT : ∀ b z, T b = some z → (b,z) ∈ prelog)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none) (inert : NodeInert prelog) : False
```

`prefix_read_classified` (line 33) combines that exclusion with prefix honest binding. For an identified earlier read of a decodable address also read in the selected accepted pass, its origin is adversary or verifier, or the forged root is drawn by an earlier honest visit, or the collision or domain event holds. Full statement:

```lean
theorem prefix_read_classified {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (i : Nat) (a : Bytes) (u : State) (o : VisitTrace.Origin), i < before.length →
      before[i]? = some (a,u) →
      (run H (genNK tape C D)).2.2.1[i]? = some o →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      o = VisitTrace.Origin.adversary ∨ o = VisitTrace.Origin.verifier ∨
      ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
        ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
          root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
          BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
          AspisRR.Round220.DomainPrefixAnswer (before ++ V))
```

The ordinary parameters specify the campaign, tape, oracle, decoder, and collision bound. The selected block equality identifies an accepted pass; `i`, `read`, and `hor` identify a read and its origin; table support and decodability, inertness, the first-read budget, and the selected-row read are the existing binding conditions. These conditions do not restrict what the adversary submits or queries. The result does not assert that `i` is the first read, that the adversary or verifier case is charged, or that the honest witness implies `Reused`. No premise was changed in an earlier theorem.

Stopped within item 1: first-occurrence extraction, the earlier verifier ownership and charge, and conversion of the honest-root witness to `Reused` remain. Item 2 (`ProverFirstPaid` and FreshKS bounded by `kScore`) and item 3 (campaign bound with symbolic route mass) are not established. The terminal-arm transport and END attachments remain open.

The X20 compile results and axiom audits are in `RR-LEAN-ROUND238-RECEIPTS.json`; the ordered path is `RR-LEAN-ROUND238-LEAN-PATH.txt`. Round 236 was emitted as an object from its committed source. Other imported evidence was reused. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
