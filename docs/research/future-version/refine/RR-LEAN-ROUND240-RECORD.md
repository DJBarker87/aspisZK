Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved.

## Round 240

Item 1 is partial. `AspisRR.Round240.prefix_first_read_classified` in `lean/refine/AspisRR240First.lean:17` is a model theorem. Its full statement is:

```lean
theorem prefix_first_read_classified {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (a : Bytes), a ∈ before.map Prod.fst →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      ∃ (i : Nat) (u : State) (o : VisitTrace.Origin),
        before[i]? = some (a,u) ∧
        (run H (genNK tape C D)).2.2.1[i]? = some o ∧
        (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
        (o = VisitTrace.Origin.adversary ∨ o = VisitTrace.Origin.verifier ∨
          ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
            ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
              root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
              BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
              AspisRR.Round220.DomainPrefixAnswer (before ++ V)))
```

For an accepted selected submission and an address already read before its verifier pass, the result identifies its least pre-pass read and aligned origin and classifies that read as adversary, verifier, or an honest root witness, collision, or domain-prefix event. Its hypotheses are the selected accepted block decomposition, address membership in the pre-pass log, a table whose entries occur in the selected prefix, decodability, `NodeInert` on that prefix, its first-read budget, and occurrence in the selected forged-row log. These identify the event and carry the existing route predicate and budget; they do not impose a global restriction on the adversary. It establishes neither charging nor `Reused`, a mass bound, or a source refinement.

Stopped within item 1: identify the verifier pass for the least verifier-origin read and charge it, turn the drawn-root witness into the selected submission's `Reused`, and compose the five-case theorem. Item 2, `ProverFirstPaid` and FreshKS bounded by `kScore`, and item 3, the campaign bound with symbolic route mass, remain open. The terminal-arm adaptive transport and other END attachments remain open. No proposition restricting adversary submissions or queries was added.

The X20 compile attempts and axiom audits are in `RR-LEAN-ROUND240-RECEIPTS.json`; the ordered path is `RR-LEAN-ROUND240-LEAN-PATH.txt`. Earlier dependencies were reused, with the round 238 lane object rebuilt from its committed source. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
