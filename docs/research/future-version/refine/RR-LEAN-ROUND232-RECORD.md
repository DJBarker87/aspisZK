Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

# Round 232

Item 1 is partial. `AspisRR232Binding.lean:19` proves the following model theorem, with a selected accepted submission and an honest-origin read in the whole run:

```lean
theorem honest_read_forged_binding_vis {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) {O : Type}
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (hv : v.1 = (run H (genNK tape C D)).1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (inert : NodeInert v.1)
    (i0 : Nat) (a : Bytes) (u0 : State) (hi0 : v.1[i0]? = some (a, u0))
    (hhon : (run H (genNK tape C D)).2.2.1[i0]? = some VisitTrace.Origin.sampler ∨
      (run H (genNK tape C D)).2.2.1[i0]? = some VisitTrace.Origin.simulator)
    (T : Table Bytes State) (hT : ∀ b w, T b = some w → (b, w) ∈ v.1)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L : List (Bytes × State)) (inp : Input)
        (V : List (Bytes × State)),
        bs = pre ++ KBlk.sub L inp true V :: post →
        ∀ (j : Nat) (u1 : State), (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
          ⟨inp.statement, []⟩)).1[j]? = some (a,u1) →
        ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
          ((∃ w : Invocation SRun, w ∈ (run H (genNK tape C D)).2.2.2 ∧
            root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
            BinCombinedMerkleCollision.Coll iv Q v ∨ AspisRR.Round220.DomainPrefixAnswer v.1)
```

The selected submission is identified by a block decomposition. The honest read and the visit in the conclusion can occur anywhere in the full campaign, including after the selected submission. Therefore this is not the requested prefix binding theorem and cannot justify reuse for the selected submission. The budget, log consistency context, `NodeInert`, decodability and acceptance serve the existing binding argument; `NodeInert` is an event exclusion, and acceptance is the event being analyzed. The table entries are drawn from the log. The block equality selects an actual accepted submission and imposes no restriction on the adversary. All other arguments are parameters. This is a model theorem, not a source refinement or probability bound.

The proof extends the selected prefix's forged-row chain to the full log, uses the full-run entry classification, then uses the visit agreement and root-drawn theorem. The missing step is a prefix-local classification that identifies the honest visit as preceding the selected verifier pass. The five-case first-read theorem, including charging an earlier verifier pass, remains open. Round 226's `repeat_second_pass_first_read_verifier` is the existing compiled counterexample to the four-case port. No new counterexample is claimed.

Item 2 is not delivered: the genNK `ProverFirstPaid` and FreshKS bound linked to `kScore_le` and `genNK_once_blocks` remain open. Item 3 is not delivered: no genNK sep campaign bound or requested numerical comparisons are established. No earlier theorem or premise was changed, and `t` was not redefined. The real program and any bit figure are out of scope.

The X20 compile and axiom audit are in `RR-LEAN-ROUND232-RECEIPTS.json`; the ordered path list is `RR-LEAN-ROUND232-LEAN-PATH.txt`. Dependency compiles were run for the missing round 229 and 230 objects. The first attempt could not find the compiler; the second lacked a dependency object; the third exposed a type annotation error. The successful source is the final hash in the receipts. Raised limits: none.

Landing check exits 0.

Status: target not yet established.
