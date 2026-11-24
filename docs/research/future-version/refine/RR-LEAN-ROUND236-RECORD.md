Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

## Round 236

Item 1 is proved as the model theorem `prefix_honest_forged_binding`. For a selected accepted submission, a simulator-origin read in its earlier log that shares a decodable address with a forged row identifies a visit in the preceding blocks whose drawn roots include the forged first root, or the prefix collision event, or the prefix domain-answer event. Both chains and both exceptional events use `before ++ V`. The proof applies `chain_binding_cross88` to that prefix and uses the accepted verifier chain, the actual call block and the root-drawn theorem. It does not establish a probability bound or source refinement.

Item 2 is partial: `verifier_before_selected` identifies the earlier verifier pass for a verifier-origin read and its evaluated log. It does not prove that the first read is charged to that pass, or establish the five-case paid-or-reused disjunction. Stopped at the first-read charge connection. `ProverFirstPaid`, FreshKS for `genNK`, and the sep campaign bound remain open. No counterexample is claimed.

The full statements of the model theorem and its local model helpers follow. The structural hypotheses select a good execution block list, indices, or an existing chain. In the binding theorem, the selected submission is accepted; `hdec`, `hT` and `inert` are the existing decoding and node-separation conditions, and `budget` is the first-read budget. These do not constrain adversary submissions or queries. The theorem retains those conditions; it does not establish their campaign attachments.

`AspisRR.Round236.chain_take_prefix` (`lean/refine/AspisRR236Prefix.lean:16`):

```lean
theorem chain_take_prefix (x : Public) (pre post : List (Bytes × State))
    (root : State) (payload : Nat → Bytes) (n i : Nat) (s : State)
    (h : Round77.ChainAt x (pre ++ post) root payload n i s) (hi : i < pre.length) :
    Round77.ChainAt x pre root payload n i s
```

`AspisRR.Round236.simulator_before_selected` (`lean/refine/AspisRR236Prefix.lean:31`):

```lean
theorem simulator_before_selected (pre : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (i : Nat)
    (hi : i < (pre.flatMap KBlk.log ++ L).length)
    (ho : ((pre ++ [KBlk.sub L inp ok V]).flatMap KBlk.orig)[i]? =
      some VisitTrace.Origin.simulator) :
    ∃ (before between : List KBlk) (S CL : List (Bytes × State)) (w : Invocation SRun),
      pre = before ++ KBlk.call S CL w :: between ∧
      plenK before ≤ i ∧ i < plenK before + (S.length + CL.length) ∧
      S.length ≤ i - plenK before
```

`AspisRR.Round236.verifier_before_selected` (`lean/refine/AspisRR236Prefix.lean:71`):

```lean
theorem verifier_before_selected (pre : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (post : List KBlk)
    (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (good : GoodK tape D H (pre ++ KBlk.sub L inp ok V :: post) 0) (i : Nat)
    (hi : i < (pre.flatMap KBlk.log ++ L).length)
    (ho : ((pre ++ [KBlk.sub L inp ok V]).flatMap KBlk.orig)[i]? =
      some VisitTrace.Origin.verifier) :
    ∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
      pre = before ++ KBlk.sub L' inp' ok' V' :: between ∧
      plenK before + L'.length ≤ i ∧ i < plenK before + L'.length + V'.length ∧
      (V', ok') = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp')
```

`AspisRR.Round236.prefix_call_simulator_class` (`lean/refine/AspisRR236Prefix.lean:117`):

```lean
theorem prefix_call_simulator_class (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (before between after : List KBlk)
    (S CL : List (Bytes × State)) (w : Invocation SRun)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (good : GoodK tape D H (before ++ KBlk.call S CL w ::
      (between ++ KBlk.sub L inp ok V :: after)) 0)
    (i : Nat) (a : Bytes) (u : State)
    (hlo : plenK before + S.length ≤ i)
    (hhi : i < plenK before + S.length + CL.length)
    (hl : ((before ++ KBlk.call S CL w :: between).flatMap KBlk.log ++ L ++ V)[i]? = some (a,u)) :
    LeafShape a ∨ NodeAddr ((before ++ KBlk.call S CL w :: between).flatMap KBlk.log ++ L ++ V) a ∨
      ChalShape a ∨ ∃ k', k' ≤ 71 ∧ Round77.ChainAt Round155.fixedPublic
        ((before ++ KBlk.call S CL w :: between).flatMap KBlk.log ++ L ++ V)
        (Round163Core.indexedValue (saltsN tape w.history) (baseN (before.filter KBlk.isCall).length) H 18 0)
        Round87.payload k' i u
```

`AspisRR.Round236.prefix_honest_forged_binding` (`lean/refine/AspisRR236Prefix.lean:157`):

```lean
theorem prefix_honest_forged_binding {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
        bs = pre ++ KBlk.sub L inp true V :: post →
        let before := pre.flatMap KBlk.log ++ L
        ∀ (i : Nat) (a : Bytes) (u : State), i < before.length →
        before[i]? = some (a,u) →
        (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator →
        ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
        AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
        FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
        ∀ (j : Nat) (u' : State),
        (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
          ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
        ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
          ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
            root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
            BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
            AspisRR.Round220.DomainPrefixAnswer (before ++ V))
```

Focused X20 compiles and axiom audits: `RR-LEAN-ROUND236-RECEIPTS.json`; ordered search paths: `RR-LEAN-ROUND236-LEAN-PATH.txt` and `RR-LEAN-ROUND236-A1-LEAN-PATH.txt`. The first attempt failed before elaboration on a missing dependency object; that committed dependency was compiled into the overlay. Attempt a5 failed elaboration; a6 and a7 exit 0. Earlier imports are reused. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
