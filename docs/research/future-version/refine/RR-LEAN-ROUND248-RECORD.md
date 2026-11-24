Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved.

## Round 248

Item 1 is partial. `AspisRR248Score.lean` proves the following model statements, not a source refinement:

```lean
theorem genNK_first_entry_weight {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (pre post : List Ent) (e : Ent)
    (split : (run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1 =
      pre ++ e :: post) (fresh : entAddr e ∉ pre.map entAddr) :
    wK wA wV e ≤ kScore wA wV
      ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) ∧
    fcount entAddr (entAddr e) (pre.reverse.map entAddr) [e] = 1 ∧
    fcount entAddr (entAddr e) ((pre ++ [e]).reverse.map entAddr) post = 0

theorem first_entry_split {A E : Type} [DecidableEq A] (addr : E → A)
    (a : A) (xs : List E) (mem : a ∈ xs.map addr) :
    ∃ pre e post, xs = pre ++ e :: post ∧ addr e = a ∧ a ∉ pre.map addr

theorem genNK_address_first_charge {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (a : Bytes)
    (mem : a ∈ ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1).map entAddr) :
    ∃ pre e post, (run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1 =
      pre ++ e :: post ∧ entAddr e = a ∧ a ∉ pre.map entAddr ∧
      wK wA wV e ≤ kScore wA wV
        ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) ∧
      fcount entAddr a (pre.reverse.map entAddr) [e] = 1 ∧
      fcount entAddr a ((pre ++ [e]).reverse.map entAddr) post = 0
```

`genNK_first_entry_weight` (line 16) uses round 247 on an identified first entry of the aligned run. `first_entry_split` (line 30) extracts such an entry from a finite list. `genNK_address_first_charge` (line 46) combines them: every address in the aligned run has a first entry whose weight is included in `kScore`, with exactly one count there and zero for later entries. Nonnegative weights and membership or an identified split are the hypotheses; these select a case and do not restrict the adversary. Generic address equality is decidable.

Stopped before `forged_start_charged_once`: the extracted first entry is not yet identified with the index and origin from `prover_first_paidK`, and the selected-pass fresh case is not yet identified as verifier-origin. The earlier-pass ownership and zero later count are not yet connected to this score theorem. The theorem does not establish a lower bound for the sum of submission hit indicators: multiple submissions may refer to the same start. No counterexample to the requested statement was compiled.

Item 2 is not delivered. A pointwise aggregation and a probability transport to the score are still needed before `kScore_le` yields the claimed mass inequality; the four requested comparisons therefore have not been derived. The route mass remains symbolic. `FreshSaltInventory` and `salt_log_law` derive a presampling law for distinct salt addresses on the END experiment; they do not themselves establish the adaptive terminal transport.

The X20 focused compile and axiom audits are in `RR-LEAN-ROUND248-RECEIPTS.json` with `RR-LEAN-ROUND212-LEAN-PATH.txt`. The first compile failed on an unavailable dependency object; the source was changed before the succeeding focused compile. The round 247 dependency was emitted into the overlay. Imports were otherwise reused. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
