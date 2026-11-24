Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The campaign terminal-arm target is not proved.

## Round 237

Item 1 is partial. `AspisRR.Round237.sampler_not_decodable` (`lean/refine/AspisRR237Sampler.lean:17`) proves the sampler-origin case impossible when the address is decodable from a table supported on an inert prefix. Its full statement is:

```lean
theorem sampler_not_decodable {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (a : Bytes) (u : State)
    (hl : (run H (genNK tape C D)).1[i]? = some (a,u))
    (hs : (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler)
    (prelog : List (Bytes × State)) (T : Table Bytes State)
    (hT : ∀ b z, T b = some z → (b,z) ∈ prelog)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none) (inert : NodeInert prelog) : False
```

This is a model theorem. `hl` and `hs` identify the read and its origin; `hT`, `hdec`, and `inert` are the table support, decodability and inertness conditions used by the existing prefix binding argument. They impose no restriction on adversarial submissions or queries. The theorem uses the round 230 entry classification and the existing `decodable_class`; it does not prove a first-read statement, a charge, reuse, a mass bound, or a source refinement.

Stopped within item 1, before combining the first occurrence with the selected-prefix honest binding and the earlier verifier's first-read charge. The five-case `first_read_paid_or_reused` is not established. Item 2, `ProverFirstPaid` and the FreshKS bound linked to `kScore_le` and `genNK_once_blocks`, is not delivered. Item 3, the campaign bound with symbolic route mass, is not delivered. The transport to the terminal-arm consumer and remaining END attachments remain open.

Focused X20 results, including the failed launcher and elaboration attempts, are in `RR-LEAN-ROUND237-RECEIPTS.json`; the ordered path list is `RR-LEAN-ROUND237-LEAN-PATH.txt`. The successful compile reused imported objects. Raised limits: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
