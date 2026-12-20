import rev.WireBound
import rev.ScanExecutable

/-!
# Independent Referee Audit Probes for `refine/rev/*`

Compiled against the clean empty-directory build of `refine/rev/*.lean` on the pinned
V2-PIN-1 verifier (`AspisV2/Funs.lean`, SHA-256 `d43f8547`).

Checks:
1. Exact types and axiom closures of `verifier_ok_of_wire`, `emitted_ok_v2`,
   `WireAcceptance`, `wireMiss`, and `wire_bound`.
2. Concrete numeric instantiations of `wire_bound` (`< 2^(-37)` at `Q = 2^96`, `< 2/5` at
   `Q = 2^127`) for the exact reverse acceptance predicate `wireMiss`, with no loss and no
   extra hypotheses beyond `BCH25_Theorem_4_6 G`.
3. Exact allocation premise equivalence (`VerifierAllocations` = `120`, `64`, `60` quintics).
4. Exact `8*j + 7` boundary behaviour of `StopsMinimal` when the 21st distinct query falls on
   word 7 (index 23) of block 2: `stops.scan = 2` is rejected and `stops.scan = 3` is forced.
-/

namespace V2.Refine.Rev.Referee
open Aeneas Aeneas.Std AspisV2
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

#check @V2.Refine.Rev.WireAcceptance
#check @V2.Refine.Rev.OnlineV2.accepted
#check @V2.Refine.Rev.verifier_ok_of_wire
#check @V2.Refine.Rev.emitted_ok_v2
#check @V2.Refine.Rev.wireMiss
#check @V2.Refine.Rev.wire_bound
#check @V2.Refine.Rev.VerifierAllocations
#check @V2.Refine.Rev.StatementValid
#check @V2.Refine.Rev.InputBytesMatch
#check @V2.Refine.Rev.StopsMinimal
#check @V2.Refine.Rev.NodesOrd
#check @V2.Refine.Rev.DropScratchRawOk

/-- Concrete numeric instantiation of `wire_bound` at `Q = 2^96` directly for `wireMiss`. -/
theorem probe_wire_bound_at_2_96
    (p : Payment.Public) (env : Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
        wireMiss p env (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  (wire_bound p env u bch (2 ^ 96)).trans_lt v2_bound_at_2_96

/-- Concrete numeric instantiation of `wire_bound` at `Q = 2^127` directly for `wireMiss`. -/
theorem probe_wire_bound_at_2_127
    (p : Payment.Public) (env : Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Exchange.Words (2 ^ 127) =>
        wireMiss p env (2 ^ 127) (byteRun u (2 ^ 127) [] y)) <
      2 / 5 :=
  (wire_bound p env u bch (2 ^ 127)).trans_lt v2_bound_at_2_127

/-- Allocation premise matches exactly the three `heap.filled` sizes `120`, `64`, `60`. -/
theorem probe_allocations_exact :
    VerifierAllocations ↔
      Reservation 120#usize ∧ Reservation 64#usize ∧ Reservation 60#usize := by
  constructor
  · intro h; exact ⟨h.semantic, h.equality, h.weights⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, b, c⟩

/-- Witness stream where duplicates at indices 20, 21, 22 delay the 21st distinct query to
word 7 (index 23) of block 2: `Partial.scan (8 * 2 + 7) = Partial.scan 23` has cardinality 20 < 21,
whereas `Partial.scan 24` (and hence `Partial.scan (8 * 3 + 7) = Partial.scan 31`) has cardinality 21.
Thus `StopsMinimal.scanAt` forbids `stops.scan = 2` and forces entry into block 3, matching
`TranscriptF5.queries_loop0_loop0.body`. -/
private def word7Stream (i : Fin 64) : Option ℕ :=
  if i.val < 20 then some i.val
  else if i.val < 23 then some 0
  else if i.val = 23 then some 20
  else some (i.val + 100)

private theorem scan_word7_prefix_23 :
    ∃ S, Partial.scan 23 (fun i : Fin 23 => word7Stream ⟨i.val, by omega⟩) ∅ = some S ∧
      S.card = 20 := by
  have hL : scanList 23 (fun i : Fin 23 => word7Stream ⟨i.val, by omega⟩) [] =
      some (List.range 20) := by
    decide
  have h := scanList_nodup_toFinset 23 (fun i : Fin 23 => word7Stream ⟨i.val, by omega⟩) []
    (List.range 20) List.nodup_nil hL
  refine ⟨(List.range 20).toFinset, h.2, ?_⟩
  rw [List.toFinset_card_of_nodup h.1, List.length_range]

private theorem scan_word7_prefix_31 :
    ∃ S, Partial.scan 31 (fun i : Fin 31 => word7Stream ⟨i.val, by omega⟩) ∅ = some S ∧
      S.card = 21 := by
  have hL : scanList 31 (fun i : Fin 31 => word7Stream ⟨i.val, by omega⟩) [] =
      some (List.range 21) := by
    decide
  have h := scanList_nodup_toFinset 31 (fun i : Fin 31 => word7Stream ⟨i.val, by omega⟩) []
    (List.range 21) List.nodup_nil hL
  refine ⟨(List.range 21).toFinset, h.2, ?_⟩
  rw [List.toFinset_card_of_nodup h.1, List.length_range]

theorem probe_word7_boundary :
    (∃ S, Partial.scan (8 * 2 + 7) (fun i : Fin (8 * 2 + 7) => word7Stream ⟨i.val, by omega⟩) ∅ =
        some S ∧ S.card < 21) ∧
    (∃ S, Partial.scan (8 * 3 + 7) (fun i : Fin (8 * 3 + 7) => word7Stream ⟨i.val, by omega⟩) ∅ =
        some S ∧ S.card = 21) := by
  obtain ⟨S23, h23, c23⟩ := scan_word7_prefix_23
  obtain ⟨S31, h31, c31⟩ := scan_word7_prefix_31
  exact ⟨⟨S23, h23, by omega⟩, ⟨S31, h31, c31⟩⟩

#print axioms verifier_ok_of_wire
#print axioms emitted_ok_v2
#print axioms wire_bound
#print axioms probe_wire_bound_at_2_96
#print axioms probe_wire_bound_at_2_127
#print axioms probe_allocations_exact
#print axioms probe_word7_boundary

end
end V2.Refine.Rev.Referee
