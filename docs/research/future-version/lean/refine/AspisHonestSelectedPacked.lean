import AspisHonestStoredOpening

/-! Exact packed reads on the full stored wire. The first-occurrence selector
is retained, including the absent-leaf case; no global word identity is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSelectedPacked
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open MixedLeafEncoding FoldedLeafCodec
attribute [local instance] Classical.propDecidable

theorem position_sound (q : Fin 22 → Fin 262144) (kind i pos : Nat)
    (h : selectedPosition q kind i = some pos) : pos < 22 ∧ index q kind pos = i := by
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),
    of_decide_eq_true (List.find?_some (p := fun pos => decide (index q kind pos = i)) h)⟩

variable (r0 : State) (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev result := HonestStoredOpening.result r0 p o c1 c2 v s n0 n1 n2 pairs

theorem opening (pos : Fin 22) :
    OraclePortSelectedDraft.opening (result r0 p o c1 c2 v s n0 n1 n2 pairs) pos.val =
      HonestPackedOpenings.block c1 c2 v s pos := by
  let front := HonestStoredProof.front r0 o.row30.1 p o.row25 o.row26 o.row27
    (HonestStoredOpening.inactive o) (HonestStoredOpening.polynomials o)
  have h := HonestPackedOpenings.opening_read c1 c2 v s front
    (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2 ++ HonestCertificate.certificate pairs)
    (HonestStoredProof.front_length ..) [] pos
  simpa only [result, HonestStoredOpening.result, HonestStoredRun.parsed,
    HonestStoredRun.stored, HonestStoredRun.preCertificate, HonestStoredProof.wire,
    HonestMergedWire.wire, OraclePortSelectedDraft.opening, HonestCertificate.fixed_bytes, List.append_assoc, front] using h

theorem packed0 (i : Nat) :
    packed (result r0 p o c1 c2 v s n0 n1 n2 pairs) HonestMergedOrder.queries 0 i =
      (selectedPosition HonestMergedOrder.queries 0 i).map (fun _ => encodeC1 (c1 i)) := by
  unfold packed
  cases hp : selectedPosition HonestMergedOrder.queries 0 i with
  | none => rfl
  | some pos =>
    obtain ⟨hlt,he⟩ := position_sound _ _ _ _ hp
    have hi : 4*pos = i := (HonestMergedOrder.index_read 0 pos hlt).symm.trans he
    simp only [Option.map_some, ite_true]
    rw [opening r0 p o c1 c2 v s n0 n1 n2 pairs ⟨pos,hlt⟩,
      (HonestPackedOpenings.block_parts c1 c2 v s ⟨pos,hlt⟩).1, hi]

theorem packed1 (i : Nat) :
    packed (result r0 p o c1 c2 v s n0 n1 n2 pairs) HonestMergedOrder.queries 1 i =
      (selectedPosition HonestMergedOrder.queries 1 i).map (fun _ => encodeC2 (c2 i)) := by
  unfold packed
  cases hp : selectedPosition HonestMergedOrder.queries 1 i with
  | none => rfl
  | some pos =>
    obtain ⟨hlt,he⟩ := position_sound _ _ _ _ hp
    have hi : 4*pos = i := (HonestMergedOrder.index_read 1 pos hlt).symm.trans he
    simp only [Option.map_some, Nat.reduceEqDiff, ite_false, ite_true]
    rw [opening r0 p o c1 c2 v s n0 n1 n2 pairs ⟨pos,hlt⟩,
      (HonestPackedOpenings.block_parts c1 c2 v s ⟨pos,hlt⟩).2.1, hi]

theorem packed2 (i : Nat) :
    packed (result r0 p o c1 c2 v s n0 n1 n2 pairs) HonestMergedOrder.queries 2 i =
      (selectedPosition HonestMergedOrder.queries 2 i).map (fun _ => encodeFolded (v i)) := by
  unfold packed
  cases hp : selectedPosition HonestMergedOrder.queries 2 i with
  | none => rfl
  | some pos =>
    obtain ⟨hlt,he⟩ := position_sound _ _ _ _ hp
    have hi : pos = i := (HonestMergedOrder.index_read 2 pos hlt).symm.trans he
    simp only [Option.map_some, Nat.reduceEqDiff, ite_false]
    rw [opening r0 p o c1 c2 v s n0 n1 n2 pairs ⟨pos,hlt⟩,
      (HonestPackedOpenings.block_parts c1 c2 v s ⟨pos,hlt⟩).2.2.2.2.1]
    change some (encodeFolded (v pos)) = some (encodeFolded (v i))
    rw [hi]

#print axioms position_sound
#print axioms opening
#print axioms packed0
#print axioms packed1
#print axioms packed2
end AspisRefine.HonestSelectedPacked
