import AspisDigCausalRecords

/-! Relate the indexed semantic record recurrence to the actual causal state.
The model parser success is a concrete byte-format premise, not a state fact. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft
open AspisRefine.SemanticTranscript (recordStep recordState)

def prefixParsed (b : Bytes) (p : r1_wire.Prefix) : Parsed :=
  ⟨b,p.records.val.map codecModelBytes⟩

/-- The parser's first record is the fixed empty semantic record, for every
successful semantic row list; the remaining records stay symbolic. -/
theorem semanticRows_zero (fuel : Nat) (b : Bytes) (rs : List Bytes)
    (h : OraclePortCompactDraft.semanticRows (fuel+1) 0 b = some rs) :
    rs[0]?.getD [] = PublicInitFrame.emptyRecord := by
  have hs : rowShape 0 = (0,0) := by decide
  simp only [OraclePortCompactDraft.semanticRows,hs,
    show ¬ 14 ≤ (0 : Nat) by omega,ite_false,Nat.zero_div,Nat.add_zero,
    false_and,not_false_eq_true,ite_false,slice,List.take_zero,
    List.append_nil] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i hh
      cases ht : OraclePortCompactDraft.semanticRows fuel 1 (b.drop 5) with
      | none => simp [ht] at h
      | some tail =>
        simp [ht] at h
        subst rs
        simp only [List.getElem?_cons_zero,Option.getD_some]
        have he : b.take 5 = (⟨0 % 256, Nat.mod_lt _ (by decide)⟩ :: le32 0) :=
          Classical.not_not.mp hh
        exact he.trans (by rfl)

/-- Specialize the strict first-record fact to the whole packed parser. -/
theorem parsed_zero (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) :
    parsed.semantic[0]?.getD [] = PublicInitFrame.emptyRecord := by
  unfold AspisOneTx.parseSummed at hp
  split at hp
  · contradiction
  · split at hp
    · contradiction
    · cases hrs : OraclePortCompactDraft.semanticRows 27 0 (slice b 48 6983) with
      | none => simp [hrs] at hp
      | some rs =>
        simp [hrs] at hp
        subst parsed
        exact semanticRows_zero 26 _ rs hrs

/-- Every source record through 26 is the exact model row payload. -/
theorem recordStep_row (H : Oracle) (b : Bytes) (p : r1_wire.Prefix)
    (i : Nat) (hi : i < 27) (s : State) :
    recordStep H p i s = (step H (H (RawTranscriptFrameBytes.absorb s i
      (rowBytes (storedView b (prefixParsed b p)) i)))).2 := by
  simp only [recordStep,rowBytes,if_pos hi,storedView,prefixParsed]

/-- Before row 26's opening reseed, both causal constructions have exactly
the same state. Initialization includes the public frame and the empty row 0. -/
theorem record_state_causal (H : Oracle) (pub : LiteralTranscript.Public)
    (b : Bytes) (p : r1_wire.Prefix)
    (hp : AspisOneTx.parseSummed b = some (prefixParsed b p))
    (n : Nat) (hlo : 1 ≤ n) (hhi : n ≤ 26) :
    recordState H p n (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b))) =
      causalState H pub b (prefixParsed b p) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      have hz := parsed_zero b (prefixParsed b p) hp
      rw [recordState,recordState,recordStep_row H b p 0 (by omega)]
      simp only [rowBytes,storedView,if_pos (by omega : 0 < 27),hz]
      simp only [causalState,causalStep,ite_true]
      rfl
    · rw [recordState,recordStep_row H b p n (by omega),ih (by omega) (by omega)]
      simp only [causalState,causalStep,if_neg h0,
        if_neg (by omega : n ≠ 26)]

/-- The sole difference at the semantic/opening boundary is the actual
opening reseed. It is applied once, after row 26's advance. -/
theorem record_state_reseed (H : Oracle) (pub : LiteralTranscript.Public)
    (b : Bytes) (p : r1_wire.Prefix)
    (hp : AspisOneTx.parseSummed b = some (prefixParsed b p)) :
    H (RawTranscriptFrameBytes.reseed pub.tag
      (recordState H p 27 (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b))))) =
      causalState H pub b (prefixParsed b p) 27 := by
  rw [recordState,recordStep_row H b p 26 (by omega),record_state_causal H pub b p hp 26 (by omega) (by omega)]
  conv_rhs => rw [causalState]
  simp only [causalStep,show (26 : Nat) ≠ 0 by omega,ite_false,ite_true]

#print axioms semanticRows_zero
#print axioms parsed_zero
#print axioms recordStep_row
#print axioms record_state_causal
#print axioms record_state_reseed
end AspisRefine.Messages
end
