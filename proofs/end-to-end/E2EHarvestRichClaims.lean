import E2EHarvestRichPassed
import AspisBlitzRustCleanFinal
import E2EHarvestRichStrictFrames
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep


open AspisE2E.PortH.G1.ReplyBit AspisRefine.SemanticTranscript
open AspisE2E.PortH.G1.Labelled


open AspisRefine.Semantic



open AspisRefine.SemanticTranscript


open AspisBlitzRustClean

def claimsReady (p : r1_wire.Prefix) : Prop :=
  ∃ claims extra last,
    r1_semantic.claims p = .ok (.Ok claims) ∧
    (∀ j l, CanonQM31 (Relation.arrayAt (Relation.arrayAt claims j) l)) ∧
    r1_wire.ValidatedRecord.decode_k 29#usize ⟨25#u8,recordAt p 25#u8⟩ 87#usize = .ok (.Ok extra) ∧
    (∀ l, CanonQM31 (Relation.arrayAt extra l)) ∧
    r1_wire.ValidatedRecord.decode_k 29#usize ⟨26#u8,recordAt p 26#u8⟩ 0#usize = .ok (.Ok last) ∧
    ∀ l, CanonQM31 (Relation.arrayAt last l)

theorem claims_ready (p : r1_wire.Prefix) (valid : StrictFrames p)
    (box : ClaimsBoxOK) : claimsReady p := by
  have h25 := valid 25#u8 (by decide)
  have h26 := valid 26#u8 (by decide)
  simp only [StrictRecord,show (25#u8).val = 25 from rfl, dite_eq_right (by decide : ¬25 < 25),
    ite_true] at h25
  simp only [StrictRecord,show (26#u8).val = 26 from rfl, dite_eq_right (by decide : ¬26 < 25),
    show ¬26 = 25 by decide, ite_false, ite_true] at h26
  obtain ⟨r25,d25⟩ := h25
  obtain ⟨r26,d26⟩ := h26
  obtain ⟨len,low⟩ := circle_low_sequence 0 _ r25 d25
  obtain ⟨len26,low26⟩ := circle_low_sequence 1 _ r26 d26
  have window := fun (off : Usize) (bound : off.val+29 ≤ 116) =>
    decode_k_returns 29#usize ⟨25#u8,recordAt p 25#u8⟩ 116 (by decide)
      len _ low off bound (by exact (show 14 ≤ 25 by decide))
  obtain ⟨c0,d0,k0⟩ := window 0#usize (by decide)
  obtain ⟨c1,d1,k1⟩ := window 29#usize (by decide)
  obtain ⟨c2,d2,k2⟩ := window 58#usize (by decide)
  obtain ⟨ex,de,ke⟩ := window 87#usize (by decide)
  obtain ⟨last,dl,kl⟩ := decode_k_returns 29#usize ⟨26#u8,recordAt p 26#u8⟩ 29 (by decide)
    len26 _ low26 0#usize (by decide) (by exact (show 14 ≤ 26 by decide))
  obtain ⟨claims,ok,atRow⟩ := claims_converse_clean box p _ c0 c1 c2
    (validated_record_in_bounds p 25#u8 (by decide)) d0 d1 d2
  refine ⟨claims,ex,last,ok,?_,de,ke,dl,kl⟩
  intro j l
  change ∀ j : Fin 3, Relation.arrayAt claims j = _ at atRow
  rw [atRow]
  fin_cases j
  · exact k0 l
  · exact k1 l
  · exact k2 l

#print axioms claims_ready
end AspisRefine.Messages
