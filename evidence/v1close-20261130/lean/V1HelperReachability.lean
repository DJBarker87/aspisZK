import ComposeCheckZeroSampler
import ComposeCheckZeroSparse
import ComposeCheckZeroWitness

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LinkModel
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeCheckZero
open PVSim PVSim.Causal
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

/-- The installed canonical representation forces the field to be much larger
than both witnesses' finite sets of helper poles. -/
theorem canonical_field_large {F : Type} [Field F] [Fintype F]
    (base : Subfield F) (words : CanonicalWords18 base) (tower : TowerBasis base) :
    8192 < Fintype.card F := by
  rw [← Fintype.card_congr (canonicalRep22 base words tower)]
  norm_num [Q4, Fintype.card_fun]

/-- A clear helper input is reachable by actual 32-byte squeeze answers.
This discharges existence, rather than assuming a successful helper test. -/
theorem helper_clear_answers {F : Type} [Field F] [Fintype F]
    (base : Subfield F) (words : CanonicalWords18 base) (tower : TowerBasis base)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) :
    ∃ lambda chi : State,
      helperClear23 pre index variant
        (canonicalRep22 base words tower (Semantic.sample lambda))
        (canonicalRep22 base words tower (Semantic.sample chi)) := by
  obtain ⟨chi,hchi,_⟩ := helper_common_clear pre pre index variant 0
    (canonical_field_large base words tower)
  let rep := canonicalRep22 base words tower
  refine ⟨challengeState (rep.symm 0) 0, challengeState (rep.symm chi) 0, ?_⟩
  simpa only [sample_challengeState, Equiv.apply_symm_apply] using hchi

/-- The headline's clear helper-balance hypothesis and the installed padding
produce a complete successful semantic input for EVERY retained Ready value.
No payment witness is chosen or replaced by this theorem. -/
theorem installed_helper_reachable {F E : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (hpivot : pivot ∉ g.inactive)
    (balance : ∀ lambda chi, helperClear23 pre index variant lambda chi →
      ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0)
    (ready : Ready21) :
    let rep := canonicalRep22 base words tower
    ∃ (lambda chi : State) (raw hs : List Q4),
      helper23 pivot g layout rep pre index variant (Semantic.sample lambda) (Semantic.sample chi) = .ok raw ∧
      Semantic.applyPadding (padding23 pivot g base layout words tower rep ready) raw = .ok hs ∧
      hs.length = 1024 ∧ Semantic.sum hs = Semantic.zero := by
  intro rep
  obtain ⟨lambda,chi,hclear⟩ := helper_clear_answers base words tower pre index variant
  let raw := List.ofFn (fun k : Fin 1024 => rep.symm
    (TraceValidityP.helperR pre index variant (rep (Semantic.sample lambda))
      (rep (Semantic.sample chi)) (layout.phys k)))
  have hh : helper23 pivot g layout rep pre index variant
      (Semantic.sample lambda) (Semantic.sample chi) = .ok raw := by
    unfold helper23
    rw [if_pos hclear]
  obtain ⟨hl,hz⟩ := witness_helper_native pivot g layout rep
    (PTOP.ComposeFinal52P.addLaw52 base words tower) pre index variant balance _ _ raw hh
  obtain ⟨hs,hp,hlen,hsum⟩ := padding23_preserves_sum pivot g base layout words tower hpivot ready raw hl
  exact ⟨lambda,chi,raw,hs,hh,hp,hlen,hsum.trans hz⟩

#print axioms canonical_field_large
#print axioms helper_clear_answers
#print axioms installed_helper_reachable
end V1Close
