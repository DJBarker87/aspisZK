import CoverSelectedPrelude
import CoverStatementEarlyMasks

/-! Preserve the selected field-mask pair while prescribing the two successful
helper values in ONE actual byte-oracle execution. -/
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeWidths35P PTOP.ComposeCheckZero
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeInstance44P PTOP.LinkModelPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] preludeCode treeCode semanticCode

/-- Strengthen the existing consistent-helper construction by recording the
actual returned helper values, not only semantic success. -/
theorem consistent_helper_values (d : AttemptData) (x : AspisRR.Public)
    (guard : sourcePublicCheck x = true) (H : Hash) (ready : Prelude.Ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (lambda chi : Q4) (raw hs : List Q4)
    (hh : helper lambda chi = .ok raw) (hp : pad raw = .ok hs)
    (hlength : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero) :
    ∃ K : Hash,
      eval K (preludeProgram14m d x) = eval H (preludeProgram14m d x) ∧
      eval K (treeCode x (input (nonceId d.coins.1) ready) 18) =
        eval H (treeCode x (input (nonceId d.coins.1) ready) 18) ∧
      ∀ prior, ∃ sem,
        (eval K (semanticCode x (nonceId d.coins.1) d.coins
          (eval K (preludeProgram14m d x)).2.store ready
          (lastState3 (eval K (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
          prior helper pad enc mask)).2.outcome = .success sem ∧
        sem.lambda = lambda ∧ sem.chi = chi := by
  let tree := treeCode x (input (nonceId d.coins.1) ready) 18
  obtain ⟨K,hl,hc,hkeep⟩ := two_draws_preserving_long x (lastState3 (eval H tree).2) lambda chi H
  have hmod := (public_guard35 x guard).1
  have h33 : x.pubBytes.length ≠ 33 := by omega
  have h39 : x.pubBytes.length ≠ 39 := by omega
  have hpre := programmed_prelude_unchanged x guard h33 h39 d.variant d.witness d.coins
    d.encoder d.available d.store H K hkeep
  have width := accepted_width35 H d x guard ready accepted
  have ht : eval K tree = eval H tree := programmed_c1_unchanged x H K _ 18
    (fun i _ => width i) hkeep
  refine ⟨K,hpre,ht,?_⟩
  intro prior
  rw [ht,semanticCode_eval]
  simp only [semanticFrom3,hl,hc,hh,hp,hlength,hsum,ne_eq,not_true_eq_false,ite_false]
  exact ⟨_,rfl,rfl,rfl⟩

/-- The fixed helper pair must work for every retained Ready. The installed
clear helper/padding facts below discharge this intermediate property. -/
def FixedHelperReachable {C D : Type} (s : CallInputs21 C D) (lambda chi : Q4) : Prop :=
  ∀ ready : Ready21, ∃ raw hs,
    s.helper lambda chi = .ok raw ∧
    Semantic.applyPadding (s.padding ready) raw = .ok hs ∧
    hs.length = 1024 ∧ Semantic.sum hs = Semantic.zero

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]

/-- Selected masks survive the actual helper programming. There is no
assumption that an arbitrary labelled path has consistent byte answers. -/
theorem selected_masks_prefix {C D : Type} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store)
    (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (lambda chi : Q4) (helper : FixedHelperReachable s lambda chi) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (H : Hash) (ready : Prelude.Ready),
      (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready ∧
      readySources23 pivot g base layout words tower (restrictReady21 ready) = some masks ∧
      ∀ prior, ∃ sem,
        (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
          (eval H (preludeProgram14m d s.publicInput)).2.store ready
          (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2)
          prior s.helper (Semantic.applyPadding (s.padding (restrictReady21 ready)))
          (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success sem ∧
        sem.lambda = lambda ∧ sem.chi = chi := by
  intro d
  obtain ⟨H,ready,ha,hm⟩ := selected_masks_prelude pivot g base words layout tower s store hpre entry u success masks
  obtain ⟨raw,hs,hh,hpad,hlen,hsum⟩ := helper (restrictReady21 ready)
  obtain ⟨K,hkeep,_,hsem⟩ := consistent_helper_values d s.publicInput guard H ready ha s.helper
    (Semantic.applyPadding (s.padding (restrictReady21 ready))) (backbone21 s).encodeC2
    (backbone21 s).maskSum lambda chi raw hs hh hpad hlen hsum
  exact ⟨K,ready,by rw [hkeep]; exact ha,hm,hsem⟩

/-- Original helper balance and padding facts work at ANY fixed clear pair,
including the replacement already chosen for the early/late field preimages. -/
theorem installed_fixed_helper (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (pre : EarlyRows.Columns F 10) (index : Nat) (variant : R0P.Variant)
    (hpivot : pivot ∉ g.inactive)
    (balance : ∀ lambda chi, helperClear23 pre index variant lambda chi →
      ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0)
    (lambda chi : Q4)
    (clear : helperClear23 pre index variant ((canonicalRep22 base words tower) lambda)
      ((canonicalRep22 base words tower) chi)) (ready : Ready21) :
    ∃ raw hs,
      helper23 pivot g layout (canonicalRep22 base words tower) pre index variant lambda chi = .ok raw ∧
      Semantic.applyPadding (padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready) raw = .ok hs ∧
      hs.length = 1024 ∧ Semantic.sum hs = Semantic.zero := by
  let rep := canonicalRep22 base words tower
  let raw := List.ofFn (fun k : Fin 1024 => rep.symm
    (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k)))
  have hh : helper23 pivot g layout rep pre index variant lambda chi = .ok raw := by
    unfold helper23
    rw [if_pos clear]
  obtain ⟨hl,hz⟩ := witness_helper_native pivot g layout rep
    (ComposeFinal52P.addLaw52 base words tower) pre index variant balance _ _ raw hh
  obtain ⟨hs,hp,hlen,hsum⟩ := padding23_preserves_sum pivot g base layout words tower hpivot ready raw hl
  exact ⟨raw,hs,hh,hp,hlen,hsum.trans hz⟩

/-- Fixed helper reachability uses the original statement's clear helper
balance and padding facts, without clearance of the original public tape. -/
theorem statement_fixed_helper {pivot : Fin 10 → Bool}
    (a : AspisData pivot F E) (epsChk : ℚ) (h : StatementHypotheses a epsChk)
    (pc : PC50) (lambda chi : Q4)
    (clear : helperClear23 a.pre a.index a.variant
      ((canonicalRep22 a.base a.words a.tower) lambda)
      ((canonicalRep22 a.base a.words a.tower) chi)) :
    FixedHelperReachable (withCoins50 a.s pc) lambda chi := by
  rw [h.instance_added]
  intro ready
  exact installed_fixed_helper pivot a.g a.base _ a.words a.tower a.pre a.index a.variant
    a.hfacts.pv_notin h.helper_balance_added lambda chi clear ready

end ManySpend.Cover
end
#print axioms ManySpend.Cover.consistent_helper_values
#print axioms ManySpend.Cover.selected_masks_prefix
#print axioms ManySpend.Cover.installed_fixed_helper

#print axioms ManySpend.Cover.statement_fixed_helper
