import SatEpsAttempt
import ComposeCheckZeroInstance
import ComposeCheckZeroMassBridge
import ComposeCheckZeroWitnessSpend

/-! Self-check bound, step 2c. The witness interface with `material_cube`
required only at clear materials, and the zero mass of the checked cut derived
from it. Pole attempts end at `.refused .helperPole`, charged separately by
stop_bound45; they never reach a boundary or terminal check. -/
noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open ComposeWidths35P ComposeFactor38P ComposeStop45P ComposeTerminal31P PrivacyGame
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- witnessValid_added with `material_cube_added` restricted to clear materials
(helperClear23 at the material's own lambda and chi). The other five fields are
those of witnessValid_added, unchanged. -/
structure witnessValidClear_added
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F) : Prop where
  nodes_distinct_added : Function.Injective g.nodes
  helper_balance_added : ∀ lambda chi, helperClear23 pre index variant lambda chi →
    ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0
  material_degree_added : ∀ (mat : Material4) alpha,
    Degree27 10 alpha (oracle23 g (canonicalRep22 base words tower) terminal
      (arithmeticColumns23 pivot g base layout words tower (canonicalRep22 base words tower)
        pre index variant (restrictMaterial21 mat)))
  material_cube_clear_added : ∀ mat : Material4,
    let z := arithmeticColumns23 pivot g base layout words tower (canonicalRep22 base words tower)
      pre index variant (restrictMaterial21 mat)
    helperClear23 pre index variant (canonicalRep22 base words tower z.2.lambda)
      (canonicalRep22 base words tower z.2.chi) →
    row14 g.w (LateRowsPivot.extraCoefficients g.order g.first) z.1 =
      cube 10 (oracle23 g (canonicalRep22 base words tower) terminal z)
  padding_support_added : ∀ (ready : Ready21) i,
    (padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).active i = true →
    canonicalRep22 base words tower
      ((padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).values i) = 0
  padding_total_added : ∀ ready : Ready21,
    (∑ i, canonicalRep22 base words tower
      ((padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).values i)) = 0

section Supplier
variable {F E : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (witness_added : witnessValidClear_added pivot g base layout words tower pre index variant terminal)

set_option hygiene false in
local notation "R" => canonicalRep22 base words tower
set_option hygiene false in
local notation "S" => instance23 pivot g base layout words tower R ext pre index variant terminal
  data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation

theorem helper23_ok_clear (lambda chi : Q4) (raw : List Q4)
    (success : helper23 pivot g layout R pre index variant lambda chi = .ok raw) :
    helperClear23 pre index variant (R lambda) (R chi) := by
  exact helperClear23_true pre index variant _ _

include witness_added in
theorem eps_padding_length : ∀ (ready : Ready21) lambda chi raw,
    (S).helper lambda chi = .ok raw →
    ∃ hs, Semantic.applyPadding ((S).padding ready) raw = .ok hs ∧ hs.length = 1024 := by
  intro ready lambda chi raw hh
  obtain ⟨hs,hp,hl,_⟩ := padding_from_field_facts R (ComposeFinal52P.addLaw52 base words tower) _
    (witness_added.padding_support_added ready) (witness_added.padding_total_added ready) raw
    (helper_raw_length23 pivot g layout R pre index variant lambda chi raw hh)
  exact ⟨hs,hp,hl⟩

include witness_added in
theorem eps_helper_total : ∀ (ready : Ready21) lambda chi raw hs,
    (S).helper lambda chi = .ok raw →
    Semantic.applyPadding ((S).padding ready) raw = .ok hs → Semantic.sum hs = Semantic.zero := by
  intro ready lambda chi raw hs hh hp
  obtain ⟨hl,hz⟩ := witness_helper_native pivot g layout R (ComposeFinal52P.addLaw52 base words tower)
    pre index variant witness_added.helper_balance_added lambda chi raw hh
  obtain ⟨hs',hp',_,hsum⟩ := padding_from_field_facts R (ComposeFinal52P.addLaw52 base words tower) _
    (witness_added.padding_support_added ready) (witness_added.padding_total_added ready) raw hl
  have he : hs' = hs := Except.ok.inj (hp'.symm.trans hp)
  exact he ▸ hsum.trans hz

include witness_added in
theorem eps_boundaries : ∀ (mat : Material4) (alpha : List Q4),
    (∃ raw, (S).helper mat.semantic.lambda mat.semantic.chi = .ok raw) → alpha.length < 10 →
    let z := (S).arith4.columns (restrictMaterial21 mat)
    boundaryValue23 g R ((S).arith4.interpolate ((S).arith4.roundValues z alpha alpha.length)) =
      R (expectedRunning (liftArith421 (S).arith4) z mat.semantic alpha) := by
  intro mat alpha hc hlen
  obtain ⟨raw,hraw⟩ := hc
  exact native_boundary_exact pivot g base layout words tower R pre index variant terminal earlyGuard
    witness_added.nodes_distinct_added _ (witness_added.material_degree_added mat) mat.semantic
    (witness_added.material_cube_clear_added mat
      (helper23_ok_clear pivot g base layout words tower pre index variant _ _ raw hraw)) alpha hlen

include witness_added in
theorem eps_terminal_equality : ∀ (mat : Material4) (alpha : List Q4),
    (∃ raw, (S).helper mat.semantic.lambda mat.semantic.chi = .ok raw) → alpha.length = 10 →
    let z := (S).arith4.columns (restrictMaterial21 mat)
    oracle23 g R terminal z (alpha.map R) = R (expectedRunning (liftArith421 (S).arith4) z mat.semantic alpha) := by
  intro mat alpha hc hlen
  obtain ⟨raw,hraw⟩ := hc
  exact native_terminal_exact pivot g base layout words tower R pre index variant terminal earlyGuard
    witness_added.nodes_distinct_added _ (witness_added.material_degree_added mat) mat.semantic
    (witness_added.material_cube_clear_added mat
      (helper23_ok_clear pivot g base layout words tower pre index variant _ _ raw hraw)) alpha hlen

include witness_added in
theorem attempt_no_checked23_clear
    (total_added : allocation_total_added allocateWeights allocateEvaluation)
    (H : Hash) (k : Nat) (store : Store)
    (tag : Terminal21) (checked : arithmeticClass31 tag) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal tag := by
  apply attempt_no_checked_of_arithmetic_clear S rfl
  · exact helper_public_impossible23 pivot g layout R pre index variant
  · intro ready lambda chi raw hh
    obtain ⟨hs,hp,hl⟩ := eps_padding_length pivot g base layout words tower ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation witness_added ready lambda chi raw hh
    exact ⟨hs,hp,hl,eps_helper_total pivot g base layout words tower ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation witness_added _ _ _ _ _ hh hp⟩
  · intro mat alpha hc hl
    have bi : ∀ v q, (S).arith4.boundaryOk v q = decide (boundaryValue23 g R v = R q) := fun _ _ => rfl
    dsimp only [liftArith421]
    rw [bi]
    exact decide_eq_true (eps_boundaries pivot g base layout words tower ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation witness_added mat alpha hc hl)
  · intro mat alpha hc hl
    have ti : ∀ z sem alpha q, (liftArith421 (S).arith4).terminalOk z sem alpha q =
        decide (oracle23 g R terminal z (alpha.map R) = R q) := fun _ _ _ _ => rfl
    dsimp only
    rw [ti]
    exact decide_eq_true (eps_terminal_equality pivot g base layout words tower ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation witness_added mat alpha hc hl)
  · intro mat kappa
    simp only [instance23,arithmetic523,total_added.1 mat kappa,ite_true,ne_eq,reduceCtorEq,not_false_eq_true]
  · intro q
    simp only [instance23,arithmetic523,total_added.2 q,ite_true,ne_eq,reduceCtorEq,not_false_eq_true]
  · exact checked

include witness_added in
/-- The checked-cut mass is exactly zero for every sigma and attempt index,
under the clear-restricted witness interface. -/
theorem checked_cut_mass_zero_clear
    (total_added : allocation_total_added allocateWeights allocateEvaluation)
    (store : Store) (sigma : ↥(sourceShared35 S store) → State) (j : Nat) :
    mass (uniform : Slice38 S store → ℚ) (CheckedCut45 S store sigma j) = 0 := by
  apply checked_cut_mass_zero_of_attempts S store sigma
  exact attempt_no_checked23_clear pivot g base layout words tower ext pre index variant terminal
    data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
    allocateWeights allocateEvaluation witness_added total_added

#print axioms attempt_no_checked23_clear
#print axioms checked_cut_mass_zero_clear
end Supplier

/-- Unconditional witness validity under the muted copy residual and total LogUp helper:
`helper_balance_total_added` and `material_cube_total_added` hold for ALL challenges/materials
without any `helperClear23` guard. -/
structure witnessValidTotal_added
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F) : Prop where
  nodes_distinct_added : Function.Injective g.nodes
  helper_balance_total_added : ∀ lambda chi,
    ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0
  material_degree_added : ∀ (mat : Material4) alpha,
    Degree27 10 alpha (oracle23 g (canonicalRep22 base words tower) terminal
      (arithmeticColumns23 pivot g base layout words tower (canonicalRep22 base words tower)
        pre index variant (restrictMaterial21 mat)))
  material_cube_total_added : ∀ mat : Material4,
    let z := arithmeticColumns23 pivot g base layout words tower (canonicalRep22 base words tower)
      pre index variant (restrictMaterial21 mat)
    row14 g.w (LateRowsPivot.extraCoefficients g.order g.first) z.1 =
      cube 10 (oracle23 g (canonicalRep22 base words tower) terminal z)
  padding_support_added : ∀ (ready : Ready21) i,
    (padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).active i = true →
    canonicalRep22 base words tower
      ((padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).values i) = 0
  padding_total_added : ∀ ready : Ready21,
    (∑ i, canonicalRep22 base words tower
      ((padding23 pivot g base layout words tower (canonicalRep22 base words tower) ready).values i)) = 0

section SupplierTotal
variable {F E : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (witness_added : witnessValidTotal_added pivot g base layout words tower pre index variant terminal)

set_option hygiene false in
local notation "R" => canonicalRep22 base words tower
set_option hygiene false in
local notation "S" => instance23 pivot g base layout words tower R ext pre index variant terminal
  data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation

include witness_added in
theorem eps_padding_length_total : ∀ (ready : Ready21) lambda chi raw,
    raw = List.ofFn (fun k => (R).symm
      (TraceValidityP.helperR pre index variant (R lambda) (R chi) (layout.phys k))) →
    ∃ hs, Semantic.applyPadding ((S).padding ready) raw = .ok hs ∧ hs.length = 1024 := by
  intro ready lambda chi raw hraw
  have hlen : raw.length = 1024 := by rw [hraw]; exact List.length_ofFn
  obtain ⟨hs, hp, hl, _⟩ := padding_from_field_facts R (ComposeFinal52P.addLaw52 base words tower) _
    (witness_added.padding_support_added ready) (witness_added.padding_total_added ready) raw hlen
  exact ⟨hs, hp, hl⟩

include witness_added in
theorem eps_helper_total_total : ∀ (ready : Ready21) lambda chi raw hs,
    raw = List.ofFn (fun k => (R).symm
      (TraceValidityP.helperR pre index variant (R lambda) (R chi) (layout.phys k))) →
    Semantic.applyPadding ((S).padding ready) raw = .ok hs → Semantic.sum hs = Semantic.zero := by
  intro ready lambda chi raw hs hraw hp
  have hl : raw.length = 1024 := by rw [hraw]; exact List.length_ofFn
  have hz : Semantic.sum raw = Semantic.zero := by
    apply (R).injective
    rw [hraw, helper_raw_sum R (ComposeFinal52P.addLaw52 base words tower),
      witness_added.helper_balance_total_added _ _,
      rep_zero_of_add R (ComposeFinal52P.addLaw52 base words tower)]
  obtain ⟨hs', hp', _, hsum⟩ := padding_from_field_facts R (ComposeFinal52P.addLaw52 base words tower) _
    (witness_added.padding_support_added ready) (witness_added.padding_total_added ready) raw hl
  have he : hs' = hs := Except.ok.inj (hp'.symm.trans hp)
  exact he ▸ hsum.trans hz

include witness_added in
theorem eps_boundaries_total : ∀ (mat : Material4) (alpha : List Q4),
    alpha.length < 10 →
    let z := (S).arith4.columns (restrictMaterial21 mat)
    boundaryValue23 g R ((S).arith4.interpolate ((S).arith4.roundValues z alpha alpha.length)) =
      R (expectedRunning (liftArith421 (S).arith4) z mat.semantic alpha) := by
  intro mat alpha hlen
  exact native_boundary_exact pivot g base layout words tower R pre index variant terminal earlyGuard
    witness_added.nodes_distinct_added _ (witness_added.material_degree_added mat) mat.semantic
    (witness_added.material_cube_total_added mat) alpha hlen

include witness_added in
theorem eps_terminal_equality_total : ∀ (mat : Material4) (alpha : List Q4),
    alpha.length = 10 →
    let z := (S).arith4.columns (restrictMaterial21 mat)
    oracle23 g R terminal z (alpha.map R) = R (expectedRunning (liftArith421 (S).arith4) z mat.semantic alpha) := by
  intro mat alpha hlen
  exact native_terminal_exact pivot g base layout words tower R pre index variant terminal earlyGuard
    witness_added.nodes_distinct_added _ (witness_added.material_degree_added mat) mat.semantic
    (witness_added.material_cube_total_added mat) alpha hlen

#print axioms eps_padding_length_total
#print axioms eps_helper_total_total
#print axioms eps_boundaries_total
#print axioms eps_terminal_equality_total
end SupplierTotal
end PTOP.ComposeCheckZero
end
