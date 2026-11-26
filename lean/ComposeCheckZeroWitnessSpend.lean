import ComposeCheckZeroWitness

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

section Supplier
variable {F E A B I : Type} [Field F] [Field E] [Fintype F] [AddCommGroup A] [AddCommGroup B]
    {m nq : Nat} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E (SemanticChallenges22 F) 10 m nq)
    (cov : Prop) (clear : I → Prop) (W : I → Columns F 10)
    (witness_added : witnessValid_added pivot g base layout words tower pre index variant terminal)

set_option hygiene false in
local notation "R" => canonicalRep22 base words tower
set_option hygiene false in
local notation "S" => instance23 pivot g base layout words tower R ext pre index variant terminal
  data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
set_option hygiene false in
local notation "V" => validSpend_added pivot base aSource bSource terminal bTyped issued cov clear W S R
  (boundaryValue23 g R) (fun z _ alpha => oracle23 g R terminal z (alpha.map R))

include witness_added in
theorem witness_raw_length : ∀ lambda chi raw, (S).helper lambda chi = .ok raw → raw.length = 1024 := by
  intro lambda chi raw hh
  exact (witness_helper_native pivot g layout R (ComposeFinal52P.addLaw52 base words tower)
    pre index variant witness_added.helper_balance_added lambda chi raw hh).1

include witness_added in
theorem witness_padding_length : ∀ (ready : Ready21) lambda chi raw,
    (S).helper lambda chi = .ok raw →
    ∃ hs, Semantic.applyPadding ((S).padding ready) raw = .ok hs ∧ hs.length = 1024 := by
  intro ready lambda chi raw hh
  obtain ⟨hs,hp,hl,_⟩ := padding_from_field_facts R (ComposeFinal52P.addLaw52 base words tower) _
    (witness_added.padding_support_added ready) (witness_added.padding_total_added ready) raw
    (helper_raw_length23 pivot g layout R pre index variant lambda chi raw hh)
  exact ⟨hs,hp,hl⟩

include witness_added in
theorem witness_helper_total : ∀ (ready : Ready21) lambda chi raw hs,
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
theorem witness_boundaries : ∀ (mat : Material4) (alpha : List Q4), alpha.length < 10 →
    let z := (S).arith4.columns (restrictMaterial21 mat)
    boundaryValue23 g R ((S).arith4.interpolate ((S).arith4.roundValues z alpha alpha.length)) =
      R (expectedRunning (liftArith421 (S).arith4) z mat.semantic alpha) := by
  intro mat alpha hlen
  exact native_boundary_exact pivot g base layout words tower R pre index variant terminal earlyGuard
    witness_added.nodes_distinct_added _ (witness_added.material_degree_added mat) mat.semantic
    (witness_added.material_cube_added mat) alpha hlen

include witness_added in
theorem witness_terminal_equality : ∀ (mat : Material4) (alpha : List Q4), alpha.length = 10 →
    let z := (S).arith4.columns (restrictMaterial21 mat)
    oracle23 g R terminal z (alpha.map R) = R (expectedRunning (liftArith421 (S).arith4) z mat.semantic alpha) := by
  intro mat alpha hlen
  exact native_terminal_exact pivot g base layout words tower R pre index variant terminal earlyGuard
    witness_added.nodes_distinct_added _ (witness_added.material_degree_added mat) mat.semantic
    (witness_added.material_cube_added mat) alpha hlen

/-- The sixth field is exactly the original named valid premise, with no new
witness or test equality assumption. -/
theorem witness_terminal_cube
    (valid : ComposeFinalW.validCov pivot base aSource bSource terminal bTyped issued cov clear W) :
    ∀ i, cov → clear i → specPassT pivot base aSource bSource (issued i) bTyped →
      ∀ a b, cube 10 (fun x => terminal
        ((traceClaims (EarlyRows.row25 (LateRowsPivot.extraCoefficients (issued i).order (issued i).first)
          (issued i).shift x (LateRowsPivot.sourceColumns pivot (issued i).inactive aSource bSource (W i) a b))).1)
        x (issued i).challenge) = 0 := valid

include witness_added in
/-- Derivation, not repackaging: all five test-related fields are consequences
of witness input sums, polynomial degree/cube facts and canonical interpolation.
The sixth field consumes the original composition premise `valid`. -/
theorem witnessValid_implies_validSpend
    (valid : ComposeFinalW.validCov pivot base aSource bSource terminal bTyped issued cov clear W) : V := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact witness_raw_length pivot g base layout words tower ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation witness_added
  · exact witness_padding_length pivot g base layout words tower ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation witness_added
  · exact witness_helper_total pivot g base layout words tower ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation witness_added
  · exact witness_boundaries pivot g base layout words tower ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation witness_added
  · exact witness_terminal_equality pivot g base layout words tower ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation witness_added
  · exact witness_terminal_cube (valid := valid)

#print axioms witness_raw_length
#print axioms witness_padding_length
#print axioms witness_helper_total
#print axioms witness_boundaries
#print axioms witness_terminal_equality
#print axioms witness_terminal_cube
#print axioms witnessValid_implies_validSpend
end Supplier
end PTOP.ComposeCheckZero
end
