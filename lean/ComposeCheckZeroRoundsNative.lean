import ComposeCheckZeroSuffix

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

section Rounds
variable {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (rep : _root_.Equiv Q4 F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (earlyGuard : List Q4 → Bool)
    (nodes_injective : Function.Injective g.nodes)
    (z : ArithmeticColumns23 F)
    (degree_added : ∀ alpha, Degree27 10 alpha (oracle23 g rep terminal z))

local notation "A" => liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)

theorem native_round_wire (alpha : List Q4) :
    (fun i => rep ((A).interpolate ((A).roundValues z alpha alpha.length) i)) =
      wireValues23 (canonicalEncode g.nodes (fun X => cube (9-alpha.length)
        (fun s => oracle23 g rep terminal z (alpha.map rep ++ X::s)))) := by
  change (fun i => rep (interpolate23 g rep (fun k => rep.symm _) i)) = _
  rw [interpolate_value23]
  simp only [rep.apply_symm_apply]
  rfl

include nodes_injective degree_added in
theorem native_round_exact (alpha : List Q4) (hlen : alpha.length < 10) (x : Q4) :
    rep ((A).evalPolynomial ((A).interpolate ((A).roundValues z alpha alpha.length)) x) =
      cube (9-alpha.length) (fun s => oracle23 g rep terminal z (alpha.map rep ++ rep x::s)) := by
  change rep (rep.symm (wireEval (valuesWire23 (fun i => rep ((A).interpolate
    ((A).roundValues z alpha alpha.length) i))) (rep x))) = _
  rw [rep.apply_symm_apply,native_round_wire,wire_roundtrip23]
  simpa only [List.length_map] using canonical_prefix_eval g.nodes nodes_injective
    (oracle23 g rep terminal z) degree_added (alpha.map rep) (by simpa using hlen) (rep x)

include nodes_injective degree_added in
theorem native_boundary_exact (sem : Semantic.Success)
    (initial_added : row14 g.w (LateRowsPivot.extraCoefficients g.order g.first) z.1 =
      cube 10 (oracle23 g rep terminal z))
    (alpha : List Q4) (hlen : alpha.length < 10) :
    boundaryValue23 g rep ((A).interpolate ((A).roundValues z alpha alpha.length)) =
      rep (expectedRunning A z sem alpha) := by
  have hi : rep ((A).initial z sem) = cube 10 (oracle23 g rep terminal z) :=
    (initial_value23 pivot g base layout words tower rep pre index variant terminal earlyGuard z sem).trans initial_added
  rw [expectedRunning_suffix A z sem rep (oracle23 g rep terminal z) hi
    (native_round_exact pivot g base layout words tower rep pre index variant terminal earlyGuard
      nodes_injective z degree_added) alpha (by omega)]
  unfold boundaryValue23
  simp only [native_round_wire,wire_roundtrip23]
  simpa only [List.length_map] using canonical_prefix_boundary g.nodes nodes_injective
    (oracle23 g rep terminal z) degree_added (alpha.map rep) (by simpa using hlen)

include nodes_injective degree_added in
theorem native_terminal_exact (sem : Semantic.Success)
    (initial_added : row14 g.w (LateRowsPivot.extraCoefficients g.order g.first) z.1 =
      cube 10 (oracle23 g rep terminal z))
    (alpha : List Q4) (hlen : alpha.length = 10) :
    oracle23 g rep terminal z (alpha.map rep) = rep (expectedRunning A z sem alpha) := by
  have hi : rep ((A).initial z sem) = cube 10 (oracle23 g rep terminal z) :=
    (initial_value23 pivot g base layout words tower rep pre index variant terminal earlyGuard z sem).trans initial_added
  rw [expectedRunning_suffix A z sem rep (oracle23 g rep terminal z) hi
    (native_round_exact pivot g base layout words tower rep pre index variant terminal earlyGuard
      nodes_injective z degree_added) alpha (by omega),hlen]
  simp only [Nat.sub_self,cube,List.append_nil]

#print axioms native_round_wire
#print axioms native_round_exact
#print axioms native_boundary_exact
#print axioms native_terminal_exact
end Rounds
end PTOP.ComposeCheckZero
end
