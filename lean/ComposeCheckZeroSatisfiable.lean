import ComposeCheckZeroPadNative
import ComposeCheckZeroRoundsNative

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

theorem offCube_initial {F : Type} [Field F] {Ch : Type}
    (w : Fin 29 → List F → F) (dc : Column F 10 →ₗ[F] Vec F 56)
    (shift : Fin 2 → List F → List F) (ch : Ch) (eta : F) (C : Columns F 10) :
    row14 w dc C = cube 10 (oracle w dc shift offCubeTerminal ch eta C) := by
  have he : oracle w dc shift offCubeTerminal ch eta C = fun x =>
      (mask w C x + extraL dc (x.getD 8 0) (x.getD 9 0) (C 28)) +
      eta * offCubeTerminal ((traceClaims (row25 dc shift x C)).1) x ch := by
    funext x
    unfold oracle
    ring
  rw [he,cube_add,cube_mul,offCubeTerminal_cube 9,mul_zero,add_zero]
  rfl

section Supplier
variable {F E A B I : Type} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    {m nq : Nat} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (index : Nat) (variant : R0P.Variant)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E (SemanticChallenges22 F) 10 m nq)
    (cov : Prop) (clear : I → Prop) (W : I → Columns F 10)
    (hpivot : pivot ∉ g.inactive) (nodes_injective : Function.Injective g.nodes)
    (weight_zero_added : ∀ l x, g.w l x = 0)

set_option hygiene false in
local notation "R" => canonicalRep22 base words tower
set_option hygiene false in
local notation "S" => instance23 pivot g base layout words tower R ext balancedCopyPre index variant offCubeTerminal
  data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation

include hpivot nodes_injective weight_zero_added in
/-- A full nonzero-terminal model spend supplier, for arbitrary material and
arbitrary issued-public families. Zero public weights are explicit here;
the existing finite-field fixture supplies them definitionally. -/
theorem validSpend_offCube_balanced :
    validSpend_added pivot base aSource bSource offCubeTerminal bTyped issued cov clear W S R
      (boundaryValue23 g R) (fun z _ alpha => oracle23 g R offCubeTerminal z (alpha.map R)) := by
  have hd (z : ArithmeticColumns23 F) (alpha : Fin 10 → F) :
      Degree27 10 alpha (oracle23 g R offCubeTerminal z) :=
    degree_offCubeTerminal 10 alpha g.w weight_zero_added _ _ _ _ z.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro lambda chi raw hh
    exact (balancedCopyPre_native_helper_zero pivot g base layout words tower index variant lambda chi raw hh).1
  · intro ready lambda chi raw hh
    obtain ⟨hs,hp,hl,hz⟩ := balancedCopyPre_padded_helper_zero pivot g base layout words tower hpivot ready
      index variant lambda chi raw hh
    exact ⟨hs,hp,hl⟩
  · intro ready lambda chi raw hs hh hp
    obtain ⟨hs',hp',hl,hz⟩ := balancedCopyPre_padded_helper_zero pivot g base layout words tower hpivot ready
      index variant lambda chi raw hh
    have he : hs' = hs := Except.ok.inj (hp'.symm.trans hp)
    exact he ▸ hz
  · intro mat alpha hlen
    exact native_boundary_exact pivot g base layout words tower R balancedCopyPre index variant offCubeTerminal
      earlyGuard nodes_injective _ (hd _) mat.semantic (offCube_initial _ _ _ _ _ _) alpha hlen
  · intro mat alpha hlen
    exact native_terminal_exact pivot g base layout words tower R balancedCopyPre index variant offCubeTerminal
      earlyGuard nodes_injective _ (hd _) mat.semantic (offCube_initial _ _ _ _ _ _) alpha hlen
  · exact validCov_offCubeTerminal pivot base aSource bSource bTyped issued cov clear W

#print axioms offCube_initial
#print axioms validSpend_offCube_balanced
end Supplier
end PTOP.ComposeCheckZero
end
