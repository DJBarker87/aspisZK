import ComposeCheckZeroFinding
import ComposeCheckZeroBalancedPre
import ComposeCheckZeroCore
import FieldInstance54e

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open EarlyRows TypedSpecPivot
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F : Type} [Field F]

theorem words_nat_nonzero (base : Subfield F)
    (words : ComposeArithmetic18P.CanonicalWords18 base) (n : Nat)
    (hn : n < 2147483647) (hz : n ≠ 0) : (n : F) ≠ 0 := by
  intro he
  have h0 : ((words.decode ⟨0,by decide⟩ : base) : F) = 0 := by simpa using words.value ⟨0,by decide⟩
  have heq : words.decode ⟨n,hn⟩ = words.decode ⟨0,by decide⟩ :=
    Subtype.ext ((words.value ⟨n,hn⟩).trans (he.trans h0.symm))
  have hval := congrArg Fin.val (words.decode.injective heq)
  exact hz hval

theorem balancedCopyPre_nonzero (base : Subfield F)
    (words : ComposeArithmetic18P.CanonicalWords18 base) :
    (balancedCopyPre : Columns F 10) ≠ 0 := by
  intro he
  have hv := congrArg (fun C : Columns F 10 => C 15 (TraceModelP.physicalRow 64)) he
  have hr : offsetRow 64 = true := by decide
  have hz : (1051521018 : F) ≠ 0 := words_nat_nonzero base words _ (by decide) (by decide)
  have hv' : -(1051521018 : F) = 0 := by
    simpa [balancedCopyPre,TraceReadGeometryP.row_physical,hr] using hv
  exact hz (neg_eq_zero.mp hv')

/-- Nonzero on genuine ten-coordinate claims, zero on every Boolean input. -/
def offCubeTerminal {Ch : Type} (_ : Fin 3 → Fin 17 → F) (x : List F) (_ : Ch) : F :=
  x.getD 0 0 - (x.getD 0 0)^2

theorem offCubeTerminal_cube {Ch : Type} (n : Nat)
    (U : List F → Fin 3 → Fin 17 → F) (ch : Ch) :
    cube (n+1) (fun x => offCubeTerminal (U x) x ch) = 0 := by
  simp only [cube,offCubeTerminal,List.getD_cons_zero,zero_pow (by decide : 2 ≠ 0),
    zero_sub,neg_zero,one_pow,sub_self]
  simp only [FieldInstance54e.cube_zero,add_zero]

theorem offCubeTerminal_nonzero {Ch : Type} (U : Fin 3 → Fin 17 → F) (ch : Ch)
    (base : Subfield F) (words : ComposeArithmetic18P.CanonicalWords18 base) :
    offCubeTerminal U (List.replicate 10 2) ch ≠ 0 := by
  change (2 : F) - 2^2 ≠ 0
  have he : (2 : F) - 2^2 = -2 := by ring
  rw [he]
  exact neg_ne_zero.mpr (words_nat_nonzero base words 2 (by decide) (by decide))

theorem validCov_offCubeTerminal
    {E A B Ch I : Type} [Field E] [AddCommGroup A] [AddCommGroup B]
    {m nq : Nat} (pivot : Fin 10 → Bool) (base : Subfield F)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E Ch 10 m nq)
    (cov : Prop) (clear : I → Prop) (W : I → Columns F 10) :
    ComposeFinalW.validCov pivot base aSource bSource offCubeTerminal
      bTyped issued cov clear W := by
  intro i hc hi hp a b
  exact offCubeTerminal_cube 9 _ _

theorem degree_offCubeTerminal {Ch : Type} (n : Nat) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (hw : ∀ l x, w l x = 0)
    (dc : Column F n →ₗ[F] ProtocolRecords.Vec F 56) (shift : Fin 2 → List F → List F)
    (ch : Ch) (eta : F) (C : Columns F n) :
    Degree27 n alpha (oracle w dc shift offCubeTerminal ch eta C) := by
  have ht : Degree27 n alpha (fun x : List F => x.getD 0 0 - (x.getD 0 0)^2) := by
    simpa only [pow_one,neg_one_mul,sub_eq_add_neg] using
      FieldInstance54e.deg_add n alpha _ _
        (FieldInstance54e.deg_pow n alpha 0 1 (by decide))
        (FieldInstance54e.deg_smul n alpha (-1) _
          (FieldInstance54e.deg_pow n alpha 0 2 (by decide)))
  have he : oracle w dc shift offCubeTerminal ch eta C =
      (fun x => eta * (x.getD 0 0 - (x.getD 0 0)^2) +
        extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0) (C 28)) := by
    funext x
    simp only [oracle,mask,hw,zero_mul,Finset.sum_const_zero,zero_add,offCubeTerminal]
  rw [he]
  exact FieldInstance54e.deg_add n alpha _ _ (FieldInstance54e.deg_smul n alpha eta _ ht)
    (FieldInstance54e.deg_extraL alpha dc (C 28) (n-2) (n-1))

/-- Native helper counterexample with a terminal nonzero on actual
length-ten row25 trace-claim arguments. No whole sampled tape is asserted. -/
theorem exists_nondegenerate_validCov_unbalanced
    {E A B I : Type} [Field E] [Fintype F] [AddCommGroup A] [AddCommGroup B]
    {m nq : Nat} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 pivot g
      (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : ComposeArithmetic18P.CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (index : Nat) (variant : R0P.Variant)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E (ComposeArithmetic22P.SemanticChallenges22 F) 10 m nq)
    (cov : Prop) (clear : I → Prop) :
    let rep := ComposeArithmetic22P.canonicalRep22 base words tower
    ∃ pre : Columns F 10, pre ∈ typedColumns base ∧
      ComposeFinalW.validCov pivot base aSource bSource offCubeTerminal bTyped issued cov clear (fun _ => pre) ∧
      (∀ (U : Fin 3 → Fin 17 → F) (ch : ComposeArithmetic22P.SemanticChallenges22 F), offCubeTerminal U (List.replicate 10 2) ch ≠ 0) ∧
      ∃ chi : F, ComposeArithmetic23P.helperClear23 pre index variant 1 chi ∧
      ∃ raw : List PVSim.Causal.Q4,
        ComposeArithmetic23P.helper23 pivot g layout rep pre index variant (rep.symm 1) (rep.symm chi) = .ok raw ∧
        raw.length = 1024 ∧ PVSim.Semantic.sum raw ≠ PVSim.Semantic.zero := by
  intro rep
  obtain ⟨pre,typed,chi,hc,raw,hh,hl,hz⟩ :=
    exists_helper23_clear_nonzero pivot g base layout words tower index variant
  exact ⟨pre,typed,validCov_offCubeTerminal pivot base aSource bSource bTyped issued cov clear (fun _ => pre),
    (fun U ch => offCubeTerminal_nonzero U ch base words),chi,hc,raw,hh,hl,hz⟩

#print axioms exists_nondegenerate_validCov_unbalanced
#print axioms words_nat_nonzero
#print axioms balancedCopyPre_nonzero
#print axioms degree_offCubeTerminal
#print axioms offCubeTerminal_cube
#print axioms offCubeTerminal_nonzero
#print axioms validCov_offCubeTerminal
end PTOP.ComposeCheckZero
end
