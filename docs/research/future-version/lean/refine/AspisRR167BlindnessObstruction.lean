import AspisRR166SaltHit
import AspisRR123SeedGuessBound

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round167
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- A genuine Merkle parent, with an unopened left child and fixed right child.
The root is published before the suffix tests one fixed parent input. -/
def parentTest (label guess : State) : Program Bytes State Bool :=
  .ask (Repaired.Fixed.nodeAddress label 0) fun root =>
    .ask (Repaired.Fixed.nodeAddress guess 0) fun answer => .done (decide (root = answer))

theorem parent_address_injective :
    Function.Injective (fun label : State => Repaired.Fixed.nodeAddress label 0) := by
  intro a b eq
  apply ReadScope.bytes_injective
  have take := congrArg (fun input : Bytes => (input.drop 1).take 32) eq
  simpa only [Repaired.Fixed.nodeAddress,List.append_assoc,List.drop_left,
    List.length_singleton,List.drop_zero,List.take_append,bytes_length,
    Nat.sub_self,List.take_zero,List.append_nil,List.take_length] using take

/-- The one suffix read cannot be a leaf read or a salt-derivation read.
It nevertheless depends on the unpublished child via the retained parent. -/
theorem parent_not_leaf_or_derivation (guess : State)
    (salt : Fin Round163.N → State) (i : Fin Round163.N) :
    Repaired.Fixed.nodeAddress guess 0 ≠ Round166.leafAddress salt i ∧
    Repaired.Fixed.nodeAddress guess 0 ≠ Round163.address i := by
  have length : (Repaired.Fixed.nodeAddress guess 0).length = 65 := by
    simp only [Repaired.Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length]
  constructor <;> intro eq <;> have lengths := congrArg List.length eq
  · rw [length,Round166.leafAddress_length] at lengths; omega
  · rw [length,Round166.derivation_length] at lengths; omega

/-- Cached-parent consistency is certain for a correct guess. -/
theorem parent_test_same (label : State) :
    lazyMean (parentTest label label) emptyTable
      (fun r => if r.2 then (1:ℚ) else 0) = 1 := by
  simp only [parentTest,lazyMean,emptyTable,put,ite_true,decide_true,mean_const]

/-- An incorrect guess tests two distinct oracle cells. The exact difference
is present even though no suffix leaf or derivation query is made. -/
theorem parent_test_different (label guess : State) (ne : guess ≠ label) :
    lazyMean (parentTest label guess) emptyTable
      (fun r => if r.2 then (1:ℚ) else 0) = 1 / (Fintype.card State : ℚ) := by
  have addresses : Repaired.Fixed.nodeAddress guess 0 ≠ Repaired.Fixed.nodeAddress label 0 :=
    fun eq => ne (parent_address_injective eq)
  simp only [parentTest,lazyMean,emptyTable,put,if_neg addresses]
  have each (root : State) :
      mean (fun answer : State => if decide (root = answer) then (1:ℚ) else 0) =
        1 / (Fintype.card State : ℚ) := by
    simp [mean,eq_comm]
  simp only [each,mean_const]

/-- A parent query itself supplies the guessed child at offset one. This is
why a corrected first-bad condition includes label windows. -/
theorem parent_supplies_guess (guess : State) :
    Round56.SuppliedLabel (Repaired.Fixed.nodeAddress guess 0) guess := by
  refine ⟨1,?_,?_⟩
  · simp only [Repaired.Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length]
    omega
  · simp only [Repaired.Fixed.nodeAddress,List.append_assoc,List.drop_left,
      List.length_singleton,List.drop_zero,List.take_append,bytes_length,
      Nat.sub_self,List.take_zero,List.append_nil,List.take_length]

/-- Exact statistical counterexample to leaf-or-derivation-only blindness.
The honest publication is just a hashed parent; neither child is opened. -/
theorem parent_blindness_counterexample :
    lazyMean (parentTest 0 0) emptyTable (fun r => if r.2 then (1:ℚ) else 0) = 1 ∧
    lazyMean (parentTest (fun _ => 1) 0) emptyTable
      (fun r => if r.2 then (1:ℚ) else 0) = 1 / (256^32 : ℚ) ∧
    (1 / (256^32 : ℚ)) < 1 := by
  refine ⟨parent_test_same 0,?_,by norm_num⟩
  rw [parent_test_different]
  · simp only [AspisV8R19.UniformStateFirstHit.state_card,Nat.cast_pow,Nat.cast_ofNat]
  · intro eq
    have atZero := congrFun eq 0
    norm_num at atZero

/-- The fixed derivation map used in round163 cannot support a universal
one-query N/|State| charge. This is an END event, with arbitrary continuation. -/
theorem fixed_satisfier_derivation_not_guessing (n : Nat)
    (sample : Nat → Fin n → Program Bytes State AspisRR.Public)
    (code : Fin n → AspisRR.Public → AspisRR.Operational.History →
      Program Bytes State (AspisRR.Operational.JointCall PVSim.Round23.Provenance.SRun))
    (nc pc : Nat → Fin n) (adv : AspisRR.Adversary) (D : LiteralByteProtocol.Decoder) :
    let T := AspisRR.VisitTrace.experiment D AspisR33.dV_aspisR33
      (AspisRR.VisitTrace.game sample code nc pc
        (.hash (Round163.address 0) (fun _ => adv))
        0 [] [] 0 ⟨emptyTable,[],[]⟩)
    Round154.mass T (Round166.firstDerivationHit (Round163.address 0)) = 1 ∧
    ¬ Round154.mass T (Round166.firstDerivationHit (Round163.address 0)) ≤
      (Round163.N : ℚ) / (256^32 : ℚ) := by
  intro T
  have hit := Round166.fixed_derivation_hit_mass n sample code nc pc adv D (Round163.address 0)
  change Round154.mass T _ = 1 at hit
  refine ⟨hit,?_⟩
  rw [hit]
  norm_num [Round163.N]

#print axioms parent_address_injective
#print axioms parent_not_leaf_or_derivation
#print axioms parent_test_same
#print axioms parent_test_different
#print axioms parent_supplies_guess
#print axioms parent_blindness_counterexample
#print axioms fixed_satisfier_derivation_not_guessing
end AspisRR.Round167
end
