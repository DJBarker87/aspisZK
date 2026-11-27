import I3DigestModel
import I3ArrayIndexPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem digest_target_pair (platform : I1.PlatformWord64)
    (expected : Array aspis_core.field.M31 8#usize) (ce : ∀ q ∈ expected.val, CanonM31 q)
    (lane : Usize) (hl : lane.val < 8) (tweak : Bool) (target target1 : aspis_core.field.M31)
    (it1 it2 : core.ops.range.Range Usize) (ht : Array.index_usize expected lane=ok target)
    (success : (if tweak then do
        let m ← if Usize.wrapping_add lane 1#usize=aspis_statement.poseidon2.DIGEST_ELEMS then
          aspis_core.field.M31.add target aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK else ok target
        ok (it1,m)
      else ok (it1,target))=ok (it2,target1)) :
    it2=it1 ∧ CanonM31 target1 ∧ baseToQ (absM31 target1)=digestExpectedField expected tweak lane.val := by
  have ct := I1.array_index_preserves CanonM31 expected ce lane target ht
  have et := I2.index_read expected lane target ht
  have et1 : (Usize.wrapping_add lane 1#usize).val=lane.val+1 := by
    simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform lane 1#usize (by simp; omega)
  have heq : (Usize.wrapping_add lane 1#usize=aspis_statement.poseidon2.DIGEST_ELEMS) ↔ lane.val+1=8 := by
    constructor
    · intro h; have hval := congrArg UScalar.val h; simpa only [et1,aspis_statement.poseidon2.DIGEST_ELEMS,show (8#usize).val=8 from rfl] using hval
    · intro h; apply UScalar.eq_of_val_eq; simpa only [et1,aspis_statement.poseidon2.DIGEST_ELEMS,show (8#usize).val=8 from rfl] using h
  have ctw : CanonM31 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK := by
    norm_num [CanonM31,aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK]
  cases tweak with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at success
    have he := Result.ok_injective success
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp only at h1 h2
    refine ⟨h1.symm,by rw [←h2]; exact ct,?_⟩
    rw [←h2,et]
    simp [digestExpectedField]
  | true =>
    simp only [if_pos (show true=true from rfl)] at success
    by_cases hend : lane.val+1=8
    · simp only [heq.mpr hend,ite_true] at success
      obtain ⟨m,hm,success⟩ := I1.bind_returns _ _ _ success
      have he := Result.ok_injective success
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp only at h1 h2
      obtain ⟨cm,em⟩ := returned_total (m31_add_refines target _ ct ctw) hm
      refine ⟨h1.symm,by rw [←h2]; exact cm,?_⟩
      rw [←h2,em,et]
      simp [digestExpectedField,hend]
    · have hn : Usize.wrapping_add lane 1#usize ≠ aspis_statement.poseidon2.DIGEST_ELEMS := by intro he; exact hend (heq.mp he)
      simp only [hn,ite_false,bind_tc_eq,bind_ok] at success
      have he := Result.ok_injective success
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp only at h1 h2
      refine ⟨h1.symm,by rw [←h2]; exact ct,?_⟩
      rw [←h2,et]
      simp [digestExpectedField,hend]

#print axioms digest_target_pair
end I3
