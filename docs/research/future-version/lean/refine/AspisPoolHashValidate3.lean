import AspisPoolHashTreeBits3
import AspisPoolHashFirstAppend3

/-! Validation follows the symbolic frontier shape. The root comparison is
separate from the twenty-level frontier loop. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

 theorem validate_shape_body3 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12)
    (shape : FrontierShape12 n frontier empty) (level : Usize) (bound : level.val < 20) :
    IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body n frontier empty true level =
      .ok (.cont (true,Usize.wrapping_add level (1#usize))) := by
  have ib : level.val < frontier.val.length := by simpa using bound
  have eb : level.val < empty.val.length := by simp; omega
  obtain ⟨_,fi,rfl⟩ := spec_result (Array.index_usize_spec frontier level (by simpa using ib))
  obtain ⟨_,ei,rfl⟩ := spec_result (Array.index_usize_spec empty level (by simpa using eb))
  let bit := U64.wrapping_shr n (UScalar.cast .U32 level) &&& (1#u64)
  have bv : bit.val = (n.val / 2^level.val)%2 := tree_bit3 n level bound
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  simp only [ite_true,show level < 20#usize from by scalar_tac,lift,bind_ok]
  by_cases zero : bit = 0#u64
  · have zval : (n.val / 2^level.val)%2 = 0 := by rw [←bv,zero]; rfl
    have same := shape ⟨level.val,bound⟩ zval
    have same' : frontier.val[level.val] = empty.val[level.val] := by
      simpa only [List.getElem?_eq_getElem ib,List.getElem?_eq_getElem eb,Option.some.injEq] using same
    simp only [←show bit = U64.wrapping_shr n (UScalar.cast .U32 level) &&& (1#u64) from rfl,
      zero,bne_self_eq_false,Bool.false_eq_true,ite_false,fi,ei,bind_ok,field_array_eq3]
    simp only [same',decide_true,bind_ok]
  · have neq : (bit != 0#u64) = true := by simp [zero]
    simp only [←show bit = U64.wrapping_shr n (UScalar.cast .U32 level) &&& (1#u64) from rfl,
      neq,ite_true,bind_ok]

 theorem validate_shape3 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12)
    (shape : FrontierShape12 n frontier empty) :
    IncrementalMerkleTreeV1.validate_with_empty_roots_loop n frontier empty true (0#usize) = .ok true := by
  have hs : IncrementalMerkleTreeV1.validate_with_empty_roots_loop n frontier empty true (0#usize)
      ⦃ fun b => b = true ⦄ := by
    unfold IncrementalMerkleTreeV1.validate_with_empty_roots_loop
    apply loop.spec_decr_nat (fun s : Bool × Usize => 20-s.2.val)
      (fun s => s.1 = true ∧ s.2.val ≤ 20) (fun b => b = true)
    · rintro ⟨canonical,level⟩ ⟨rfl,bound⟩
      dsimp only at bound ⊢
      by_cases lt : level.val < 20
      · rw [validate_shape_body3 n frontier empty shape level lt,spec_ok]
        have next : (Usize.wrapping_add level (1#usize)).val = level.val+1 := by
          rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt]
          · scalar_tac
          · have := (20#usize).hSize; scalar_tac
        simp only [next]
        exact ⟨⟨trivial,by omega⟩,by omega⟩
      · unfold IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body
          aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
        simp only [ite_true,show ¬level < 20#usize from by scalar_tac,ite_false,spec_ok]
    · exact ⟨rfl,by scalar_tac⟩
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

 theorem reconstruct_root_irrelevant3 (n : U64) (a b : Digest12) (f : Frontier12)
    (e : EmptyRoots12) (l : Usize) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level ⟨n,a,f⟩ e l =
      IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level ⟨n,b,f⟩ e l := by
  unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
  rfl

 theorem validate_reconstructed3 (n : U64) (root : Digest12) (f : Frontier12) (e : EmptyRoots12)
    (positive : 0 < n.val) (bound : n.val < 2^20) (shape : FrontierShape12 n f e)
    (reconstruct : IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level ⟨n,root,f⟩ e (0#usize) =
      .ok (.Ok root)) :
    IncrementalMerkleTreeV1.validate_with_empty_roots ⟨n,root,f⟩ e = .ok (.Ok ()) := by
  obtain ⟨capacity,cap,value⟩ := spec_result capacity3
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots IncrementalMerkleTreeV1.reconstruct_nonfull_root
  have nr : ¬n > capacity := by scalar_tac
  have nz : ¬n = 0#u64 := by scalar_tac
  have lt : n < capacity := by scalar_tac
  simp only [cap,bind_ok,nr,ite_false,validate_shape3 n f e shape,ite_true,nz,lt,
    reconstruct,core.result.Result.Insts.CoreOpsTry.branch,field_array_ne_self3,
    Bool.false_eq_true]

#print axioms validate_shape_body3
#print axioms validate_shape3
#print axioms reconstruct_root_irrelevant3
#print axioms validate_reconstructed3
end AspisRefine.PoolHash3
end
