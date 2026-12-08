import PathRows9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem pathNode_value9 (platform : I1.PlatformWord64) l (hl : l.val < 24) :
    (pathNode l).val = pathBlock9 l.val ∧ (pathNode l).val < 57 := by
  unfold pathNode pathBlock9
  split <;> rw [wrap_add_small platform l _ (by simp; omega)] <;> simp_all <;> omega

theorem membership_block9 (platform : I1.PlatformWord64) l (hl : l.val < 24) :
    pool_v1_pair_forest_membership_hash_block_v1 l = ok (some (pathNode l)) := by
  have comm (a b : Usize) : Usize.wrapping_add a b = Usize.wrapping_add b a := by
    apply UScalar.eq_of_val_eq
    simp [Usize.wrapping_add_val_eq,Nat.add_comm]
  unfold pool_v1_pair_forest_membership_hash_block_v1 pathNode
  simp only [POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1,ge_iff_le,UScalar.le_equiv,
    show (24#usize).val = 24 from rfl,show (20#usize).val = 20 from rfl,
    show ¬24 ≤ l.val by omega,↓reduceIte,lift,bind_ok]
  split <;> rw [comm]

theorem forest_private_path_rows9 (platform : I1.PlatformWord64) (l : Usize) (hl : l.val < 24) :
    forest_private_path_links l = ok (.Ok (pathTriple9 l.val)) := by
  obtain ⟨row,hr,vr⟩ := forest_base9 platform l hl
  have block := membership_block9 platform l hl
  have bv := (pathNode_value9 platform l hl).1
  have bb := (pathNode_value9 platform l hl).2
  have rp : row.val < 1008 := by rw [vr]; unfold pathRow; omega
  have rm := wrap_add_small platform row 1#usize (by simp; omega)
  have bm := wrap_mul_small platform (pathNode l) 16#usize (by simp; omega)
  have ba := wrap_add_small platform (Usize.wrapping_mul (pathNode l) 16#usize) 12#usize (by rw [bm]; simp; omega)
  unfold forest_private_path_links
  rw [hr]
  simp only [bind_ok]
  rw [block]
  simp only [bind_ok]
  by_cases hz : l = 0#usize
  · subst l
    simp only [↓reduceIte,aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS,
      aspis_statement.pool_v1.pair_forest_hiding.link,lift,bind_ok]
    simp only [pathTriple9,pathScheduled9,pathKind7,producerRow9,consumerRow9,
      u8n9,u16n9,pathBlock9,pathRow,Result.ok.injEq,core.result.Result.Ok.injEq,
      Array.eq_iff,Array.make,Array.from_val,List.cons.injEq,
      PoolV1PairCopyRowLinkV1.mk.injEq,
      PoolV1PairCopyRowLinkKindV1.PrivatePathCurrent.injEq,
      PoolV1PairCopyRowLinkKindV1.PrivatePathLeft.injEq,
      PoolV1PairCopyRowLinkKindV1.PrivatePathRight.injEq]
    repeat' apply And.intro
    all_goals first | trivial | apply UScalar.eq_of_val_eq
    all_goals rcases platform with hbits | hbits <;>
      simp [UScalar.cast_val_eq,vr,rm,bm,ba,bv,pathBlock9,pathRow,
        Usize.wrapping_mul_val_eq,Usize.wrapping_add_val_eq,Usize.size,Usize.numBits,hbits]
  · have sub := wrap_sub_small platform l 1#usize (by
      have v : l.val ≠ 0 := by intro e; exact hz (UScalar.eq_of_val_eq e)
      change 1 ≤ l.val
      omega)
    have sl : (l.wrapping_sub 1#usize).val < 24 := by rw [sub]; simp; omega
    have prev := membership_block9 platform (l.wrapping_sub 1#usize) sl
    have pv := (pathNode_value9 platform _ sl).1
    have pb := (pathNode_value9 platform _ sl).2
    have pm := wrap_mul_small platform (pathNode (l.wrapping_sub 1#usize)) 16#usize (by simp; omega)
    have pa := wrap_add_small platform (Usize.wrapping_mul (pathNode (l.wrapping_sub 1#usize)) 16#usize) 11#usize (by rw [pm]; simp; omega)
    simp only [hz,↓reduceIte,lift,bind_ok,prev,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS,
      aspis_statement.pool_v1.pair_forest_hiding.link]
    have lz : l.val ≠ 0 := by intro e; exact hz (UScalar.eq_of_val_eq e)
    simp only [pathTriple9,pathScheduled9,pathKind7,producerRow9,consumerRow9,
      u8n9,u16n9,Result.ok.injEq,core.result.Result.Ok.injEq,
      Array.eq_iff,Array.make,Array.from_val,List.cons.injEq,
      PoolV1PairCopyRowLinkV1.mk.injEq,
      PoolV1PairCopyRowLinkKindV1.PrivatePathCurrent.injEq,
      PoolV1PairCopyRowLinkKindV1.PrivatePathLeft.injEq,
      PoolV1PairCopyRowLinkKindV1.PrivatePathRight.injEq]
    repeat' apply And.intro
    all_goals first | trivial | apply UScalar.eq_of_val_eq
    all_goals rcases platform with hbits | hbits <;>
      simp [UScalar.cast_val_eq,vr,rm,bm,ba,bv,pa,pm,pv,sub,lz,
        Usize.size,Usize.numBits,hbits,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    all_goals congr 1 <;> omega

#print axioms pathNode_value9
#print axioms membership_block9
#print axioms forest_private_path_rows9
end I2
