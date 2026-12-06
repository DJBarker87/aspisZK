import ScheduleBefore9
import Mathlib.Tactic.IntervalCases
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

def pathBlock9 (l : Nat) : Nat := if l ≤ 20 then l+4 else l+33

def producerRow9 : PathSide7 → Nat → Nat
  | .current,l => if l = 0 then 59 else 16*pathBlock9 (l-1)+11
  | .left,l | .right,l => 913+pathRow l

def consumerRow9 : PathSide7 → Nat → Nat
  | .current,l => 912+pathRow l
  | .left,l => 16*pathBlock9 l+12
  | .right,l => 16*pathBlock9 l

def u8n9 (n : Nat) : U8 := UScalar.ofNatCore (n%256) (by simp [UScalarTy.numBits]; omega)
def u16n9 (n : Nat) : U16 := UScalar.ofNatCore (n%65536) (by simp [UScalarTy.numBits]; omega)
def usizen9 (n : Nat) : Usize := UScalar.ofNat (n%65536) (by exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt n (by decide : 0 < 65536))) (by decide))

def pathScheduled9 (side : PathSide7) (l : Nat) : PoolV1PairCopyRowLinkV1 :=
  ⟨pathKind7 side (u8n9 l), u16n9 (producerRow9 side l),
    u16n9 (consumerRow9 side l)⟩

def pathTriple9 (l : Nat) : Array PoolV1PairCopyRowLinkV1 3#usize :=
  Array.make 3#usize [pathScheduled9 .current l,pathScheduled9 .left l,pathScheduled9 .right l]

/-- The six small public rows are identical; read them without reducing a compiler. -/
theorem forest_base_table9 (q r : Usize) (hq : q.val < 6) (hr : r.val < 4) :
    ((POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1[q.val]!)[r.val]!).val = 1+4*r.val := by
  interval_cases hq' : q.val <;> interval_cases hr' : r.val <;>
    simp [POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1,Array.getElem!_Nat_eq,Array.make]

 theorem forest_base9 (platform : I1.PlatformWord64) (l : Usize) (hl : l.val < 24) :
    ∃ row, pool_v1_pair_forest_path_base_row_v1 l = ok (some row) ∧
      row.val = 912+pathRow l.val := by
  obtain ⟨q,hq,vq,_⟩ := UScalar.div_bv_spec l (y := 4#usize) (by simp)
  obtain ⟨r,hr⟩ : ∃ r, l % 4#usize = ok r := by simp [HMod.hMod,UScalar.rem]
  have vr := rem_read l 4#usize r (by simp) hr
  change q.val = l.val/4 at vq
  change r.val = l.val%4 at vr
  have qb : q.val < 6 := by omega
  have rb : r.val < 4 := by omega
  obtain ⟨a,ha,_⟩ := spec_return7 _ _ (Array.index_usize_spec POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1 q (by simpa [Array.length] using qb))
  obtain ⟨x,hx,_⟩ := spec_return7 _ _ (Array.index_usize_spec a r (by simpa [Array.length] using rb))
  have xv : x.val = 1+4*r.val := by
    rw [index_read _ _ _ hx,index_read _ _ _ ha]
    exact forest_base_table9 q r qb rb
  have hm : POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 = ok 912#usize := by
    unfold POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1
    obtain ⟨z,hz,vz⟩ := spec_return7 _ _ (UScalar.mul_spec (x := 57#usize) (y := 16#usize) (by scalar_tac))
    have ze : z = 912#usize := UScalar.eq_of_val_eq (by simpa using vz)
    simpa only [ze] using hz
  have m := wrap_mul_small platform q 16#usize (by simp; omega)
  have a1 := wrap_add_small platform 912#usize (Usize.wrapping_mul q 16#usize) (by rw [m]; simp; omega)
  have a2 := wrap_add_small platform (Usize.wrapping_add 912#usize (Usize.wrapping_mul q 16#usize)) x (by rw [a1,m]; simp; omega)
  refine ⟨(Usize.wrapping_add 912#usize (Usize.wrapping_mul q 16#usize)).wrapping_add x,?_,?_⟩
  · unfold pool_v1_pair_forest_path_base_row_v1
    simp only [show ¬ l ≥ POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 by simpa [POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1,UScalar.le_equiv] using (show ¬ 24 ≤ l.val by omega), ↓reduceIte,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS,
      hq,hr,hm,ha,hx,lift,bind_ok]
  · rw [a2,a1,m,xv,vq,vr]
    simp [pathRow]
    omega

#print axioms forest_base_table9
#print axioms forest_base9
end I2
