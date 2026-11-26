import GuardSufficiencyColumnSparse

/-! One exact native-layout column equation. Native formulas are read from
c88da9f6fbd:prover_guard4.rs tail_column/global_column/interpolation_column.
The native raw/basis/field identification is still external to this algebra. -/
noncomputable section
namespace PTOP.GuardSufficiencyNativePQColumn
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord
open PTOP.GuardSufficiencyPQBlock PTOP.GuardSufficiencyColumnSparse
open scoped BigOperators
variable {E : Type*} [Field E]
attribute [local instance] Classical.propDecidable Classical.decEq

def columnRound {n : ℕ} (w : Vec E (4*n)) (d : Fin n) (a : Fin 4) (k : Fin 7) : E :=
  (4:E)⁻¹ * ∑ t : Fin 4, if a.val+perm t=k.val then w (wire d t) else 0

def nativeColumn {n nq : ℕ} (a0 a1 : E) (w : Vec E (4*(4*n)))
    (raw : Fin 7 → Vec E (4*(4*n))) (cx lx : Fin nq → E)
    (d : Fin n) (b a : Fin 4) : Prefix E n nq × (Fin 21 → E) :=
  ((Pi.single d (a0^a.val*a1^b.val),
    (fun ch i => if a=⟨ch.val+1,by omega⟩ then lineBasis (wire d b).val (cheb (cx i)) else 0,
     fun ch i => if b=⟨ch.val+1,by omega⟩ then a0^a.val*lineBasis d.val (cheb (cheb (lx i))) else 0)),
   fun k => if h : k.val<7 then raw ⟨k.val,h⟩ (wire (wire d b) a)
     else if h : k.val<14 then columnRound w (wire d b) a ⟨k.val-7,by omega⟩
     else a0^a.val * columnRound (dual a0 w) d b ⟨k.val-14,by omega⟩)

/-- ONE proposition on the smallest variable carrier, z:E. A complete two-fold
block has16 such columns, indexed by b,a. The native-layout denominator and
PERM are explicit, including quarter in each round. -/
def NativePQColumnEquation {n nq : ℕ} (a0 a1 : E) (w : Vec E (4*(4*n)))
    (raw : Fin 7 → Vec E (4*(4*n))) (cx lx : Fin nq → E)
    (d : Fin n) (b a : Fin 4) : Prop :=
  ∀ z : E, coefficientPQ a0 a1 (Pi.single (wire (wire d b) a) z) w
    (fun i => ∑ j, (Pi.single (wire (wire d b) a) z : Vec E (4*(4*n))) j*raw i j) cx lx =
      z • nativeColumn a0 a1 w raw cx lx d b a

theorem channel_single {n : ℕ} (d : Fin n) (a b : Fin 4) (z : E) :
    (fun e : Fin n => (Pi.single (wire d a) z : Vec E (4*n)) (wire e b)) =
      if a=b then Pi.single d z else 0 := by
  funext e
  by_cases hab : a=b
  · simp [Pi.single_apply,wire_eq_iff,hab]
  · simp [Pi.single_apply,wire_eq_iff,hab]

theorem line_channel_single {n : ℕ} (d : Fin n) (a b : Fin 4) (z x : E) :
    lineEval (fun e : Fin n => (Pi.single (wire d a) z : Vec E (4*n)) (wire e b)) x =
      if a=b then z*lineBasis d.val x else 0 := by
  rw [channel_single]
  split_ifs
  · exact line_single d z x
  · simp [lineEval]

/-- Test ALL16 source columns in the minimal block, for arbitrary E, challenges,
raw/weight entries and all z:E. No field enumeration or large sum. -/
theorem native_PQ_block_test {nq : ℕ} (a0 a1 : E) (w : Vec E 16)
    (raw : Fin 7 → Vec E 16) (cx lx : Fin nq → E) (d : Fin 1) (b a : Fin 4) :
    NativePQColumnEquation (n:=1) a0 a1 w raw cx lx d b a := by
  intro z
  unfold coefficientPQ nativeColumn
  apply Prod.ext
  · apply Prod.ext
    · rw [fold_single,fold_single]
      funext e
      by_cases he : d=e <;> simp [Pi.single_apply,he,smul_eq_mul] <;> ring
    · apply Prod.ext
      · funext ch i
        dsimp only [Prod.fst,Prod.snd]
        rw [line_channel_single]
        split_ifs <;> simp_all [smul_eq_mul,Nat.add_comm] <;> ring
      · funext ch i
        dsimp only [Prod.fst,Prod.snd]
        rw [fold_single,line_channel_single]
        split_ifs <;> simp_all [smul_eq_mul,Nat.add_comm] <;> ring
  · funext k
    dsimp only [Prod.fst,Prod.snd,Pi.smul_apply,smul_eq_mul]
    split_ifs
    · rw [dot_single]
      simp_all [smul_eq_mul]
    · rw [round_single]
      simp_all [columnRound,smul_eq_mul]
      <;> ring
    · rw [fold_single,round_single]
      simp_all [columnRound,smul_eq_mul]
      <;> ring

#print axioms channel_single
#print axioms line_channel_single
#print axioms native_PQ_block_test
end PTOP.GuardSufficiencyNativePQColumn
