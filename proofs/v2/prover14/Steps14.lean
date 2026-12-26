import Record14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential hiding sem
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover11.Arith V2.Prover12 V2.Prover14.Frames
open aspis_core.field.quintic f5w24_format f5w24_verify
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev PointArray := Array Quintic 10#usize
def cursor (r : U8) : core.ops.range.Range U8 := {start := r, «end» := 27#u8}
theorem row_next (i : U8) (hi : i.val < 27) :
    ∃ j, j.val = i.val+1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepU8 (cursor i) =
        Result.ok (some i,cursor j) := by
  simp [core.iter.range.IteratorRange.next,cursor,core.iter.range.StepU8,
    core.iter.range.UScalarStep,core.clone.CloneU8,core.cmp.PartialOrdU8,
    core.cmp.impls.PartialOrdU8.lt,core.iter.range.UScalarStep.forward_checked,hi]
  have small : 27 ≤ U8.max := by scalar_tac
  rw [dite_eq_left (hi.trans_le small),bind_ok]
  exact ⟨_,by simp,rfl⟩

theorem row_done :
    core.iter.range.IteratorRange.next core.iter.range.StepU8 (cursor 27#u8) =
      Result.ok (none,cursor 27#u8) := by
  simp [core.iter.range.IteratorRange.next,cursor,core.iter.range.StepU8,
    core.iter.range.UScalarStep,core.cmp.PartialOrdU8,core.cmp.impls.PartialOrdU8.lt]

theorem next_row (i j : U8) (hi : i.val < 27) (eq : j.val = i.val+1) :
    core.iter.range.IteratorRange.next core.iter.range.StepU8 (cursor i) =
        Result.ok (some i,cursor j) := by
  obtain ⟨k,hk,h⟩ := row_next i hi
  rw [UScalar.val_eq_imp k j (hk.trans eq.symm)] at h
  exact h

def reading (r : U8) (s : Block) (w : WideArray) (x : PointArray) (z : Quintic) (i : Usize) :=
  read_rows_loop realHash (cursor r) sem () s w x z i

def Stored (r r' : U8) (w w' : WideArray) (x x' : PointArray) (t : Quintic) :=
  ∀ (s n : Block) (i j : Usize) (z y : Quintic),
    read_row realHash r sem i () s z = Result.ok (.Ok (j,n,t,y)) →
    read_rows_loop.body realHash sem () (cursor r) s w x z i =
      Result.ok (.cont (cursor r',n,w',x',y,j))

def Step (r r' : U8) (s n : Block) (i j : Usize) (w w' : WideArray) (x x' : PointArray)
    (a b : F) := ∀ z, CanonF z → absF z = a →
    ∃ y, CanonF y ∧ absF y = b ∧ reading r s w x z i = reading r' n w' x' y j

theorem progress {r r' : U8} {s n : Block} {i j : Usize} {w w' : WideArray} {x x' : PointArray}
    {a : F} {data : Bytes} {t : Quintic}
    (run : ∀ z, CanonF z → ∃ y,
      read_row realHash r sem i () s z = Result.ok (.Ok (j,n,t,y)) ∧ CanonF y ∧
      absF y = carry r data t (absF z))
    (store : Stored r r' w w' x x' t) :
    Step r r' s n i j w w' x x' a (carry r data t a) := by
  intro z cz az
  obtain ⟨y,e,cy,ay⟩ := run z cz
  refine ⟨y,cy,by rw [ay,az],?_⟩
  unfold reading read_rows_loop
  rw [loop]
  simp only [store s n i j z y e,bind_ok]

theorem last_step (s : Block) (w : WideArray) (x : PointArray) (z : Quintic) (i : Usize) :
    reading 27#u8 s w x z i = Result.ok (s,w,x,z,i,none) := by
  have h : read_rows_loop.body realHash sem () (cursor 27#u8) s w x z i =
      Result.ok (.done (s,w,x,z,i,none)) := by simp only [read_rows_loop.body,row_done,bind_ok,Aeneas.Std.uncurry]
  unfold reading read_rows_loop
  rw [loop]
  simp only [h,bind_ok]

theorem peel {x b ys : Bytes} {i k : ℕ} (eq : x.drop i = b ++ ys) (len : b.length = k) :
    (x.drop i).take k = b ∧ x.drop (i+k) = ys := by
  rw [← List.drop_drop,eq,List.take_left' len,List.drop_left' len]
  exact ⟨rfl,rfl⟩

#print axioms progress
#print axioms last_step
#print axioms peel
end
end V2.Prover14.Opening
