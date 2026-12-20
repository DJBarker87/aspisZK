import FieldRead
import Pair
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

theorem checked_window (x : Bytes) (n i m : ℕ) (ok : wordsOK x n)
    (bound : 4*i + m ≤ n) : wordsOK (slice x (4*i) m) m := by
  constructor
  · simp only [slice,List.length_take,List.length_drop,ok.1]
    omega
  intro k hk
  rw [slice_word _ _ _ _ (by omega),← Nat.mul_add]
  exact ok.2 _ (by omega)

theorem read_window (x : Bytes) (i : ℕ) : readG (slice x (40*i) 40) 0 = readG x i := by
  unfold readG
  congr 1
  funext j k
  rw [slice_word _ _ _ _ (by omega)]
  simp only [Nat.mul_zero,Nat.zero_add,Nat.add_assoc]

theorem read_decic (b : Slice U8) (n : ℕ) (ok : wordsOK (bytes b.val) n)
    (i : Usize) (bound : 40*i.val+40 ≤ n) :
    ∃ v, f5w24_weights.field_g b i = Result.ok v ∧ CanonG v ∧ absG v = readG (bytes b.val) i.val := by
  have len := ok.1
  simp only [bytes,List.length_map] at len
  let a := Usize.wrapping_mul 40#usize i
  let z := Usize.wrapping_add a 40#usize
  have hi : b.val.length < UScalar.size .Usize := UScalar.hSize (Slice.len b)
  have ha : a.val = 40*i.val := by
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have hz : z.val = 40*i.val+40 := by
    rw [Usize.wrapping_add_val_eq,ha,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s,e,f⟩ := leaf_slice b a z (by omega) (by omega)
  rw [show z.val-a.val = 40 by omega,ha] at f
  have sw : wordsOK (bytes s.val) 40 := by
    rw [f,show 40*i.val = 4*(10*i.val) by omega]
    exact checked_window _ n _ _ ok (by omega)
  have sl := sw.1
  simp only [bytes,List.length_map] at sl
  obtain ⟨l,r,ll,rr,left,right⟩ := halves s sl
  obtain ⟨x,ex,cx,vx⟩ := field_read l 0#usize (by simp [ll,sl])
  obtain ⟨y,ey,cy,vy⟩ := field_read r 0#usize (by simp [rr,sl])
  have lw : bytes l.val = (bytes s.val).take 20 := by rw [ll,bytes,List.map_take]; rfl
  have rw' : bytes r.val = (bytes s.val).drop 20 := by rw [rr,bytes,List.map_drop]; rfl
  refine ⟨⟨x,y⟩,?_,⟨cx.mpr ?_,cy.mpr ?_⟩,?_⟩
  · unfold z a at e
    simp only [f5w24_weights.field_g,bind_lift,e,left,right,ex,ey,bind_ok]
  · intro k hk
    rw [lw,show (bytes s.val).take 20 = slice (bytes s.val) 0 20 by simp [slice],
        slice_word _ _ _ _ (by simp; omega)]
    simpa using sw.2 k (by omega)
  · intro k hk
    rw [rw',show (bytes s.val).drop 20 = slice (bytes s.val) 20 20 by
        simp [slice,List.take_of_length_le,sw.1],slice_word _ _ _ _ (by simp; omega)]
    simpa [Nat.mul_add] using sw.2 (5+k) (by omega)
  · rw [← read_window _ i.val,← f,read_pair,← lw,← rw']
    exact congrArg₂ (· + ·) (congrArg (algebraMap F G) vx)
      (congrArg (AdjoinRoot.root (quadratic F) * ·) (congrArg (algebraMap F G) vy))

#print axioms checked_window
#print axioms read_window
#print axioms read_decic
end
end V2.Refine
