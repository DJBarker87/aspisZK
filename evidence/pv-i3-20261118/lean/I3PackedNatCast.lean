import I3PackedWordBounds
import I3PackedFieldFormula
noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem packedRawNat_cast0 (t : Nat → Nat → Nat) (B : Nat)
    (hb : ∀ r l : Fin 4, t r.val l.val<B) (hB : (B : M31Exact)=0) :
    (packedRawNat t B 0 : M31Exact)=packedLimbFormula (fun r l => (t r l : M31Exact)) 0 := by
  have h00 : t 0 0<B := hb 0 0
  have h01 : t 0 1<B := hb 0 1
  have h02 : t 0 2<B := hb 0 2
  have h03 : t 0 3<B := hb 0 3
  have h10 : t 1 0<B := hb 1 0
  have h11 : t 1 1<B := hb 1 1
  have h12 : t 1 2<B := hb 1 2
  have h13 : t 1 3<B := hb 1 3
  have h20 : t 2 0<B := hb 2 0
  have h21 : t 2 1<B := hb 2 1
  have h22 : t 2 2<B := hb 2 2
  have h23 : t 2 3<B := hb 2 3
  have h30 : t 3 0<B := hb 3 0
  have h31 : t 3 1<B := hb 3 1
  have h32 : t 3 2<B := hb 3 2
  have h33 : t 3 3<B := hb 3 3
  let n0 : Nat := 5*B
  have e0 : (n0 : M31Exact)=((5 : M31Exact)*(B : M31Exact)) := calc
    (n0 : M31Exact)=(5 : M31Exact)*(B : M31Exact) := Nat.cast_mul 5 B
    _ = ((5 : M31Exact)*(B : M31Exact)) := rfl
  let n1 : Nat := (t 0 0)+n0
  have e1 : (n1 : M31Exact)=((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact))) := calc
    (n1 : M31Exact)=((t 0 0) : M31Exact)+(n0 : M31Exact) := Nat.cast_add (t 0 0) n0
    _ = ((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact))) := by rw [e0]
  let n2 : Nat := n1-(t 1 1)
  have e2 : (n2 : M31Exact)=(((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact)) := calc
    (n2 : M31Exact)=(n1 : M31Exact)-((t 1 1) : M31Exact) := Nat.cast_sub (by dsimp only [n0,n1]; omega)
    _ = (((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact)) := by rw [e1]
  let n3 : Nat := 2*(t 2 2)
  have e3 : (n3 : M31Exact)=((2 : M31Exact)*(t 2 2 : M31Exact)) := calc
    (n3 : M31Exact)=(2 : M31Exact)*((t 2 2) : M31Exact) := Nat.cast_mul 2 (t 2 2)
    _ = ((2 : M31Exact)*(t 2 2 : M31Exact)) := rfl
  let n4 : Nat := n2+n3
  have e4 : (n4 : M31Exact)=((((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact))+((2 : M31Exact)*(t 2 2 : M31Exact))) := calc
    (n4 : M31Exact)=(n2 : M31Exact)+(n3 : M31Exact) := Nat.cast_add n2 n3
    _ = ((((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact))+((2 : M31Exact)*(t 2 2 : M31Exact))) := by rw [e2,e3]
  let n5 : Nat := n4-(t 2 3)
  have e5 : (n5 : M31Exact)=(((((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact))+((2 : M31Exact)*(t 2 2 : M31Exact)))-(t 2 3 : M31Exact)) := calc
    (n5 : M31Exact)=(n4 : M31Exact)-((t 2 3) : M31Exact) := Nat.cast_sub (by dsimp only [n0,n1,n2,n3,n4]; omega)
    _ = (((((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact))+((2 : M31Exact)*(t 2 2 : M31Exact)))-(t 2 3 : M31Exact)) := by rw [e4]
  let n6 : Nat := n5-(t 3 2)
  have e6 : (n6 : M31Exact)=((((((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact))+((2 : M31Exact)*(t 2 2 : M31Exact)))-(t 2 3 : M31Exact))-(t 3 2 : M31Exact)) := calc
    (n6 : M31Exact)=(n5 : M31Exact)-((t 3 2) : M31Exact) := Nat.cast_sub (by dsimp only [n0,n1,n2,n3,n4,n5]; omega)
    _ = ((((((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact))+((2 : M31Exact)*(t 2 2 : M31Exact)))-(t 2 3 : M31Exact))-(t 3 2 : M31Exact)) := by rw [e5]
  let n7 : Nat := 2*(t 3 3)
  have e7 : (n7 : M31Exact)=((2 : M31Exact)*(t 3 3 : M31Exact)) := calc
    (n7 : M31Exact)=(2 : M31Exact)*((t 3 3) : M31Exact) := Nat.cast_mul 2 (t 3 3)
    _ = ((2 : M31Exact)*(t 3 3 : M31Exact)) := rfl
  let n8 : Nat := n6-n7
  have e8 : (n8 : M31Exact)=(((((((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact))+((2 : M31Exact)*(t 2 2 : M31Exact)))-(t 2 3 : M31Exact))-(t 3 2 : M31Exact))-((2 : M31Exact)*(t 3 3 : M31Exact))) := calc
    (n8 : M31Exact)=(n6 : M31Exact)-(n7 : M31Exact) := Nat.cast_sub (by dsimp only [n0,n1,n2,n3,n4,n5,n6,n7]; omega)
    _ = (((((((t 0 0 : M31Exact)+((5 : M31Exact)*(B : M31Exact)))-(t 1 1 : M31Exact))+((2 : M31Exact)*(t 2 2 : M31Exact)))-(t 2 3 : M31Exact))-(t 3 2 : M31Exact))-((2 : M31Exact)*(t 3 3 : M31Exact))) := by rw [e6,e7]
  change (n8 : M31Exact)=_
  rw [e8]
  simp only [hB,packedLimbFormula] <;> ring

theorem packedRawNat_cast1 (t : Nat → Nat → Nat) (B : Nat)
    (hb : ∀ r l : Fin 4, t r.val l.val<B) (hB : (B : M31Exact)=0) :
    (packedRawNat t B 1 : M31Exact)=packedLimbFormula (fun r l => (t r l : M31Exact)) 1 := by
  have h00 : t 0 0<B := hb 0 0
  have h01 : t 0 1<B := hb 0 1
  have h02 : t 0 2<B := hb 0 2
  have h03 : t 0 3<B := hb 0 3
  have h10 : t 1 0<B := hb 1 0
  have h11 : t 1 1<B := hb 1 1
  have h12 : t 1 2<B := hb 1 2
  have h13 : t 1 3<B := hb 1 3
  have h20 : t 2 0<B := hb 2 0
  have h21 : t 2 1<B := hb 2 1
  have h22 : t 2 2<B := hb 2 2
  have h23 : t 2 3<B := hb 2 3
  have h30 : t 3 0<B := hb 3 0
  have h31 : t 3 1<B := hb 3 1
  have h32 : t 3 2<B := hb 3 2
  have h33 : t 3 3<B := hb 3 3
  let n0 : Nat := (t 0 1)+(t 1 0)
  have e0 : (n0 : M31Exact)=((t 0 1 : M31Exact)+(t 1 0 : M31Exact)) := calc
    (n0 : M31Exact)=((t 0 1) : M31Exact)+((t 1 0) : M31Exact) := Nat.cast_add (t 0 1) (t 1 0)
    _ = ((t 0 1 : M31Exact)+(t 1 0 : M31Exact)) := rfl
  let n1 : Nat := n0+(t 2 2)
  have e1 : (n1 : M31Exact)=(((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact)) := calc
    (n1 : M31Exact)=(n0 : M31Exact)+((t 2 2) : M31Exact) := Nat.cast_add n0 (t 2 2)
    _ = (((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact)) := by rw [e0]
  let n2 : Nat := 2*(t 2 3)
  have e2 : (n2 : M31Exact)=((2 : M31Exact)*(t 2 3 : M31Exact)) := calc
    (n2 : M31Exact)=(2 : M31Exact)*((t 2 3) : M31Exact) := Nat.cast_mul 2 (t 2 3)
    _ = ((2 : M31Exact)*(t 2 3 : M31Exact)) := rfl
  let n3 : Nat := n1+n2
  have e3 : (n3 : M31Exact)=((((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact))+((2 : M31Exact)*(t 2 3 : M31Exact))) := calc
    (n3 : M31Exact)=(n1 : M31Exact)+(n2 : M31Exact) := Nat.cast_add n1 n2
    _ = ((((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact))+((2 : M31Exact)*(t 2 3 : M31Exact))) := by rw [e1,e2]
  let n4 : Nat := 2*(t 3 2)
  have e4 : (n4 : M31Exact)=((2 : M31Exact)*(t 3 2 : M31Exact)) := calc
    (n4 : M31Exact)=(2 : M31Exact)*((t 3 2) : M31Exact) := Nat.cast_mul 2 (t 3 2)
    _ = ((2 : M31Exact)*(t 3 2 : M31Exact)) := rfl
  let n5 : Nat := n3+n4
  have e5 : (n5 : M31Exact)=(((((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact))+((2 : M31Exact)*(t 2 3 : M31Exact)))+((2 : M31Exact)*(t 3 2 : M31Exact))) := calc
    (n5 : M31Exact)=(n3 : M31Exact)+(n4 : M31Exact) := Nat.cast_add n3 n4
    _ = (((((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact))+((2 : M31Exact)*(t 2 3 : M31Exact)))+((2 : M31Exact)*(t 3 2 : M31Exact))) := by rw [e3,e4]
  let n6 : Nat := n5+B
  have e6 : (n6 : M31Exact)=((((((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact))+((2 : M31Exact)*(t 2 3 : M31Exact)))+((2 : M31Exact)*(t 3 2 : M31Exact)))+(B : M31Exact)) := calc
    (n6 : M31Exact)=(n5 : M31Exact)+(B : M31Exact) := Nat.cast_add n5 B
    _ = ((((((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact))+((2 : M31Exact)*(t 2 3 : M31Exact)))+((2 : M31Exact)*(t 3 2 : M31Exact)))+(B : M31Exact)) := by rw [e5]
  let n7 : Nat := n6-(t 3 3)
  have e7 : (n7 : M31Exact)=(((((((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact))+((2 : M31Exact)*(t 2 3 : M31Exact)))+((2 : M31Exact)*(t 3 2 : M31Exact)))+(B : M31Exact))-(t 3 3 : M31Exact)) := calc
    (n7 : M31Exact)=(n6 : M31Exact)-((t 3 3) : M31Exact) := Nat.cast_sub (by dsimp only [n0,n1,n2,n3,n4,n5,n6]; omega)
    _ = (((((((t 0 1 : M31Exact)+(t 1 0 : M31Exact))+(t 2 2 : M31Exact))+((2 : M31Exact)*(t 2 3 : M31Exact)))+((2 : M31Exact)*(t 3 2 : M31Exact)))+(B : M31Exact))-(t 3 3 : M31Exact)) := by rw [e6]
  change (n7 : M31Exact)=_
  rw [e7]
  simp only [hB,packedLimbFormula] <;> ring

theorem packedRawNat_cast2 (t : Nat → Nat → Nat) (B : Nat)
    (hb : ∀ r l : Fin 4, t r.val l.val<B) (hB : (B : M31Exact)=0) :
    (packedRawNat t B 2 : M31Exact)=packedLimbFormula (fun r l => (t r l : M31Exact)) 2 := by
  have h00 : t 0 0<B := hb 0 0
  have h01 : t 0 1<B := hb 0 1
  have h02 : t 0 2<B := hb 0 2
  have h03 : t 0 3<B := hb 0 3
  have h10 : t 1 0<B := hb 1 0
  have h11 : t 1 1<B := hb 1 1
  have h12 : t 1 2<B := hb 1 2
  have h13 : t 1 3<B := hb 1 3
  have h20 : t 2 0<B := hb 2 0
  have h21 : t 2 1<B := hb 2 1
  have h22 : t 2 2<B := hb 2 2
  have h23 : t 2 3<B := hb 2 3
  have h30 : t 3 0<B := hb 3 0
  have h31 : t 3 1<B := hb 3 1
  have h32 : t 3 2<B := hb 3 2
  have h33 : t 3 3<B := hb 3 3
  let n0 : Nat := 2*B
  have e0 : (n0 : M31Exact)=((2 : M31Exact)*(B : M31Exact)) := calc
    (n0 : M31Exact)=(2 : M31Exact)*(B : M31Exact) := Nat.cast_mul 2 B
    _ = ((2 : M31Exact)*(B : M31Exact)) := rfl
  let n1 : Nat := (t 0 2)+n0
  have e1 : (n1 : M31Exact)=((t 0 2 : M31Exact)+((2 : M31Exact)*(B : M31Exact))) := calc
    (n1 : M31Exact)=((t 0 2) : M31Exact)+(n0 : M31Exact) := Nat.cast_add (t 0 2) n0
    _ = ((t 0 2 : M31Exact)+((2 : M31Exact)*(B : M31Exact))) := by rw [e0]
  let n2 : Nat := n1-(t 1 3)
  have e2 : (n2 : M31Exact)=(((t 0 2 : M31Exact)+((2 : M31Exact)*(B : M31Exact)))-(t 1 3 : M31Exact)) := calc
    (n2 : M31Exact)=(n1 : M31Exact)-((t 1 3) : M31Exact) := Nat.cast_sub (by dsimp only [n0,n1]; omega)
    _ = (((t 0 2 : M31Exact)+((2 : M31Exact)*(B : M31Exact)))-(t 1 3 : M31Exact)) := by rw [e1]
  let n3 : Nat := n2+(t 2 0)
  have e3 : (n3 : M31Exact)=((((t 0 2 : M31Exact)+((2 : M31Exact)*(B : M31Exact)))-(t 1 3 : M31Exact))+(t 2 0 : M31Exact)) := calc
    (n3 : M31Exact)=(n2 : M31Exact)+((t 2 0) : M31Exact) := Nat.cast_add n2 (t 2 0)
    _ = ((((t 0 2 : M31Exact)+((2 : M31Exact)*(B : M31Exact)))-(t 1 3 : M31Exact))+(t 2 0 : M31Exact)) := by rw [e2]
  let n4 : Nat := n3-(t 3 1)
  have e4 : (n4 : M31Exact)=(((((t 0 2 : M31Exact)+((2 : M31Exact)*(B : M31Exact)))-(t 1 3 : M31Exact))+(t 2 0 : M31Exact))-(t 3 1 : M31Exact)) := calc
    (n4 : M31Exact)=(n3 : M31Exact)-((t 3 1) : M31Exact) := Nat.cast_sub (by dsimp only [n0,n1,n2,n3]; omega)
    _ = (((((t 0 2 : M31Exact)+((2 : M31Exact)*(B : M31Exact)))-(t 1 3 : M31Exact))+(t 2 0 : M31Exact))-(t 3 1 : M31Exact)) := by rw [e3]
  change (n4 : M31Exact)=_
  rw [e4]
  simp only [hB,packedLimbFormula] <;> ring

theorem packedRawNat_cast3 (t : Nat → Nat → Nat) (B : Nat)
    (hb : ∀ r l : Fin 4, t r.val l.val<B) (hB : (B : M31Exact)=0) :
    (packedRawNat t B 3 : M31Exact)=packedLimbFormula (fun r l => (t r l : M31Exact)) 3 := by
  have h00 : t 0 0<B := hb 0 0
  have h01 : t 0 1<B := hb 0 1
  have h02 : t 0 2<B := hb 0 2
  have h03 : t 0 3<B := hb 0 3
  have h10 : t 1 0<B := hb 1 0
  have h11 : t 1 1<B := hb 1 1
  have h12 : t 1 2<B := hb 1 2
  have h13 : t 1 3<B := hb 1 3
  have h20 : t 2 0<B := hb 2 0
  have h21 : t 2 1<B := hb 2 1
  have h22 : t 2 2<B := hb 2 2
  have h23 : t 2 3<B := hb 2 3
  have h30 : t 3 0<B := hb 3 0
  have h31 : t 3 1<B := hb 3 1
  have h32 : t 3 2<B := hb 3 2
  have h33 : t 3 3<B := hb 3 3
  let n0 : Nat := (t 0 3)+(t 1 2)
  have e0 : (n0 : M31Exact)=((t 0 3 : M31Exact)+(t 1 2 : M31Exact)) := calc
    (n0 : M31Exact)=((t 0 3) : M31Exact)+((t 1 2) : M31Exact) := Nat.cast_add (t 0 3) (t 1 2)
    _ = ((t 0 3 : M31Exact)+(t 1 2 : M31Exact)) := rfl
  let n1 : Nat := n0+(t 2 1)
  have e1 : (n1 : M31Exact)=(((t 0 3 : M31Exact)+(t 1 2 : M31Exact))+(t 2 1 : M31Exact)) := calc
    (n1 : M31Exact)=(n0 : M31Exact)+((t 2 1) : M31Exact) := Nat.cast_add n0 (t 2 1)
    _ = (((t 0 3 : M31Exact)+(t 1 2 : M31Exact))+(t 2 1 : M31Exact)) := by rw [e0]
  let n2 : Nat := n1+(t 3 0)
  have e2 : (n2 : M31Exact)=((((t 0 3 : M31Exact)+(t 1 2 : M31Exact))+(t 2 1 : M31Exact))+(t 3 0 : M31Exact)) := calc
    (n2 : M31Exact)=(n1 : M31Exact)+((t 3 0) : M31Exact) := Nat.cast_add n1 (t 3 0)
    _ = ((((t 0 3 : M31Exact)+(t 1 2 : M31Exact))+(t 2 1 : M31Exact))+(t 3 0 : M31Exact)) := by rw [e1]
  change (n2 : M31Exact)=_
  rw [e2]
  simp only [hB,packedLimbFormula] <;> ring

theorem packedRawNat_cast (t : Nat → Nat → Nat) (B : Nat)
    (hb : ∀ r l : Fin 4, t r.val l.val<B) (hB : (B : M31Exact)=0) (l : Fin 4) :
    (packedRawNat t B l.val : M31Exact)=packedLimbFormula (fun r l => (t r l : M31Exact)) l.val := by
  fin_cases l
  · exact packedRawNat_cast0 t B hb hB
  · exact packedRawNat_cast1 t B hb hB
  · exact packedRawNat_cast2 t B hb hB
  · exact packedRawNat_cast3 t B hb hB

theorem packed_bound_cast_zero : (15032385529 : M31Exact)=0 := by
  change ((15032385529 : Nat) : M31Exact)=0
  rw [show (15032385529 : Nat)=7*2147483647 from rfl,Nat.cast_mul]
  have hp : ((2147483647 : Nat) : M31Exact)=0 := by
    exact ZMod.natCast_self _
  rw [hp,mul_zero]

#print axioms packedRawNat_cast
#print axioms packed_bound_cast_zero
end I3
