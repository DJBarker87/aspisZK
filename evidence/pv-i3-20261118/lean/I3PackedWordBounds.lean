import I3PackedLocalMatrixCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem externalMatrixRowNat_canonical_bound (r a b c d : Nat)
    (ha : a<2147483647) (hb : b<2147483647) (hc : c<2147483647) (hd : d<2147483647) :
    externalMatrixRowNat r a b c d<7*2147483647 := by
  unfold externalMatrixRowNat
  split <;> omega

def packedRawNat (t : Nat → Nat → Nat) (B l : Nat) : Nat :=
  match l with
  | 0 => t 0 0+5*B-t 1 1+2*t 2 2-t 2 3-t 3 2-2*t 3 3
  | 1 => t 0 1+t 1 0+t 2 2+2*t 2 3+2*t 3 2+B-t 3 3
  | 2 => t 0 2+2*B-t 1 3+t 2 0-t 3 1
  | _ => t 0 3+t 1 2+t 2 1+t 3 0

theorem packedRawNat_bound (t : Nat → Nat → Nat) (B : Nat)
    (hb : ∀ r l : Fin 4, t r.val l.val<B) (l : Fin 4) :
    packedRawNat t B l.val<8*B := by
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
  fin_cases l <;> simp only [packedRawNat] <;> omega

#print axioms externalMatrixRowNat_canonical_bound
#print axioms packedRawNat_bound
end I3
