import WriterBridge
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical fullRound24 internalRound24 intRc24 extRc24)
open V2.ClientProof.Matrix (Rate Aux States)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option pp.maxSteps 140

def embed : M24 →+* F := algebraMap M F

def Represents (z : Payment.State) (s : State24) :=
  ∀ i : Fin 24, z i.val = embed (s i)

variable {z : Payment.State} {s : State24}

theorem linear (h : Represents z s) :
    Represents (Payment.external z) (Perm.extLinear24 s) := by
  let u := fun (x : Fin 24) => 4*(x.val/4)
  let mix := fun (a b c d : F) (j : Nat) => match j with
    | 0 => 2*a+3*b+c+d
    | 1 => a+2*b+3*c+d
    | 2 => a+b+2*c+3*d
    | _ => 3*a+b+c+2*d
  have part (i : Fin 24) :
      mix (z (u i)) (z (u i+1)) (z (u i+2)) (z (u i+3)) (i.val%4) =
      embed (let a := s ⟨4*(i.val/4),by omega⟩
                      let b := s ⟨4*(i.val/4)+1,by omega⟩
                      let c := s ⟨4*(i.val/4)+2,by omega⟩
                      let d := s ⟨4*(i.val/4)+3,by omega⟩
                      match i.val%4 with
                      | 0 => 2*a+3*b+c+d
                      | 1 => a+2*b+3*c+d
                      | 2 => a+b+2*c+3*d
                      | _ => 3*a+b+c+2*d) := by
    have lift (k : Nat) (hk : k < 24) : z k = embed (s ⟨k,hk⟩) := h ⟨k,hk⟩
    unfold u mix
    rw [lift _ (by omega),lift (4*(i.val/4)+1) (by omega),
      lift (4*(i.val/4)+2) (by omega),lift (4*(i.val/4)+3) (by omega)]
    rcases (show i.val%4 = 0 ∨ i.val%4 = 1 ∨ i.val%4 = 2 ∨ i.val%4 = 3 by omega) with l|l|l|l <;>
      simp only [l,map_add,map_mul,map_ofNat]
  intro i
  unfold Payment.external Perm.extLinear24
  rw [map_add,map_sum]
  exact congrArg₂ (· + ·) (part i) (Finset.sum_congr rfl fun g _ => part ⟨4*g.val+i.val%4,by omega⟩)

abbrev ext (r : Nat) := fullRound24 (extRc24 r)
abbrev int (r : Nat) := internalRound24 (intRc24 r)

theorem full (r : Nat) (h : Represents z s) :
    Represents (Payment.full r z) (ext r s) := by
  apply linear
  intro i
  simp only [h i,extRc24,map_pow,map_add,map_natCast]

theorem inner (r : Nat) (h : Represents z s) {a : F} (ha : a = z 0) :
    Represents (Payment.partialRound r z a) (int r s) := by
  have eq (j : Fin 24) :
      (if j.val = 0 then (a+((Payment.partialConstants[r]?.getD 0 : Nat) : F))^5 else z j.val) =
        embed (if j.val = 0 then (s j+intRc24 r)^5 else s j) := by
    by_cases zero : j.val = 0
    · have e : a = embed (s j) := by rw [← h,zero,ha]
      rw [ite_eq_left zero,ite_eq_left zero,e]
      simp only [intRc24,map_pow,map_add,map_natCast]
    rw [ite_eq_right zero,ite_eq_right zero,h j]
  intro i
  unfold Payment.partialRound int internalRound24 Perm.intLinear24
  dsimp only
  have z0 := eq ⟨0,by decide⟩
  simp only [ite_true] at z0
  by_cases hi : i.val = 0
  · simp only [hi,ite_true,map_sub,map_mul,map_ofNat,map_sum,eq]
    rw [z0]
  simp only [hi,ite_false,map_add,map_mul,map_pow,map_ofNat,map_sum,eq,h i]

#print axioms full
#print axioms inner
end V2.ClientProof.Round
