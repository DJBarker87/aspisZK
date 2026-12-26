import Priv.P12.Combined

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.IOP Sound.RO Honest Concrete
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

def answerAt (b : Base M) (y : V F 600) (r : ℕ) (c : Col) :=
  if h : c.val < 27 then baseWeight b ⟨_,h⟩ (Fin.ofNat 92 (r+1))
  else y (Fin.ofNat 600 (92*(c.val-27)+r+1))

def scalar (e : Fin orderF ≃ F) (x : Prefix) (n : ℕ) := reduce e (x (Fin.ofNat 245 n))

def endValue (a : Input) (e : Fin orderF ≃ F) (x : Prefix) (p : Points)
    (b : Base M) (y : V F 600) :=
  let r := fun k => scalar e x (2+3*k)
  Payment.terminalAt a.statement ((r 0,r 1),r 2,r 3) (r 4) (fun i => r (5+i.val))
    (r 15) (r 16) p.x (fun i => answerAt b y i.val)

/-- For a transmitted polynomial we know all its positive-degree
coefficients. The end value determines the missing constant. -/
def positive (z : V F 270) (i : Fin 10) (t : F) :=
  ∑ j : Fin 27, z ⟨27*i.val+j.val,by omega⟩ * t^(j.val+1)

def backward (p : Points) (z : V F 270) (last : F) : ℕ → F
  | 0 => last
  | n+1 =>
    let i := Fin.ofNat 10 (9-n)
    2*(backward p z last n - positive z i (p.x i)) + positive z i 1

def constantAt (p : Points) (z : V F 270) (last : F) (i : Fin 10) :=
  backward p z last (9-i.val) - positive z i (p.x i)

def sentAt (p : Points) (z : V F 270) (last : F) (i : Fin 10) (k : Fin 27) :=
  if k.val = 0 then constantAt p z last i else z ⟨27*i.val+k.val,by omega⟩

variable (p : Points) (z : V F 270) (last : F) (c : Fin 10 → F) (run : ℕ → F)
  (endEq : run 10 = last)
  (step : ∀ i : Fin 10, run (i.val+1) = c i + positive z i (p.x i))
  (before : ∀ i : Fin 10, run i.val = 2*c i + positive z i 1)
include endEq step before
theorem unwind (n : ℕ) (h : n ≤ 10) : backward p z last n = run (10-n) := by
  induction n with
  | zero => exact endEq.symm
  | succ n ih =>
    let i : Fin 10 := ⟨9-n,by omega⟩
    rw [backward,ih (by omega),show Fin.ofNat 10 (9-n) = i by
      apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt,
      show 10-n = i.val+1 by dsimp [i]; omega,step,add_sub_cancel_right,← before]
    exact congrArg run (by dsimp [i]; omega)

theorem semanticExact (i : Fin 10) :
    backward p z last 10 = run 0 ∧ constantAt p z last i = c i := by
  refine ⟨unwind p z last c run endEq step before 10 le_rfl,?_⟩
  rw [constantAt,unwind p z last c run endEq step before _ (by omega),
    show 10-(9-i.val) = i.val+1 by omega,step,add_sub_cancel_right]

#print axioms endValue
#print axioms semanticExact
end V2.ZK.Campaign.Seeded.Online.Wire
