import P6.Poseidon

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete

/-- The first six coordinates select a block and the last four select
a transition within the block. Only blocks 0 through 56 are active. -/
def localSelector (x : Fin 10 → F) (r : ℕ) : F :=
  ∏ i : Fin 4, if r.testBit (3-i.val) then x ⟨6+i.val,by omega⟩ else 1-x ⟨6+i.val,by omega⟩

def blockSelector (x : Fin 10 → F) (r : ℕ) : F :=
  ∏ i : Fin 6, if r.testBit (5-i.val) then x ⟨i.val,by omega⟩ else 1-x ⟨i.val,by omega⟩

def block (x : Fin 10 → F) := ∑ r : Fin 57, blockSelector x r.val

def extRC (r i : ℕ) : F := ((fullConstants[r]?.getD [])[i]?.getD 0 : ℕ)
def intRC (r : ℕ) : F := (partialConstants[r]?.getD 0 : ℕ)

variable (l : State)

def fullRC (d : ℕ) : State := fun i =>
  l 1 * extRC (2+d) i + l 9 * extRC (4+d) i + l 10 * extRC (6+d) i

def quadRC : State := fun d =>
  l 2 * intRC d + l 3 * intRC (4+d) + l 4 * intRC (8+d) + l 5 * intRC (12+d)

def doubleRC : State := fun d =>
  l 6 * intRC (16+d) + l 7 * intRC (18+d) + l 8 * intRC (20+d)

def externalRound (c z : State) : State := external fun i => (z i + c i)^5

def internalRound (c : F) (z : State) (u : F) : State :=
  let y := fun i => if i = 0 then (u + c)^5 else z i
  let s := ∑ j : Fin 24, y j.val
  fun i => if i = 0 then s-2*y 0 else s+2^(i-1)*y i

def fourRounds (c z : State) : State × State :=
  let u := internalRound (c 0) z (z 0)
  let v := internalRound (c 1) u (z 24)
  let w := internalRound (c 2) v (z 25)
  (internalRound (c 3) w (z 26),fun i => match i with
    | 0 => z 24-u 0
    | 1 => z 25-v 0
    | 2 => z 26-w 0
    | _ => 0)

def twoRounds (c : State) (z : State) : State :=
  let u := internalRound (c 0) z (z 0)
  internalRound (c 1) u (u 0)

/-- The four terms use the same target. The three intermediate words
are inputs to the second, third and fourth internal rounds. -/
def evaluatePoseidon24Quad (b : F) (z next flipped : State) (g : ℕ) : F :=
  let q := fourRounds (quadRC l) z
  let w := l 2 + l 3 + l 4 + l 5
  if g < 6 then
    let residual := fun a => pack next g - pack a g
    b * (l 0 * residual (step 0 z flipped).1 +
      (l 1 + l 9 + l 10) * residual
        (externalRound (fullRC l 1) (externalRound (fullRC l 0) z)) +
      w * residual q.1 +
      (l 6 + l 7 + l 8) * residual (twoRounds (doubleRC l) z))
  else b * (w * pack q.2 0)

theorem oneHot (r : ℕ) (hr : r < 16) (b : F) (z y x : State) (g : ℕ) :
    evaluatePoseidon24Quad (fun i => if i = r then 1 else 0) b z y x g =
      if r < 11 then b * (if g < 6 then pack y g - pack (step r z x).1 g
        else pack (step r z x).2 0) else 0 := by
  have empty : pack 0 0 = 0 := by simp [pack]
  unfold evaluatePoseidon24Quad fullRC quadRC doubleRC
  split <;> interval_cases r <;>
    simp [step,empty] <;> first | rfl | exact Or.inl rfl

#print axioms evaluatePoseidon24Quad
#print axioms oneHot
end V2.Sound.IOP.Payment
