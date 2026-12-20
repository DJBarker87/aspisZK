import P6.Poseidon

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.IOP.Payment

abbrev Digest := Fin 10 → M

structure Statement where
  transfer : Bool
  asset : M
  fee : M
  amount : M
  anchor : Digest
  nullifier : Digest
  recipient : Digest
  change : Digest
  nextRoot : Digest
  appendIndex : ℕ
  frontier : ℕ → Digest
  after : ℕ → Digest

variable (s : Statement)

def node (b : ℕ) := 4 ≤ b ∧ b < 25 ∨ 33 ≤ b ∧ b < 57

def fixed (b : ℕ) :=
  b = 3 ∨ b = 29 ∨ b = 32 ∨ (s.transfer = false ∧ (b = 27 ∨ b = 28))

def note (b : ℕ) := b = 1 ∨ b = 30 ∨ (s.transfer = true ∧ b = 27)

def initial (b : ℕ) (z : State) (i : ℕ) : F :=
  if node b then
    if 10 ≤ i ∧ i < 20 then 0 else z i - (if i = 23 then 0x41531005 else 0)
  else if fixed s b ∨ note s b ∨ b = 0 ∨ b = 25 then
    let dom : F := if b = 0 then 0x41530001 else if b = 25 then 0x41530002 else
      if note s b then 0x41530003 else 0
    let len : F := if b = 0 then 10 else if b = 25 then 20 else if note s b then 22 else 0
    z i - (if i = 14 then dom else if i = 15 then len else 0)
  else 0

def chunk (b : ℕ) :=
  if fixed s b then 0 else if b = 26 then 6 else if b = 2 ∨ b = 31 ∨ b = 28 then 8
  else if b = 0 ∨ node b then 10 else 14

def occupancy (r : ℕ) (z : State) (i : ℕ) :=
  let bit := z 0
  if i = 0 then bit*(bit-1)
  else if i = 1 then z 11*z 1-bit
  else if i < 13 then (1-bit)*z (i-1)
  else if i = 13 then
    if r = 1017 then z 12*(1-bit) else bit - (if s.transfer then 1 else 0)
  else 0

def path (z y : State) (i : ℕ) :=
  if i = 0 then z 0*(z 0-1)
  else if i ≤ 10 then (1-z 0)*(y (i-1)-z i)
  else if i ≤ 20 then z 0*(y (i-1)-z (i-10))
  else 0

def bits (f : State) (i : ℕ) :=
  if i < 30 then (f i)^2-f i else 0

def binaryValue (f : State) : F := ∑ i : Fin 30, (2:F)^i.val * f i.val

def amount (z y x : State) (i : ℕ) : F :=
  let v := fun j => if j < 10 then z j else if j < 20 then y (j-10) else x (j-20)
  if i = 30 then z 10 - binaryValue v
  else if i = 31 then y 10 else if i = 32 then x 10 else bits v i

def conservation (z y : State) (i : ℕ) : F :=
  let v := fun j => if j < 16 then z (3+j) else y (j-14)
  if i = 30 then z 2 - binaryValue v
  else if i = 33 then z 0-z 1-z 2
  else if i = 34 then y 0-y 1-algebraMap M F s.fee
  else bits v i

def carry : ℕ :=
  ((List.range 20).find? fun j => !(s.appendIndex.testBit j)).getD 20

def digests (r : ℕ) (z : State) (k : Fin 10) : F :=
  let b := r/16
  let l := r%16
  let diff := fun d : Digest => z k - algebraMap M F (d k)
  let level := b-34
  if l = 11 then
    (if b = 56 then diff s.anchor else 0) +
    (if b = 26 then diff s.nullifier else 0) +
    (if b = 28 ∧ s.transfer = true then diff s.recipient else 0) +
    (if b = 31 then diff s.change else 0) +
    (if b = 53 then diff s.nextRoot else 0) +
    (if carry s < 20 ∧ b = 33+carry s then diff (s.after (carry s)) else 0)
  else if 34 ≤ b ∧ b < 54 then
    if s.appendIndex.testBit level then
      if l = 12 then diff (s.frontier level) else 0
    else if l = 0 then z (10+k.val) - (((emptyRoots[level]?.getD [])[k.val]?.getD 0 : ℕ) : F)
      else 0
  else 0

def scalar (r : ℕ) (z : State) (i : ℕ) : F :=
  if i = 94 then if r = 44 then z 7-algebraMap M F s.asset else 0
  else if r = 508 ∨ (s.transfer = true ∧ r = 460) then z 7-algebraMap M F s.asset
  else if s.transfer = false ∧ r = 1010 then z 10-algebraMap M F s.amount
  else 0

def payment (r : ℕ) (z y x : State) (i : ℕ) : F :=
  if i < 24 then
    if r = 1017 ∨ r = 1018 then occupancy s r z i
    else if r%16 = 0 then initial s (r/16) z i else 0
  else if i < 48 then
    if r/16 < 57 ∧ r%16 = 12 ∧ chunk s (r/16) ≤ i-24 then z (i-24)
    else if 57 ≤ r/16 ∧ r/16 < 63 ∧ r%4 = 1 then path z y (i-24) else 0
  else if i < 84 then
    if r = 1008 ∨ r = 1010 ∨ r = 1012 then amount z y x (i-48)
    else if r = 1014 then conservation s z y (i-48) else 0
  else if h : i < 94 then digests s r z ⟨i-84,by omega⟩
  else scalar s r z i

def lanes (a : Fin 27 → Row → F) (i : Row) (j : Fin 31) :=
  let r := (number i).val
  let z := cell a r
  let y := cell a (r+1)
  let x := cell a (r ^^^ 12)
  if j.val < 7 then poseidon r z y x j.val else pack (payment s r z y x) (j.val-7)

#print axioms lanes
end V2.Sound.IOP.Payment
