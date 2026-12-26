import P5.Causal

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange

def header : Bytes :=
  "UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21".toUTF8.data.toList ++
    [0,245,7,0,0]
def reseed : Bytes := "UNPROVED:V2:F5G:PRIVATE-SALTED:P3".toUTF8.data.toList ++ [2]

def le32 (n : ℕ) : Bytes :=
  [n.toUInt8,(n/256).toUInt8,(n/65536).toUInt8,(n/16777216).toUInt8]

def shape (r : ℕ) : Option (Bytes × ℕ) :=
  if r ≤ 3 ∨ 5 ≤ r ∧ r ≤ 15 then some ([0],0)
  else if r = 4 then some ([1],32)
  else if r = 16 then some ([2],20)
  else if 17 ≤ r ∧ r ≤ 26 then some ([2],540)
  else if r = 27 then some ([3],2400)
  else if 50 ≤ r ∧ r ≤ 55 then some ([],80)
  else match r with
    | 30 => some ([],1800)
    | 31 => some ([],40)
    | 32 => some ([],240)
    | 33 => some ([],272)
    | 34 => some ([],2560)
    | 35 => some ([],0)
    | 49 => some ([],80)
    | _ => none

def framed (x : Bytes) (r : ℕ) : Prop :=
  ∃ tag n, shape r = some (tag,n) ∧
    x.length = 38 + tag.length + n ∧
    (x.drop 32).take (6 + tag.length) = [0,(160+r).toUInt8] ++ tag ++ le32 n

def digest (x : Bytes) (i : ℕ) : Digest :=
  finFunctionFinEquiv (m := 256) (n := 32) (fun j =>
    ⟨(x[i+j.val]?.getD 0).toNat,UInt8.toNat_lt _⟩)

def octets (d : Digest) : Bytes :=
  List.ofFn fun i : Fin 32 => ((finFunctionFinEquiv (m := 256) (n := 32)).symm d i).val.toUInt8

def branch (l r : Digest) : Bytes := [0x52,2] ++ octets l ++ octets r

def leaf (x : Bytes) : Prop :=
  (x.length = 546 ∧ x.take 2 = [0x10,0x71]) ∨
  (x.length = 194 ∧ (x.take 2 = [0x10,0xf1] ∨ x.take 2 = [0x10,0x72]))

/-- Copy slot zero is the first absorption of the C1 root. Auxiliary
state transitions use slots above the last sumcheck index. -/
def stageOf (r : ℕ) : Test × ℕ :=
  if r ≤ 3 then (.copy,1+r)
  else if 5 ≤ r ∧ r ≤ 14 then (.equality,r-5)
  else if 17 ≤ r ∧ r ≤ 26 then (.masked,r-17)
  else if 50 ≤ r ∧ r ≤ 55 then (.finalRounds,r-50)
  else match r with
    | 4 => (.theta,0)
    | 15 => (.mu,0)
    | 16 => (.eta,0)
    | 27 => (.ood,0)
    | 30 => (.affineBatch,0)
    | 31 => (.kappa,0)
    | 32 => (.fold₀,0)
    | 33 => (.fold₁,0)
    | 34 => (.queries,0)
    | 35 => (.residual,0)
    | _ => (.finalBatch,0)

def row (x : Bytes) := (x[33]?.getD 0).toNat - 160

def parse (x : Bytes) : Key Bytes :=
  if x = branch (digest x 2) (digest x 34) then .parent (digest x 2) (digest x 34)
  else if leaf x then .leaf x
  else if x.length = header.length + 2037 + 32 ∧ x.take header.length = header then
    .ask .copy 0 x 0 (digest x (header.length + 2037))
  else if x.length = 66 ∧ x.take 34 = reseed then .ask .copy 5 x (digest x 34) 0
  else if framed x (row x) then
    let i := stageOf (row x)
    .ask i.1 i.2 x (digest x 0)
      (if row x = 4 then digest x 39 else if row x = 33 then digest x 38 else 0)
  else if 33 ≤ x.length ∧ x.length ≤ 36 ∧ (x[32]? = some 1 ∨ x[32]? = some 2)
    then .ask .copy 6 x (digest x 0) 0
  else .other x

def serial : Key Bytes → Bytes
  | .parent l r => branch l r
  | .ask _ _ x _ _ | .leaf x | .other x => x

theorem roundtrip (x : Bytes) : serial (parse x) = x := by
  unfold parse
  split
  · exact Eq.symm (by assumption)
  · split_ifs <;> rfl

theorem distinct : Function.Injective parse :=
  Function.LeftInverse.injective roundtrip

theorem separated (l r : Digest) (s : Bytes) : branch l r ≠ reseed ++ s := by
  intro h
  have bad := congrArg List.head? h
  exact (by decide : (some (0x52 : UInt8)) ≠ some 0x55) bad

/-- An address for the short streams includes the current round
coordinate. Suffixes at rows 27 and 30 can agree. -/
def position (r : ℕ) (suffix : Bytes) (scan : ℕ) : Option (ℕ × ℕ) :=
  match suffix with
  | [1] => if r = 34 then some (0,scan)
           else if r ≤ 3 then some (r,0)
           else if 5 ≤ r ∧ r ≤ 14 then some (r-5,0)
           else if 17 ≤ r ∧ r ≤ 26 then some (r-17,0)
           else if 50 ≤ r ∧ r ≤ 55 then some (r-50,0)
           else if r = 4 ∨ r = 15 ∨ r = 16 ∨ r = 31 ∨ r = 35 ∨ r = 49 then some (0,0)
           else none
  | [1,j] => if r = 32 ∨ r = 33 then some (j.toNat,0) else none
  | [1,j,k] => if r = 27 then some (j.toNat,k.toNat)
               else if r = 30 ∧ 1 ≤ j.toNat ∧ k.toNat < 2 then some (2*(j.toNat-1)+k.toNat,0)
               else none
  | _ => none

def slot (e : Fin orderF ≃ F) (r : ℕ) (suffix : Bytes) (scan : ℕ) : Option (Slot e) := do
  let (i,j) ← position r suffix scan
  let t := (stageOf r).1
  if h : i < (v2 e t).count ∧ j < width t then some ⟨t,⟨i,h.1⟩,⟨j,h.2⟩⟩ else none

#print axioms roundtrip
#print axioms distinct
#print axioms separated
end V2.Sound.RO.Exchange
