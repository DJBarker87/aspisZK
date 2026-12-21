import b3replay.LinkedReplay

/-!
Check all four points of each C1 opening. The column layout repeats
(1,y,x,xy) for each of the 256 monomials in the eight doubled coordinates.
We compute four dot products at once by integer multiplication.
-/

namespace V2Model.B3Replay.C1
open V2.Sound V2.Sound.IOP V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.Cost2 V2.Campaign V2.Sound.RO.Exchange.Strict.Sequential
set_option autoImplicit false
set_option maxRecDepth 4096

def prime : ℕ := 2147483647

def mul (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((a.1*b.1 + (prime - a.2)*b.2) % prime, (a.1*b.2 + a.2*b.1) % prime)

def xy (q : ℕ) : ℕ × ℕ :=
  let rev := (List.range 21).foldl (fun r j => r*2 + (q >>> j) % 2) 0
  let n := 128 + 512 * rev
  (List.range 31).foldl (fun z j =>
    let d := mul z z
    if n.testBit (30-j) then mul d (2,1268011823) else d) (1,0)

/-- Insert 48 zero bits after each 32-bit word, splitting groups in half
ten times. A geometric sum repeats each mask over all the groups. -/
def widen (col : ℕ) : ℕ :=
  (List.range 10).foldl (fun v j =>
    let k := 1 <<< (9-j)
    let mask := ((1 <<< 81920)-1) / ((1 <<< (80*k))-1) * ((1 <<< (32*k))-1)
    (v ||| (v <<< (48*k))) &&& mask) col

/-- Reverse order puts the four scalar products in slots 1020 to 1023.
Fold each product at bit 31 using 2^31 ≡ 1. After j steps each weight
is at most (j+1)p. The final scalar products fit in 80 bits. -/
def weights (x : ℕ) : ℕ :=
  let mask := ((1 <<< 81920)-1) / ((1 <<< 320)-1) * prime
  ((List.range 8).foldl (fun (z : ℕ × ℕ) j =>
    let t := (2*z.1*z.1 + prime-1) % prime
    let v := z.2 * t
    (t, (z.2 <<< (320 <<< j)) + (v &&& mask) + ((v >>> 31) &&& (mask ||| (mask <<< 4))))) (x,1)).2

theorem noCarry : 256 * (2^32-1 : ℕ) * (9*prime) < 2^80 := by decide

def values (x y w col : ℕ) : List ℕ :=
  let z := (w * widen col) >>> 81600
  let part := fun k : ℕ => ((z >>> (80*k)) % (1 <<< 80)) % prime
  let a := part 0
  let u := part 1 * y % prime
  let v := part 2 * x % prime
  let b := part 3 * x * y % prime
  [ (a+v+u+b)%prime, (a+v+2*prime-u-b)%prime,
    (a+2*prime-v-u+b)%prime, (a+2*prime-v+u-b)%prime ]

def words (bs : Bytes) : List ℕ :=
  (List.range 27).map fun i =>
    (List.range 4).foldr (fun j a => (bs.getD (4*i+j) 0).toNat + 256*a) 0

def check (cols : Array ℕ) (q : ℕ) (leaf : Bytes) : Bool :=
  let pt := xy q
  let w := weights pt.1
  let expected := (List.range 4).map fun i => words ((leaf.drop (2+128*i)).take 108)
  let actual := cols.toList.map (values pt.1 pt.2 w)
  actual == expected.transpose

def atQuery (cols : Array ℕ) (a : Offer) (i : Fin 21) : Bool :=
  check cols (4*(a.order i).1.val + (a.order i).2.val) (openingsAt a.proof i).1

def agrees (cols : Array ℕ) (a : Offer) : Prop := ∀ i, atQuery cols a i = true

#print axioms noCarry
end V2Model.B3Replay.C1
