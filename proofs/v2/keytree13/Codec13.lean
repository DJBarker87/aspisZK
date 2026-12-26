import Std

namespace V2.KeysProof.R13.Codec
abbrev Bytes := List (Fin 256)

structure View where
  xwing : Bytes
  change : Bytes
  tag : Option Bytes
  owners : List Bytes
  issued : List Bytes

def Valid (canonical : Bytes → Bool) (xs : List Bytes) :=
  xs.length < 65536 ∧ ∀ x ∈ xs, x.length = 40 ∧ canonical x = true

def flag (b : Bool) : Fin 256 := if b then 1 else 0
def count (n : Nat) : Bytes := [⟨n%256,by omega⟩,⟨n/256%256,by omega⟩]

def body (v : View) : Bytes :=
  [2,flag v.tag.isSome] ++ v.xwing ++ v.change ++ v.tag.getD [] ++
  count v.owners.length ++ v.owners.flatten ++ count v.issued.length ++ v.issued.flatten

def raw (check : Bytes → Bytes) (v : View) := body v ++ check (body v)

def pull (n : Nat) (xs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

theorem readBlock {x : Bytes} {n} (h : x.length = n) (s : Bytes) :
    pull n (x ++ s) = some (x,s) := by
  subst n
  simp [pull]

def rows (canonical : Bytes → Bool) : Nat → Bytes → Option (List Bytes × Bytes)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (a,tail) ← pull 40 xs
    guard (canonical a)
    let (b,rest) ← rows canonical n tail
    return (a::b,rest)

def table (canonical : Bytes → Bool) : Bytes → Option (List Bytes × Bytes)
  | a::b::xs => rows canonical (a.val+256*b.val) xs
  | _ => none

theorem readTable {c xs} (valid : Valid c xs) (s : Bytes) :
    table c (count xs.length ++ (xs.flatten ++ s)) = some (xs,s) := by
  have h : xs.length%256 + 256*(xs.length/256%256) = xs.length := by
    have := valid.1
    omega
  simp only [count,List.cons_append,List.nil_append,table,h]
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,ok⟩ := valid.2 x List.mem_cons_self
    have tail : Valid c xs := ⟨Nat.lt_of_succ_lt valid.1,fun y hy => valid.2 y (List.mem_cons_of_mem _ hy)⟩
    simp [guard,rows, List.append_assoc, readBlock w, ok, ih tail]

def parse (c : Bytes → Bool) (full : Bool) : Bytes → Option View
  | v::f::rest => do
    guard (v = 2 ∧ f = flag full)
    let (x,r) ← pull 32 rest
    let (y,s) ← pull 32 r
    let (tag,t) ← if full then (pull 32 s).map fun p => (some p.1,p.2) else some (none,s)
    let (a,u) ← table c t
    let (b,z) ← table c u
    guard z.isEmpty
    return ⟨x,y,tag,a,b⟩
  | _ => none

def decode (check : Bytes → Bytes) (c : Bytes → Bool) (full : Bool) (xs : Bytes) : Option View := do
  guard (71 ≤ xs.length)
  let (data,tail) ← pull (xs.length - 4) xs
  guard (check data = tail)
  parse c full data

theorem roundtrip (check : Bytes → Bytes) (four : ∀ s, (check s).length = 4)
    (c : Bytes → Bool) (v : View) (x : v.xwing.length = 32) (y : v.change.length = 32)
    (tag : ∀ k, v.tag = some k → k.length = 32)
    (a : Valid c v.owners) (b : Valid c v.issued) :
    decode check c v.tag.isSome (raw check v) = some v := by
  have len : 71 ≤ (body v ++ check (body v)).length := by
    rw [List.length_append,four]
    simp only [body,List.length_append,count,List.length_cons,List.length_nil,x,y]
    omega
  have last := readTable b []
  rw [List.append_nil] at last
  have block := readBlock (x:=body v) rfl (check (body v))
  have size : (body v ++ check (body v)).length - 4 = (body v).length := by
    rw [List.length_append,four]; omega
  unfold raw decode
  simp only [size,block,len,guard,↓reduceIte,bind,pure,Option.bind]
  rcases v with ⟨k,l,_|z,u,w⟩
  · simp [guard,body,parse,List.append_assoc,readBlock x,readBlock y,readTable a,last]
  · simp [guard,body,parse,List.append_assoc,readBlock x,readBlock y,readBlock (tag z rfl),readTable a,last]

#print axioms readTable
#print axioms roundtrip
end V2.KeysProof.R13.Codec
