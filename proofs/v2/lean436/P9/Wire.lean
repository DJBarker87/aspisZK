import P9.Bound

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def slice (x : Bytes) (offset size : ℕ) := (x.drop offset).take size

def recordOffset (r : ℕ) :=
  48 + 5*r + (if 4 < r then 32 else 0) + (if 16 < r then 20 else 0) + 540*(r-17)

def pieces (x claims : Bytes) (r : ℕ) (size : ℕ) : Bytes :=
  if r ≤ 27 then slice x (recordOffset r+5) size
  else match r with
  | 30 => slice x 8040 size
  | 31 => slice x 9840 size
  | 32 => slice x 9880 size
  | 33 => slice x 10120 size
  | 34 => slice x 10392 size
  | 49 => claims
  | _ => if 50 ≤ r then slice x (64472 + 80*(r-50)) size else []

def wordsOK (x : Bytes) (n : ℕ) :=
  x.length = n ∧ ∀ i < n/4, Payload.word x (4*i) < p

def frameBytes (x claims : Bytes) (r : ℕ) : Option Bytes := do
  let (tag,n) ← shape r
  let data := pieces x claims r n
  let hdr := tag ++ le32 n
  if (r ≤ 27 → slice x (recordOffset r) 5 = hdr) ∧ data.length = n ∧
      (r ≠ 4 → if r = 33 then wordsOK (data.drop 32) 240 else wordsOK data n) then
    some ([0,(160+r).toUInt8] ++ hdr ++ data)
  else none

def format (x : Bytes) :=
  x.length = 65372 ∧ x.take 16 = "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 ∧
  ∀ i < 21, let o := 12952 + 928*i
            wordsOK (slice x o 672) 672 ∧ wordsOK (slice x (o+736) 160) 160

theorem offsets :
    recordOffset 4 + 5 = 73 ∧ recordOffset 16 + 5 = 165 ∧
    recordOffset 17 + 5 = 190 ∧ recordOffset 27 + 5 + 2400 = 8040 ∧
    12952 + 21*928 + (347+347+307)*32 = 64472 ∧ 64472 + 6*80 + 21*20 = 65372 := by
  decide

/-- The counter for each OOD stream and the last block read by the scan.
The strict draw test below checks the values on every completion. -/
structure Stops where
  outside : Fin 3 → Fin 16
  scan : Fin 8

def presentHash (t : Exchange.Trace) (d : Digest) (suffix : Bytes) :=
  (t.lookup (octets d ++ suffix)).isSome

def advance (t : Exchange.Trace) (d : Digest) (suffix : Bytes) :=
  t.lookup (octets d ++ suffix)

def scanBlocks (t : Exchange.Trace) : ℕ → Digest → Option Digest
  | 0,d => some d
  | n+1,d => do
    guard (presentHash t d [1])
    let next ← advance t d [2]
    scanBlocks t n next

def squeezeRow (t : Exchange.Trace) (stops : Stops) (r : ℕ) (d : Digest) : Option Digest := do
  if r = 34 then scanBlocks t (stops.scan.val+1) d
  else if r = 27 then
    guard (∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
      presentHash t d [1,i.val.toUInt8,n.toUInt8] = true)
    let next ← advance t d (2 :: List.ofFn (fun i => (stops.outside i).val.toUInt8))
    t.lookup (reseed ++ octets next)
  else
    guard (if r = 30 then
      ∀ i : Fin 29, ∀ j : Fin 2, presentHash t d [1,(i.val+1).toUInt8,j.val.toUInt8] = true
    else if r = 32 ∨ r = 33 then ∀ j : Fin 2, presentHash t d [1,j.val.toUInt8] = true
    else presentHash t d [1] = true)
    advance t d [2]

variable {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes) (stops : Stops)

/-- No squeeze is read until the whole current frame has been matched
and the corresponding absorption has been found in the cache. -/
def step (state : Digest) (r : ℕ) : Option Digest := do
  let f ← frameBytes x claims r
  let key := octets state ++ f
  let idx := stageOf r
  guard (input t (b idx.1 idx.2).pos = key)
  let absorbed ← t.lookup key
  squeezeRow t stops r absorbed

theorem absorbedBefore {state d : Digest} {r : ℕ} (h : step t b x claims stops state r = some d) :
    ∃ f v, frameBytes x claims r = some f ∧
      input t (b (stageOf r).1 (stageOf r).2).pos = octets state ++ f ∧
      t.lookup (octets state ++ f) = some v ∧ squeezeRow t stops r v = some d := by
  unfold step at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨f,hf,u,gu,v,hv,hs⟩ := h
  exact ⟨f,v,hf,by by_contra ne; simp [guard,ne] at gu,hv,hs⟩

def rows := List.range 28 ++ List.range' 30 6 ++ List.range' 49 7

def parseProof (pubBytes : Bytes) : Option Digest := do
  guard (pubBytes.length = 2037 ∧ format x)
  let key := header ++ pubBytes ++ slice x 16 32
  guard (input t (b .copy 0).pos = key)
  let init ← t.lookup key
  rows.foldlM (step t b x claims stops) init

#print axioms offsets
#print axioms absorbedBefore
end V2.Sound.RO.Exchange.Strict.Sequential

namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

variable {Q : ℕ} (u : User) (e : Fin orderF ≃ F) (D : Geometry M F G)
  (layout : Layout M F G Bytes) (packing : Packing (v2 e) (Game D Record.excluded))
  (p : Payment.Public) (scan : Scan)
local notation "m" => Record.excluded

def openingsAt (x : Bytes) (j : Fin 21) : Bytes × Bytes × Bytes :=
  let o := 12952 + 928*j.val
  ([0x10,0x71] ++ slice x o 512 ++ slice x (o+672) 32,
   [0x10,0xf1] ++ slice x (o+512) 160 ++ slice x (o+704) 32,
   [0x10,0x72] ++ slice x (o+736) 160 ++ slice x (o+896) 32)

def openedBytes (x : Bytes) (a : Attempt D Q) :=
  ∃ order : Fin 21 ≃ Fin 21, ∀ j : Fin 21,
    let i := index D m a.w j
    openingsAt x (order j) = (a.leaves.first i,a.leaves.second i,a.leaves.folded i.1)

def wireFailure (Q : ℕ) (z : Exchange.Trace) :=
  Payment.validate p = some p.toStatement ∧
  ∃ (a : Attempt D Q) (x pubBytes claims : Bytes) (stops : Stops),
    parseProof z a.script x claims stops pubBytes ≠ none ∧
    openedBytes D x a ∧
    (let t := (claim D layout z a).messages
     readG claims 0 = secondOut D m t a.w ∧ readG claims 1 = queryClaim D m t a.w) ∧
    readsProof e D layout packing z a ∧ loses D layout p scan z a

theorem byteOracle (C₀ : Codes D) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => wireFailure e D layout packing p scan Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1/(2:ℚ)^95 ∧ factor * readLimit < R := by
  obtain ⟨h,r⟩ := paymentBound u e D layout packing p scan C₀ bch Q
  refine ⟨le_trans (prob_mono ?_) h,r⟩
  intro y hy
  obtain ⟨p₀,a,_,_,_,_,_,_,_,hr,hx⟩ := occurs.mp hy
  exact occurs.mpr ⟨p₀,a,hr,hx⟩

#print axioms byteOracle
end
end V2.Sound.RO.Exchange.Strict.Sequential
