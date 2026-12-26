import Priv.P9.Expanders

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange Strict.Sequential
open scoped Classical
set_option autoImplicit false

structure Frames where
  proof : Bytes
  claims : Bytes
  stops : Stops

inductive Op where
  | start | reseedAt | absorb (r : ℕ) | readAt (endBytes : Bytes) | skip

def tripleAt (j r : ℕ) : Op :=
  if j = 0 then .absorb r else if j = 1 then .readAt [1] else .readAt [2]

def foldAt (j r : ℕ) : Op :=
  if j = 0 then .absorb r else if j < 3 then .readAt [1,(j-1).toUInt8] else .readAt [2]

def operation (s : Stops) (n : ℕ) : Op :=
  if n = 0 then .start
  else if n < 82 then tripleAt ((n-1)%3) ((n-1)/3)
  else if n = 82 then .absorb 27
  else if h : n < 131 then
    let i : Fin 3 := ⟨(n-83)/16,by omega⟩
    let j := (n-83)%16
    if j ≤ (s.outside i).val then .readAt [1,i.val.toUInt8,j.toUInt8] else .skip
  else if n = 131 then .readAt (2 :: List.ofFn (fun i => (s.outside i).val.toUInt8))
  else if n = 132 then .reseedAt
  else if n = 133 then .absorb 30
  else if n < 192 then .readAt [1,((n-134)/2+1).toUInt8,((n-134)%2).toUInt8]
  else if n = 192 then .readAt [2]
  else if n < 196 then tripleAt (n-193) 31
  else if n < 200 then foldAt (n-196) 32
  else if n < 204 then foldAt (n-200) 33
  else if n = 204 then .absorb 34
  else if n < 221 then
    if (n-205)/2 ≤ s.scan.val then .readAt [if n%2 = 1 then 1 else 2] else .skip
  else if n < 224 then tripleAt (n-221) 35
  else tripleAt ((n-224)%3) (49+(n-224)/3)

def beginAt (n : ℕ) :=
  if n < 82 then n - 1 - (if (n-1)%3 = 2 then 1 else 0)
  else if n = 82 then 81
  else if n ≤ 131 then 82
  else if n ≤ 133 then n-1
  else 133

def middleAt (n : ℕ) :=
  if n ≤ 194 then n-1
  else if n = 195 then 193
  else if n = 196 then 195
  else if n < 200 then 196
  else if n = 200 then 199
  else 200

def endAt (s : Stops) (n : ℕ) :=
  if n = 204 then 203
  else if n < 221 then 204 + 2*((n-205)/2)
  else if n = 221 then 206 + 2*s.scan.val
  else if n < 224 then 221
  else n-1-(if (n-224)%3 = 2 then 1 else 0)

def parentAt (s : Stops) (n : ℕ) :=
  if n ≤ 192 then beginAt n else if n < 204 then middleAt n else endAt s n

theorem backwards (s : Stops) (n : ℕ) (h : n ≠ 0) : parentAt s n < n := by
  unfold parentAt
  split_ifs
  · unfold beginAt; split_ifs <;> omega
  · unfold middleAt; split_ifs <;> omega
  · unfold endAt; split_ifs <;> omega

def rootAt (i : Fin 8) := prior (wire ((i,0),.inr (.inr ⟨0,by decide⟩)))
def fromSlot (s : Stops) (i : CallsAt) :=
  if h : i.2.val = 0 then rootAt i.1 else
    hashAt (i.1,⟨parentAt s i.2.val,(backwards s _ h).trans i.2.isLt⟩)

theorem before (s : Stops) (i : CallsAt) : fromSlot s i < hashAt i := by
  unfold fromSlot
  split
  · exact earlier _ _
  · rename_i h
    exact beforeCall _ _ _ (backwards s _ h)

def initialKey (p : Public) := header ++ List.ofFn p.bytes
theorem initLength (p : Public) : (initialKey p).length = header.length+2037 := by
  rw [initialKey,List.length_append,List.length_ofFn]
attribute [local irreducible] initialKey

def encodeOp (p : Public) (f : Frames) (v : Digest) : Op → Option Bytes
  | .start => some (initialKey p ++ octets v)
  | .reseedAt => some (reseed ++ octets v)
  | .absorb r => (frameBytes f.proof f.claims r).map (octets v ++ ·)
  | .readAt tail => some (octets v ++ tail)
  | .skip => none

def message (p : Public) (f : Fin 8 → Frames) (x : AllWords) (i : CallsAt) :=
  let a := f i.1
  encodeOp p a (x (fromSlot a.stops i)) (operation a.stops i.2.val)

def offset : Op → ℕ
  | .start => header.length+2037
  | .reseedAt => reseed.length
  | _ => 0

theorem recoverOp (p : Public) (f : Frames) (v : Digest) (a : Op) (k : Bytes)
    (h : encodeOp p f v a = some k) : digest k (offset a) = v := by
  have last (s : Bytes) : digest (s ++ octets v) s.length = v := by
    simpa only [List.append_nil] using recover s [] v
  cases a with
  | skip => contradiction
  | start =>
    have hk : initialKey p ++ octets v = k := Option.some.inj h
    have l := last (initialKey p)
    rw [initLength,hk] at l
    exact l
  | reseedAt => rw [encodeOp,Option.some.injEq] at h; subst k; exact last _
  | readAt t => rw [encodeOp,Option.some.injEq] at h; subst k; exact recover [] _ _
  | absorb r =>
    rw [encodeOp,Option.map_eq_some_iff] at h
    obtain ⟨_,_,rfl⟩ := h
    exact recover [] _ _

#print axioms backwards
#print axioms before
#print axioms recoverOp
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
