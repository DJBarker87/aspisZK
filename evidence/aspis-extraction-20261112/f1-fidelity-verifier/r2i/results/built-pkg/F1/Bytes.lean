/-
F1 (fidelity run, test only). Conversions between Lean byte arrays and the Aeneas library's `U8`, `Slice` and
`Array` values, used by the test realisations and the driver. Never imported by a proof.
-/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace F1

def u8 (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩
def u32 (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
def u64 (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩
def usize (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩
def i64 (n : Int) : Std.I64 := ⟨BitVec.ofInt 64 n⟩

def sliceOfList {α : Type u} (l : List α) : Slice α :=
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.new α

def bytesOfList (l : List Std.U8) : ByteArray :=
  l.foldl (fun acc x => acc.push (UInt8.ofNat x.val)) (ByteArray.emptyWithCapacity l.length)

def bytesOfSlice (s : Slice Std.U8) : ByteArray := bytesOfList s.val

def sliceOfBytes (b : ByteArray) : Slice Std.U8 := sliceOfList (b.toList.map (fun x => u8 x.toNat))

def arrayOfList {α : Type u} (n : Std.Usize) (l : List α) (dflt : α) : Array α n :=
  let l' := (l ++ List.replicate n.val dflt).take n.val
  if h : l'.length = n.val then Array.from l' h else Array.from (List.replicate n.val dflt) (by simp)

def array32OfBytes (b : ByteArray) : Array Std.U8 32#usize :=
  arrayOfList 32#usize (b.toList.map (fun x => u8 x.toNat)) (u8 0)

def bytesOfArray {n : Std.Usize} (a : Array Std.U8 n) : ByteArray := bytesOfList a.val

/-- UTF-8 text of a Rust `str` (lossless for the ASCII the program logs; other bytes are shown escaped). -/
def textOfBytes (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => b.foldl (fun s x => s ++ s!"\\x{x.toNat}") ""

end F1
