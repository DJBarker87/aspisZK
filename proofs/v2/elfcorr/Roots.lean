import AspisV2.Funs

namespace ElfCorr.Roots
open Aeneas Aeneas.Std AspisV2

-- Each triple loads two words and jumps to the local exit on inequality.
-- An address denotes a base register and a signed byte displacement.
abbrev Address := Nat × Int
abbrev Pair := Address × Address
abbrev Memory := Nat → Int → List U8

def disp (w : Nat) : Int := (BitVec.ofNat 16 (w / 65536)).toInt
def dst (w : Nat) := w / 256 % 16
def src (w : Nat) := w / 4096 % 16

def decode (exit : Nat) (first : Bool) : Nat → List Nat → Option (List Pair)
  | _, [] => some []
  | pc, a :: b :: j :: tail => do
    -- The only clobbered registers are r1 and r2. Only the first
    -- triple may read either of their entry values as a pointer.
    guard (a % 256 == 0x79 && b % 256 == 0x79 && j % 256 == 0x5d)
    guard (dst a == src j && dst b == dst j && dst a != dst b)
    guard (dst a + dst b == 3 && dst a != 0 && dst b != 0)
    guard (src a > 2 && (src b > 2 || (first && src b == dst b)))
    guard ((pc : Int) + 24 + 8 * disp j == exit)
    let rest ← decode exit false (pc+24) tail
    return ((src a, disp a), (src b, disp b)) :: rest
  | _, _ => none

def single := [0x4279, 0x1179, 0xfe5c215d,
               0x84179, 0x103279, 0xfe59125d,
               0x104179, 0x183279, 0xfe56125d,
               0x184179, 0x203279, 0xfe53125d]
def left := [0x3179, 0xf3b0a279, 0xfd77125d,
             0x83179, 0xf3b8a279, 0xfd74125d,
             0x103179, 0xf3c0a279, 0xfd71125d,
             0x183179, 0xf3c8a279, 0xfd6e125d]
def right := [0x3179, 0xf068a279, 0xfd6a125d,
              0x83179, 0xf070a279, 0xfd67125d,
              0x103179, 0xf078a279, 0xfd64125d,
              0x183179, 0xf080a279, 0xfd61125d]

def folded : List Pair :=
  [((4,0),(1,0)), ((4,8),(3,16)), ((4,16),(3,24)), ((4,24),(3,32))]
def paired (base : Int) : List Pair :=
  [((3,0),(10,base)), ((3,8),(10,base+8)), ((3,16),(10,base+16)), ((3,24),(10,base+24))]

theorem root_blocks :
    decode 0x8758 true 0x9460 single = some folded ∧
    decode 0xa5b8 true 0xb9e8 left = some (paired (-0xc50)) ∧
    decode 0xa5b8 true 0xba50 right = some (paired (-0xf98)) := by
  exact ⟨rfl, rfl, rfl⟩

def read (m : Memory) (a : Address) := m a.1 a.2

def jumps (m : Memory) (ps : List Pair) :=
  ps.any fun p => decide (read m p.1 ≠ read m p.2)

private theorem jumps_iff (m : Memory) (ps : List Pair)
    (size : ∀ a, (read m a).length = 8) :
    jumps m ps = false ↔
      ps.flatMap (fun p => read m p.1) = ps.flatMap (fun p => read m p.2) := by
  induction ps with
  | nil => simp [jumps]
  | cons p ps ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    have sz : (read m p.1).length = (read m p.2).length := by rw [size, size]
    change ((decide (read m p.1 ≠ read m p.2) || jumps m ps) = false) ↔ _
    rw [Bool.or_eq_false_iff, ih]
    simp only [decide_eq_false_iff_not, not_not]
    exact ⟨fun e => by rw [e.1, e.2], fun e => List.append_inj e sz⟩

-- As in refine/LibraryLaws.lean, specialise the Aeneas library law to bytes.
theorem root_comparison (m : Memory) (ps : List Pair)
    (exit pc : Nat) (code : List Nat) (layout : decode exit true pc code = some ps)
    (size : ∀ a, (read m a).length = 8)
    (s : Slice U8) (r : Array U8 32#usize)
    (root : ps.flatMap (fun p => read m p.1) = r.val)
    (got : ps.flatMap (fun p => read m p.2) = s.val) :
    ∃ jump, (decode exit true pc code).map (jumps m) = some jump ∧
      core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8) s r =
      Result.ok jump := by
  refine ⟨jumps m ps, by rw [layout]; rfl, ?_⟩
  have eq := jumps_iff m ps size
  rw [root, got] at eq
  have h := core.slice.cmp.PartialEqSlice.ne_homo_spec core.cmp.PartialEqU8 s r.to_slice
    (by intro x y; simp [core.cmp.impls.PartialEqU8.ne])
  change Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s r = _
  unfold Slice.Insts.CoreCmpPartialEqArray.ne
  cases e : core.slice.cmp.PartialEqSlice.ne core.cmp.PartialEqU8 s r.to_slice <;>
    rw [e] at h <;> simp [Slice.eq_iff] at h
  rename_i b
  cases b <;> cases j : jumps m ps <;> try rfl
  · have ne : s.val ≠ r.val := fun e => by
      have f := eq.mpr e.symm
      rw [j] at f
      contradiction
    exact False.elim (Bool.false_ne_true (h.mpr ne))
  · exact False.elim ((h.mp rfl) (eq.mp j).symm)

#print axioms root_blocks
#print axioms root_comparison
end ElfCorr.Roots
