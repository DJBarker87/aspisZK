import AspisV2.Funs

open Aeneas Aeneas.Std AspisV2 aspis_core.field.quintic aspis_r1_cost_probe.f5w24_one_tx

abbrev Digest := Array U8 32#usize
abbrev Table := _root_.Std.HashMap ByteArray (Nat × Digest)

def bytesOf (xs : List U8) : ByteArray := (xs.map (fun x => x.val.toUInt8)).toByteArray

def word (b : ByteArray) (i : Nat) : Nat :=
  (List.range 4).foldl (fun n j => n + b[i+j]!.toNat * 256^j) 0

def words (b : ByteArray) (pos : Nat) (n : Usize) : Array U32 n :=
  Array.make n ((List.range n.val).map fun i => ⟨BitVec.ofNat 32 (word b (pos+4*i))⟩) (by simp)

def encode (xs : List U32) : ByteArray :=
  (xs.flatMap fun x => (List.range 4).map fun j => (x.val / 256^j).toUInt8).toByteArray

def octets (b : ByteArray) (pos : Nat) (n : Usize) : Array U8 n :=
  Array.make n ((List.range n.val).map fun i => ⟨b[pos+i]!.toBitVec⟩) (by simp)

def nodes (b : ByteArray) (p : Nat) : Array PrefixedNode 21#usize :=
  Array.make 21#usize ((List.range 21).map fun i => octets b (p+40*i) 40#usize)
    (by rw [List.length_map, List.length_range]; rfl)

def unwrap {α} (x : Result α) : IO α := do
  match x.match with
  | .ok v => return v
  | _ => throw (IO.userError "unexpected Aeneas effect")

def fields : IO Unit := do
  let data ← IO.FS.readBinFile "field.bin"
  let out ← IO.FS.Handle.mk "lean.field" .write
  for i in [:data.size/20] do
    let x := words data (20*i) 5#usize
    match ← unwrap (inv_f x) with
    | none => out.write (ByteArray.mk #[0])
    | some y => out.write ((ByteArray.mk #[1]) ++ encode y.val)
    match ← unwrap (circle_point_from_param_f x) with
    | none => out.write (ByteArray.mk #[0])
    | some pt => out.write ((ByteArray.mk #[1]) ++ encode (pt.x.val ++ pt.y.val))

-- Look up the complete parent request. Order is observed separately at evaluation.
def lookup (i : Nat) (table : Table) (parts : Slice (Slice U8)) : Result Digest :=
  match parts.val with
  | [l,r] =>
    if l.val.length == 34 && r.val.length == 32 then
      match table[bytesOf (l.val ++ r.val)]? with
      | some (j,d) => dbgTrace s!"H {i} {j}" (fun _ => .ok d)
      | none => .div
    else .div
  | _ => .div

def oracle (i : Nat) (table : Table) : aspis_core.digest.Digest32 U8 :=
  ⟨core.marker.CopyU8, fun _ => lookup i table, fun _ parts _ => lookup i table parts⟩

def verdict (v : core.result.Result Unit aspis_r1_cost_probe.verifier.Error) : IO UInt8 := do
  match v with
  | .Ok _ => return 8
  | .Err .Parse => return 0
  | .Err .Merkle => return 4
  | _ => throw (IO.userError "unexpected verifier error")

def trees : IO Unit := do
  let data ← IO.FS.readBinFile "tree.bin"
  let sha ← IO.FS.readBinFile "vm.sha"
  let out ← IO.FS.Handle.mk "lean.tree" .write
  let mut pos := 0
  let mut off := 0
  let mut i := 0
  while pos < data.size do
    let count := word sha off
    off := off+4
    let mut table : Table := {}
    for j in [:count] do
      let key := sha.extract off (off+66)
      if table.contains key then throw (IO.userError "duplicate fixture request")
      table := table.insert key (j, octets sha (off+66) 32#usize)
      off := off+98
    let k := data[pos]!.toNat
    let n : Usize := ⟨BitVec.ofNat _ data[pos+1]!.toNat⟩
    let ix := words data (pos+2) 21#usize
    let root := octets data (pos+86) 32#usize
    let buf := pos+86+32*k
    let slot := buf+840*k
    let h := oracle i table
    if k == 1 then
      let (v, ids, a) ← unwrap (verify_parents_prefixed_f5 h 0#u8 root ix (nodes data buf)
        n (octets data slot 9824#usize).to_slice)
      out.write ((ByteArray.mk #[← verdict v]) ++ encode ids.val ++ bytesOf (a.val.flatMap Array.val))
      pos := slot+9824
    else
      let (v, ids, a, b) ← unwrap (verify_parents_pair_prefixed_f5 h 0#u8 root
        (octets data (pos+118) 32#usize) ix (nodes data buf) (nodes data (buf+840)) n
        (octets data slot 11104#usize).to_slice (octets data (slot+11104) 11104#usize).to_slice)
      out.write ((ByteArray.mk #[← verdict v]) ++ encode ids.val ++
        bytesOf ((a.val ++ b.val).flatMap Array.val))
      pos := slot+22208
    i := i+1
  unless off == sha.size && pos == data.size do throw (IO.userError "trailing data")

def main : IO Unit := do
  fields
  trees
