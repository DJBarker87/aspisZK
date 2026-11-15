/-
F1 (fidelity run, test only). Tests of the external realisations of `AspisX1.FunsExternal`, printed as
`<case>\t<value>` lines. The Rust harness (`f1_host selftest`) prints the same cases from the same seeded
inputs (SplitMix64) through the Rust items; `bin/f1_compare_selftest.py` compares the two files line by line.
Also the FIPS 180-4 example vectors of SHA-256, checked here against their published digests.
Never imported by a proof.
-/
module
public import Aeneas
public import AspisX1.FunsExternal
public import F1.Print
@[expose] public section
open Aeneas Aeneas.Std Result AspisX1

namespace F1.Test

/-- SplitMix64 (the same constants as the Rust harness). -/
structure Rng where
  s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let s := r.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), { s := s })

def Rng.below (r : Rng) (n : Nat) : Nat × Rng :=
  let (x, r) := r.next
  (x.toNat % n, r)

def Rng.bytes (r : Rng) (n : Nat) : ByteArray × Rng := Id.run do
  let mut r := r
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    let (x, r') := r.next
    r := r'
    b := b.push (x.toNat % 256).toUInt8
  return (b, r)

def hexS (s : Slice Std.U8) : String := F1.Pr.hex (F1.bytesOfSlice s)
def hexA {n} (a : Array Std.U8 n) : String := F1.Pr.hex (F1.bytesOfArray a)
def key (b : ByteArray) : solana_pubkey.Pubkey := { bytes := F1.array32OfBytes b }
def pubkeyErr : solana_pubkey.PubkeyError → String
  | .MaxSeedLengthExceeded => "MaxSeedLengthExceeded"
  | .InvalidSeeds => "InvalidSeeds"
  | .IllegalOwner => "IllegalOwner"

def keyResult (r : Result (core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError)) : String :=
  F1.Pr.outcome r (fun x => F1.Pr.rustResult x (fun k => hexA k.bytes) pubkeyErr)

def boolResult (r : Result Bool) : String := F1.Pr.outcome r (fun b => if b then "true" else "false")

def account (lamports : Nat) (lb db : Int) (data : ByteArray) : solana_account_info.AccountInfo :=
  { key := key (ByteArray.mk (List.replicate 32 (7 : UInt8)).toArray), owner := key (ByteArray.mk (List.replicate 32 (9 : UInt8)).toArray),
    lamports := { value := { value := F1.u64 lamports, borrow := lb } },
    data := { value := { value := F1.sliceOfBytes data, borrow := db } },
    rent_epoch := F1.u64 0, is_signer := false, is_writable := true, executable := false }

def fips : List (String × String) := [
  ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
  ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
  ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
   "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
  ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
   "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1")]

def drainIntoIter (fuel : Nat) (it : core.array.iter.IntoIter Std.U32 5#usize) (acc : List String) : List String :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it).match with
    | .ok (some x, it') => drainIntoIter f it' (acc ++ [toString x.val])
    | .ok (none, _) => acc ++ ["None"]
    | _ => acc ++ ["fail"]

/-- Lines `<case>\t<value>`; the Rust harness prints the same cases. -/
def lines : IO (Array String) := do
  let mut out : Array String := #[]
  let mut r : Rng := { s := 0x46314649444c5459 }
  -- FIPS 180-4 examples (checked here) and one million 'a'
  for (m, d) in fips do
    let h := F1.Pr.hex (F1.Sha256.hash m.toUTF8)
    out := out.push s!"fips\t{m.length}\t{h}\t{if h == d then "match" else "MISMATCH"}"
  let million := ByteArray.mk (List.replicate 1000000 (97 : UInt8)).toArray
  let hm := F1.Pr.hex (F1.Sha256.hash million)
  out := out.push s!"fips-million-a\t{hm}\t{if hm == "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0" then "match" else "MISMATCH"}"
  -- hashv on every length 0..=200 of a pattern, split into random parts; and 40 random lengths up to 5000
  for n in [0:201] do
    let msg := ByteArray.mk ((List.range n).map (fun i => (i * 31 + 7).toUInt8)).toArray
    let (k, r1) := r.below 4
    r := r1
    let cut := if n == 0 then 0 else (n * k) / 4
    let parts := F1.sliceOfList [F1.sliceOfBytes (msg.extract 0 cut), F1.sliceOfBytes (msg.extract cut n)]
    let h := F1.Pr.outcome (solana_sha256_hasher.hashv parts) (fun x => hexA x.bytes)
    out := out.push s!"hashv-pattern\t{n}\t{h}"
  for i in [0:40] do
    let (n, r1) := r.below 5000
    let (msg, r2) := r1.bytes n
    r := r2
    let parts := F1.sliceOfList [F1.sliceOfBytes msg]
    out := out.push s!"hashv-random\t{i}\t{n}\t{F1.Pr.outcome (solana_sha256_hasher.hashv parts) (fun x => hexA x.bytes)}"
  -- curve test on random 32-byte strings
  for i in [0:300] do
    let (b, r1) := r.bytes 32
    r := r1
    out := out.push s!"curve\t{i}\t{F1.Pr.hex b}\t{F1.Ed25519.isCurvePoint b}"
  -- create_program_address: seed counts 0..=17, seed lengths 0..=33
  for i in [0:200] do
    let (count, r1) := r.below 18
    r := r1
    let mut seeds : List (Slice Std.U8) := []
    for _ in [0:count] do
      let (len, r2) := r.below 34
      let (len', r3) := r2.below 4
      let (sb, r4) := r3.bytes (if len' == 0 then len else len % 33)
      r := r4
      seeds := seeds ++ [F1.sliceOfBytes sb]
    let (pid, r5) := r.bytes 32
    r := r5
    out := out.push s!"pda\t{i}\t{count}\t{keyResult (solana_pubkey.Pubkey.create_program_address (F1.sliceOfList seeds) (key pid))}"
  -- create_with_seed: seed lengths 0..=34, some owners ending with the PDA marker
  for i in [0:100] do
    let (base, r1) := r.bytes 32
    let (len, r2) := r1.below 35
    let (sb0, r3) := r2.bytes len
    let sb := ByteArray.mk (sb0.toList.map (fun x => (97 + x.toNat % 26).toUInt8)).toArray
    let (ob, r4) := r3.bytes 32
    let (marker, r5) := r4.below 4
    r := r5
    let owner := if marker == 0 then ob.extract 0 11 ++ "ProgramDerivedAddress".toUTF8 else ob
    out := out.push s!"seed\t{i}\t{keyResult (solana_pubkey.Pubkey.create_with_seed (key base) (F1.sliceOfBytes sb) (key owner))}"
  -- from_utf8 on bytes drawn from a set rich in lead and continuation bytes
  let alphabet : List Nat := [0x00, 0x41, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0,
    0xe1, 0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf3, 0xf4, 0xf5, 0xff]
  for i in [0:2000] do
    let (len, r1) := r.below 9
    r := r1
    let mut b := ByteArray.empty
    for _ in [0:len] do
      let (k, r2) := r.below alphabet.length
      r := r2
      b := b.push (alphabet[k]!).toUInt8
    let res := F1.Pr.outcome (core.str.converts.from_utf8 (F1.sliceOfBytes b)) (fun x =>
      F1.Pr.rustResult x (fun _ => "_") (fun e =>
        s!"{e.valid_up_to.val},{match e.error_len with | some l => toString l.val | none => "None"}"))
    out := out.push s!"utf8\t{i}\t{F1.Pr.hex b}\t{res}"
  -- [u8] == [u8; 4], [u8] != [u8; 4], starts_with
  for i in [0:200] do
    let (len, r1) := r.below 6
    let (s, r2) := r1.bytes len
    let (a, r3) := r2.bytes 4
    let (same, r4) := r3.below 3
    r := r4
    let s := if same == 0 then a.extract 0 len else s
    let sl := F1.sliceOfBytes s
    let ar : Array Std.U8 4#usize := F1.arrayOfList 4#usize (a.toList.map (fun x => F1.u8 x.toNat)) (F1.u8 0)
    out := out.push s!"arreq\t{i}\t{boolResult (Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 sl ar)}\t{boolResult (Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 sl ar)}\t{boolResult (Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 sl ar)}"
    let (nl, r5) := r.below 6
    r := r5
    out := out.push s!"startswith\t{i}\t{boolResult (core.slice.Slice.starts_with core.cmp.PartialEqU8 (F1.sliceOfBytes a) (F1.sliceOfBytes (if same == 1 then a.extract 0 nl else s)))}"
  -- bpf_loader_upgradeable::id
  out := out.push s!"bpf-loader-upgradeable\t{F1.Pr.outcome solana_sdk_ids.bpf_loader_upgradeable.id (fun k => hexA k.bytes)}"
  -- From<PubkeyError> for ProgramError
  for e in [solana_pubkey.PubkeyError.MaxSeedLengthExceeded, .InvalidSeeds, .IllegalOwner] do
    out := out.push s!"from-pubkey-error\t{pubkeyErr e}\t{F1.Pr.outcome (solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from e) F1.Pr.programError}"
  -- try_lamports / try_borrow_data with the lamports or data handle borrowed (flag < 0: mutably; > 0: shared)
  for (lb, db) in [((0 : Int), (0 : Int)), (-1, 0), (0, -1), (1, 1)] do
    let a := account 4242 lb db "xyz".toUTF8
    let tl := F1.Pr.outcome (solana_account_info.AccountInfo.try_lamports a) (fun x => F1.Pr.rustResult x (fun v => toString v.val) F1.Pr.programError)
    let td := F1.Pr.outcome (solana_account_info.AccountInfo.try_borrow_data a) (fun x => F1.Pr.rustResult x.1 (fun v => hexS v.value) F1.Pr.programError)
    out := out.push s!"account\t{lb}\t{db}\t{tl}\t{td}"
  -- the two write boundaries by their byte contract (the functions the realisations call; the realisations
  -- add only the F1REC record): result, then the account's lamports and data after both calls
  for (lb, db) in [((0 : Int), (0 : Int)), (-1, 0), (0, -1), (1, 1)] do
    let a := account 4242 lb db "xyz".toUTF8
    let (rl, el) := F1.Ext.writeLamportsContract a (F1.u64 77)
    let (rz, ez) := F1.Ext.writeZeroContract a
    let wl := F1.Pr.rustResult rl (fun _ => "()") F1.Pr.programError
    let wz := F1.Pr.rustResult rz (fun _ => "()") F1.Pr.programError
    let lam := if el.ok then el.value else 4242
    let dat := if ez.ok then "000000" else F1.Pr.hex "xyz".toUTF8
    -- the realisations themselves return the same results
    let wl' := F1.Pr.outcome (r1_pool_adapter.write_lamports a (F1.u64 77)) (fun x => F1.Pr.rustResult x (fun _ => "()") F1.Pr.programError)
    let wz' := F1.Pr.outcome (r1_pool_adapter.write_zero_data a) (fun x => F1.Pr.rustResult x (fun _ => "()") F1.Pr.programError)
    out := out.push s!"write\t{lb}\t{db}\t{wl}\t{wz}\t{lam}\t{dat}"
    out := out.push s!"write-realisation\t{lb}\t{db}\t{wl'}\t{wz'}"
  -- try_reserve_exact, into_boxed_slice, Box<[T; N]>::try_from
  for n in [0, 10, 1000000, 9223372036854775808, 18446744073709551615] do
    out := out.push s!"try-reserve-exact\t{n}\t{F1.Pr.outcome (alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new Std.U8) (F1.usize n)) (fun x => F1.Pr.rustResult x.1 (fun _ => "()") (fun e => match e with | .CapacityOverflow => "CapacityOverflow" | .AllocError => "AllocError"))}"
  for n in [0, 2, 3, 4] do
    let v : alloc.vec.Vec Std.U8 := { slice := F1.sliceOfBytes (ByteArray.mk ((List.range n).map (·.toUInt8)).toArray) }
    let rb : Result (core.result.Result (Array Std.U8 3#usize) (Slice Std.U8)) := do
      let s ← alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize s
    out := out.push s!"box-try-from\t{n}\t{F1.Pr.outcome rb (fun x => F1.Pr.rustResult x hexA hexS)}"
  -- array map, any over a slice iterator, array IntoIter, unwrap_or_else, Option eq/branch/copied, first
  let inc : core.ops.function.FnMut Unit Std.U32 Std.U32 :=
    { FnOnceInst := { call_once := fun _ x => ok (F1.u32 (x.val * 3 + 1)) },
      call_mut := fun st x => ok (F1.u32 (x.val * 3 + 1), st) }
  let arr : Array Std.U32 5#usize := F1.arrayOfList 5#usize [F1.u32 1, F1.u32 2, F1.u32 3, F1.u32 4, F1.u32 4294967295] (F1.u32 0)
  out := out.push s!"array-map\t{F1.Pr.outcome (core.array.Array.map inc arr ()) (fun a => String.intercalate "," (a.val.map (fun x => toString x.val)))}"
  let big : core.ops.function.FnMut Nat Std.U8 Bool :=
    { FnOnceInst := { call_once := fun _ x => ok (x.val > 200) },
      call_mut := fun st x => ok (x.val > 200, st + 1) }
  for i in [0:20] do
    let (len, r1) := r.below 8
    let (b, r2) := r1.bytes len
    r := r2
    let it : core.slice.iter.Iter Std.U8 := { slice := F1.sliceOfBytes b, i := 0 }
    out := out.push s!"slice-any\t{i}\t{F1.Pr.hex b}\t{F1.Pr.outcome (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any big it 0) (fun x => s!"{x.1},{x.2.i}")}"
  let itr := (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter arr).match
  match itr with
  | .ok it0 => out := out.push s!"array-into-iter\t{String.intercalate "," (drainIntoIter 7 it0 [])}"
  | _ => out := out.push "array-into-iter\tfail"
  let onErr : core.ops.function.FnOnce Std.U32 Std.U8 Std.U32 := { call_once := fun st e => ok (F1.u32 (st.val + e.val)) }
  out := out.push s!"unwrap-or-else\t{F1.Pr.outcome (core.result.Result.unwrap_or_else onErr (.Ok (F1.u32 5)) (F1.u32 100)) (fun x => toString x.val)}\t{F1.Pr.outcome (core.result.Result.unwrap_or_else onErr (.Err (F1.u8 6)) (F1.u32 100)) (fun x => toString x.val)}"
  let oeq := fun (a b : Option Std.U8) => boolResult (core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 a b)
  out := out.push s!"option-eq\t{oeq none none}\t{oeq (some (F1.u8 1)) none}\t{oeq (some (F1.u8 1)) (some (F1.u8 1))}\t{oeq (some (F1.u8 1)) (some (F1.u8 2))}"
  let br := fun (o : Option Std.U8) => F1.Pr.outcome (core.option.Option.Insts.CoreOpsTry_traitTry.branch o)
    (fun c => match c with | .Continue v => s!"Continue({v.val})" | .Break _ => "Break(None)")
  out := out.push s!"option-branch\t{br (some (F1.u8 9))}\t{br none}"
  out := out.push s!"slice-first\t{F1.Pr.outcome (core.slice.Slice.first (F1.sliceOfBytes "AB".toUTF8)) (fun o => match o with | some v => toString v.val | none => "None")}\t{F1.Pr.outcome (core.slice.Slice.first (F1.sliceOfBytes ByteArray.empty)) (fun o => match o with | some v => toString v.val | none => "None")}"
  return out

end F1.Test
