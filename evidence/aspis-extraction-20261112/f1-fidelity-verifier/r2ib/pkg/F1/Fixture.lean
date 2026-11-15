/-
F1 (fidelity run, test only). Reader of the binary fixtures written by `fixtures/f1_fixtures.py` (program-level
inputs from the recorded devnet transactions) and by the Rust harness `f1_host gen-verify` (verify-level inputs:
the payment statement and a packed proof). All integers little-endian. Never imported by a proof.

Program fixture "F1PX", version 1:
  program_id[32]; n u32; n accounts of
    key[32] owner[32] lamports u64 rent_epoch u64 is_signer u8 is_writable u8 executable u8
    lamports_borrow i8 data_borrow i8 data_len u32 data[data_len];
  instruction data: len u32, bytes.
Verify fixture "F1VX", version 1:
  tag u8 (0 transfer, 1 withdrawal); the payment public in declaration order (M31 as u32); the late statement
  (live snapshot, candidate afterstate) in declaration order; proof: len u32, bytes.
-/
module
public import Aeneas
public import AspisX1.Types
public import F1.Bytes
@[expose] public section
open Aeneas Aeneas.Std AspisX1

namespace F1.Fx

structure Rd where
  b : ByteArray
  pos : Nat

abbrev M := StateT Rd (Except String)

def byte : M Nat := do
  let r ← get
  if r.pos < r.b.size then
    set { r with pos := r.pos + 1 }
    return (r.b.get! r.pos).toNat
  else throw s!"fixture truncated at {r.pos}"

def bytes (n : Nat) : M ByteArray := do
  let r ← get
  if r.pos + n ≤ r.b.size then
    set { r with pos := r.pos + n }
    return r.b.extract r.pos (r.pos + n)
  else throw s!"fixture truncated at {r.pos} (need {n})"

def le (n : Nat) : M Nat := do
  let bs ← bytes n
  return (List.range n).foldl (fun acc i => acc + (bs.get! i).toNat * 2 ^ (8 * i)) 0

def i8v : M Int := do
  let v ← byte
  return if v ≥ 128 then (v : Int) - 256 else v

def magic (m : String) : M Unit := do
  let bs ← bytes 4
  if bs.toList != m.toUTF8.toList then throw s!"bad magic, expected {m}"
  let v ← le 4
  if v != 1 then throw s!"unsupported fixture version {v}"

def key : M solana_pubkey.Pubkey := do
  let b ← bytes 32
  return { bytes := F1.array32OfBytes b }

def arr32 : M (Array Std.U8 32#usize) := do
  let b ← bytes 32
  return F1.array32OfBytes b

def m31 : M aspis_core.field.M31 := do
  let v ← le 4
  return F1.u32 v

def digest : M (Array aspis_core.field.M31 8#usize) := do
  let mut l : List aspis_core.field.M31 := []
  for _ in [0:8] do
    l := l ++ [← m31]
  return F1.arrayOfList 8#usize l (F1.u32 0)

def frontier : M (Array (Array aspis_core.field.M31 8#usize) 20#usize) := do
  let mut l : List (Array aspis_core.field.M31 8#usize) := []
  for _ in [0:20] do
    l := l ++ [← digest]
  return F1.arrayOfList 20#usize l (F1.arrayOfList 8#usize [] (F1.u32 0))

structure ProgramInput where
  programId : solana_pubkey.Pubkey
  accounts : List solana_account_info.AccountInfo
  data : ByteArray

def account : M solana_account_info.AccountInfo := do
  let k ← key
  let o ← key
  let lamports ← le 8
  let rent ← le 8
  let signer ← byte
  let writable ← byte
  let exec ← byte
  let lb ← i8v
  let db ← i8v
  let n ← le 4
  let d ← bytes n
  return {
    key := k, owner := o, rent_epoch := F1.u64 rent,
    lamports := { value := { value := F1.u64 lamports, borrow := lb } },
    data := { value := { value := F1.sliceOfBytes d, borrow := db } },
    is_signer := signer != 0, is_writable := writable != 0, executable := exec != 0 }

def programInput : M ProgramInput := do
  magic "F1PX"
  let pid ← key
  let n ← le 4
  let mut accs : List solana_account_info.AccountInfo := []
  for _ in [0:n] do
    accs := accs ++ [← account]
  let dn ← le 4
  let d ← bytes dn
  return { programId := pid, accounts := accs, data := d }

structure VerifyInput where
  stmt : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public
  proof : ByteArray

def late : M aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1 := do
  let pool ← arr32
  let dd ← arr32
  let seq ← le 8
  let npi ← le 8
  let root ← digest
  let fr ← frontier
  let anpi ← le 8
  let aroot ← digest
  let afr ← frontier
  return {
    live_snapshot := { pool := pool, deployment_domain := dd, sequence := F1.u64 seq,
                       next_pair_index := F1.u64 npi, current_root := root, frontier := fr },
    candidate_afterstate := { next_pair_index := F1.u64 anpi, next_root := aroot, next_frontier := afr } }

def verifyInput : M VerifyInput := do
  magic "F1VX"
  let tag ← byte
  let pool ← arr32
  let dd ← arr32
  let aseq ← le 8
  let aroot ← digest
  let nul ← digest
  let asset ← m31
  if tag == 0 then
    let rc ← digest
    let cc ← digest
    let lt ← late
    let pn ← le 4
    let pr ← bytes pn
    return { stmt := .Transfer
               { pool := pool, deployment_domain := dd, anchor_sequence := F1.u64 aseq, anchor_root := aroot,
                 nullifier := nul, asset_id := asset, recipient_commitment := rc, change_commitment := cc } lt,
             proof := pr }
  else if tag == 1 then
    let amount ← le 4
    let dest ← arr32
    let cc ← digest
    let lt ← late
    let pn ← le 4
    let pr ← bytes pn
    return { stmt := .Withdrawal
               { pool := pool, deployment_domain := dd, anchor_sequence := F1.u64 aseq, anchor_root := aroot,
                 nullifier := nul, asset_id := asset, amount := F1.u32 amount, destination_token_account := dest,
                 change_commitment := cc } lt,
             proof := pr }
  else throw s!"bad statement tag {tag}"

def run {α} (m : M α) (b : ByteArray) : Except String α := do
  let (a, r) ← m.run { b := b, pos := 0 }
  if r.pos != b.size then throw s!"fixture has {b.size - r.pos} trailing bytes"
  return a

end F1.Fx
