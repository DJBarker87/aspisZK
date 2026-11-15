/-
F1 (round 2h rerun, test only). A differential test of the rewritten `QueryScan::scan` (aspis-core
r0_transcript.rs:202, a counted while loop since round 2h) through its one caller on the verifier path,
`queries_from_pairs` (r0_transcript.rs:305), which the emission keeps (Funs.lean `aspis_core.r0_transcript.
queries_from_pairs`). Crafted blocks drive every branch of the scan reachable from that caller; the Rust harness
(`f1_host scan`) prints the same cases through `aspis_core::r0_transcript::queries_from_pairs`. Candidates are the
low 18 bits of each little-endian 32-bit word of a block (`query_words`).
Cases: 40 random block sets (22 reached inside block 2 or 3: the early return); duplicates inside and across
blocks (the rejection branch); 22 reached at the last word of a block (detected at word 0 of the next block); 22
reached at draw 64 (no early return); fewer than 22 after 64 draws (`DrawLimitExhausted`); every word equal.
Never imported by a proof.
-/
module
public import Aeneas
public import AspisX1.Funs
public import F1.Print
public import F1.SelfTest
@[expose] public section
open Aeneas Aeneas.Std Result AspisX1

namespace F1.Scan

/-- One block from eight candidate words (each written as a little-endian u32; `hi` sets bits above 18 so that
    the masking of `query_words` is exercised). -/
def blockOf (ws : List Nat) (hi : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for w in ws do
    let v := (w % 262144) + (hi % 16384) * 262144
    for i in [0:4] do
      b := b.push ((v / 2 ^ (8 * i)) % 256).toUInt8
  return b

def advanceOf (k : Nat) : ByteArray := ByteArray.mk ((List.range 32).map (fun i => (k * 37 + i).toUInt8)).toArray

/-- The case list: name and eight blocks of eight words. -/
def cases : List (String × List (List Nat)) := Id.run do
  let mut out : List (String × List (List Nat)) := []
  let mut r : F1.Test.Rng := { s := 0x5343414e32484e31 }
  for c in [0:40] do
    let mut bl : List (List Nat) := []
    for _ in [0:8] do
      let mut ws : List Nat := []
      for _ in [0:8] do
        let (x, r') := r.below 262144
        r := r'
        ws := ws ++ [x]
      bl := bl ++ [ws]
    out := out ++ [(s!"random-{c}", bl)]
  let seq := fun (a n : Nat) => (List.range n).map (· + a)
  -- duplicates inside block 0 and across blocks 0 and 1
  out := out ++ [("dup-inside", [[5, 5, 6, 7, 5, 8, 9, 10]] ++ [seq 100 8, seq 200 8, seq 300 8, seq 400 8, seq 500 8, seq 600 8, seq 700 8])]
  out := out ++ [("dup-across", [seq 10 8, [10, 11, 30, 31, 32, 33, 34, 35], seq 40 8, seq 50 8, seq 60 8, seq 70 8, seq 80 8, seq 90 8])]
  -- 22 at word 6 of block 2 (early return at word 7)
  out := out ++ [("early-word7", [seq 0 8, seq 8 8, seq 16 8, seq 24 8, seq 32 8, seq 40 8, seq 48 8, seq 56 8])]
  -- 22 at the last word of block 2: detected at word 0 of block 3
  out := out ++ [("last-word", [seq 0 8, seq 8 8, [16, 17, 18, 19, 16, 17, 20, 21], seq 24 8, seq 32 8, seq 40 8, seq 48 8, seq 56 8])]
  -- 22 reached exactly at draw 64 (block 7, word 8): 42 duplicates first
  out := out ++ [("draw-64", [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 2, 3, 4, 5], seq 6 8, seq 14 8])]
  -- 21 accepted after 64 draws
  out := out ++ [("exhausted-21", [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 2, 3, 4], seq 5 8, seq 13 8])]
  out := out ++ [("all-equal", List.replicate 8 [7, 7, 7, 7, 7, 7, 7, 7])]
  return out

def errStr : aspis_core.transcript.QuerySampleError → String
  | .BoundNotPowerOfTwo b => s!"BoundNotPowerOfTwo {b.val}"
  | .CountExceedsBound c b => s!"CountExceedsBound {c.val} {b.val}"
  | .DrawLimitExhausted a m => s!"DrawLimitExhausted {a.val} {m.val}"

def line (nm : String) (bl : List (List Nat)) (ci : Nat) : String :=
  let blocks := F1.arrayOfList 8#usize (bl.map (fun ws => F1.array32OfBytes (blockOf ws (ci + 3)))) (F1.array32OfBytes (ByteArray.mk (List.replicate 32 0).toArray))
  let advances := F1.arrayOfList 8#usize ((List.range 8).map (fun k => F1.array32OfBytes (advanceOf k))) (F1.array32OfBytes (ByteArray.mk (List.replicate 32 0).toArray))
  let res := F1.Pr.outcome (aspis_core.r0_transcript.queries_from_pairs blocks advances) (fun x =>
    match x with
    | .Ok (q, st) => s!"Ok({String.intercalate "," (q.val.map (fun v => toString v.val))};{F1.Pr.hex (F1.bytesOfArray st)})"
    | .Err e => s!"Err({errStr e})")
  s!"scan\t{nm}\t{res}"

def lines : List String := Id.run do
  let mut out : List String := []
  let mut ci := 0
  for (nm, bl) in cases do
    out := out ++ [line nm bl ci]
    ci := ci + 1
  return out

end F1.Scan
