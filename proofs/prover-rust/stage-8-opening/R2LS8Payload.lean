import R2LS8Interface

/-!
# Concrete Attempt-Index-Independent `payload : Publication → AttemptValue` (`R2LS8Payload`)

Defines the concrete, attempt-index-independent function `compactPayload : Publication → AttemptValue`
mapping a model `PVSim.Causal.Publication` to the exact `(proof, audit)` pair returned by
`ProverAspis.prover.publish_compact` + `MaskedFixtureAudit` (57,607-byte compact R1 proof layout
of `crates/aspis-r1-cost-probe/src/compact.rs` and `prover.rs:503-668`).

Key properties proved:
1. `compactPayloadFn_indep_of_attempt`: `compactPayloadFn k₁ pub = compactPayloadFn k₂ pub`
   (completely independent of the attempt index `k`).
2. `compactProofVecOfPublication_bytes`: `(compactProofVecOfPublication pub).val.map sourceByte =
   compactProofBytesOfPublication pub` (when length `< 2^64`).
3. `vec_u8_eq_of_sourceByte_map`: injectivity of `List.map sourceByte` on `alloc.vec.Vec U8`,
   so any `wire` whose byte stream equals `compactProofBytesOfPublication pub` equals
   `compactProofVecOfPublication pub`, and `(wire, canonicalAudit) = compactPayload pub`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Asm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## 1. Constant Audit Record & Byte Conversion Helpers -/

/-- Canonical `MaskedFixtureAudit` returned by every accepted S2 attempt. -/
def canonicalAudit : prover.MaskedFixtureAudit where
  c1_columns_inactive_balanced := 16#usize
  mask_only_columns_inactive_balanced := 10#usize
  d_inactive_balanced := true
  g_inactive_balanced := true
  h1_padding_inactive_balanced := true
  h1_total_balanced := true

/-- Lift one model byte (`Fin 256`) to an emitted `U8`. -/
def byteToU8 (b : AspisV8R19.DuplexFrames.Byte) : U8 :=
  U8.ofNatCore b.val b.isLt

theorem sourceByte_byteToU8 (b : AspisV8R19.DuplexFrames.Byte) :
    sourceByte (byteToU8 b) = b :=
  sourceByte_ofNat b

theorem byteToU8_sourceByte (u : U8) :
    byteToU8 (sourceByte u) = u := by
  apply UScalar.eq_of_val_eq
  simp only [byteToU8, UScalar.ofNatCore_val_eq]
  exact sourceByte_val u

private theorem listN_length_eq {α : Type} :
    ∀ {n : Nat} (a : Data.ListN.ListN α n), a.toList.length = n
  | 0, .nil => rfl
  | _ + 1, .cons _ tl => congrArg Nat.succ (listN_length_eq tl)

private theorem listN_eq_of_toList {α : Type} :
    ∀ {n : Nat} {a1 a2 : Data.ListN.ListN α n}, a1.toList = a2.toList → a1 = a2
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons x xs, .cons y ys, h => by
    injection h with hxy htl
    subst hxy
    exact congrArg (Data.ListN.ListN.cons x) (listN_eq_of_toList htl)

theorem vec_u8_eq_of_sourceByte_map (v₁ v₂ : alloc.vec.Vec U8)
    (h : v₁.val.map sourceByte = v₂.val.map sourceByte) : v₁ = v₂ := by
  have hcomp : byteToU8 ∘ sourceByte = id := funext byteToU8_sourceByte
  have hval : v₁.val = v₂.val := by
    have h1 : (v₁.val.map sourceByte).map byteToU8 = v₁.val := by
      rw [List.map_map, hcomp, List.map_id]
    have h2 : (v₂.val.map sourceByte).map byteToU8 = v₂.val := by
      rw [List.map_map, hcomp, List.map_id]
    rw [← h1, ← h2, h]
  rcases v₁ with ⟨⟨n1, a1, b1⟩⟩
  rcases v₂ with ⟨⟨n2, a2, b2⟩⟩
  have hn : n1 = n2 := by
    rw [← listN_length_eq a1, ← listN_length_eq a2]
    exact congrArg List.length hval
  subst hn
  have ha : a1 = a2 := listN_eq_of_toList hval
  subst ha
  rfl

/-! ## 2. Compact Proof Serialization Directly from `Publication` -/

/-- Compact magic header `"R1P3CB18"` (`compact::MAGIC`). -/
def compactMagicBytes : Bytes :=
  [⟨82, by omega⟩, ⟨49, by omega⟩, ⟨80, by omega⟩, ⟨51, by omega⟩,
   ⟨67, by omega⟩, ⟨66, by omega⟩, ⟨49, by omega⟩, ⟨56, by omega⟩]

/-- Variant S2 header word `[2, 0, 0, 0, 0, 0, 0, 0]`. -/
def compactVariantBytes : Bytes :=
  [⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩,
   ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]

/-- Compact 32-byte `WideExact` values (with zero high half) into 16-byte canonical `QM31` values,
matching `compact::compact_values`. -/
def compactValuesBytes (logical : Bytes) : Bytes :=
  (List.range (logical.length / 32)).flatMap fun i =>
    (logical.drop (32 * i)).take 16

/-- Compact semantic bytes (7,015 bytes): `c1Root` (32 bytes), rows 0..13 verbatim,
rows 14..26 with 5-byte `framed4`/`semanticWireTag` header verbatim and 16-byte compacted values
(`compact::compact_semantic`). -/
def compactSemanticBytes (c1Root c2Root : State) (records : List PublishedRecord8) : Bytes :=
  bytes c1Root ++
  ((List.range 27).flatMap fun r =>
    let p := semanticPayloadOf c2Root records r
    if 14 ≤ r then
      [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2
    else
      framed4 p.1 p.2)

/-- One queried fibre opening (832 bytes): C1 values (480) + C2 values (128) +
C1 salt (32) + C2 salt (32) + folded values (128) + folded salt (32),
matching `prover::append_query_openings`. -/
def queryOpeningBytes (op : QueryOpening8) : Bytes :=
  op.c1.leaf.payload ++
  op.c2.leaf.payload ++
  bytes op.c1.leaf.salt ++
  bytes op.c2.leaf.salt ++
  op.folded.leaf.payload ++
  bytes op.folded.leaf.salt

/-- Insert `v` into a strictly increasing `List Nat`, skipping duplicates. -/
def insertSortedUnique (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: xs =>
      if v < x then v :: x :: xs
      else if v = x then x :: xs
      else x :: insertSortedUnique v xs

/-- Strictly increasing list of distinct indices (`prover::sorted_unique_indices`). -/
def sortedUniqueIndices (qs : List Nat) (folded : Bool) : List Nat :=
  qs.foldl (fun acc q => insertSortedUnique (if folded then q / 4 else q) acc) []

/-- Look up the sibling digest at `(depth, child)` from the model's `TreeOpening8` list.
Every node read by `multiproof::generate(Arity::Two, idx, ...)` is the sibling of an ancestor
of some queried index in `idx`, hence present in `openings`. -/
def lookupSiblingNode (openings : List TreeOpening8) (depth child : Nat) : State :=
  match openings.find? (fun op => siblingIndex8 (op.position / 2 ^ depth) == child) with
  | some op => (op.siblings[depth]?).getD zero
  | none => zero

/-- One level of binary multiproof generation (`multiproof::generate` at `Arity::Two`),
returning `(emittedBytes, nextLevelParents)`. -/
def multiproofLevelStep (openings : List TreeOpening8) (depth : Nat) :
    List Nat → Bytes × List Nat
  | [] => ([], [])
  | [x] =>
      let parent := x / 2
      let sib := siblingIndex8 x
      (bytes (lookupSiblingNode openings depth sib), [parent])
  | x :: y :: rest =>
      let parent := x / 2
      if x % 2 = 0 ∧ y = x + 1 then
        let (bs, ps) := multiproofLevelStep openings depth rest
        (bs, parent :: ps)
      else
        let sib := siblingIndex8 x
        let (bs, ps) := multiproofLevelStep openings depth (y :: rest)
        (bytes (lookupSiblingNode openings depth sib) ++ bs, parent :: ps)

/-- Canonical binary multiproof byte stream over 18 levels (`depth = 0..17`),
matching `multiproof::generate(Arity::Two, indices, ...)`. -/
def multiproofBytes (openings : List TreeOpening8) (indices : List Nat) : Bytes :=
  ((List.range 18).foldl
    (fun (acc : Bytes × List Nat) depth =>
      let (emitted, nextLevel) := multiproofLevelStep openings depth acc.2
      (acc.1 ++ emitted, nextLevel))
    ([], indices)).1

/-- One zero-padded fixed-size multiproof node slot (`prover::append_node_slot`). -/
def paddedNodeSlot (openings : List TreeOpening8) (indices : List Nat) (slotNodes : Nat) : Bytes :=
  let raw := multiproofBytes openings indices
  raw ++ List.replicate (32 * slotNodes - raw.length) ⟨0, by omega⟩

/-- Complete 57,607-byte compact proof byte stream computed purely from a model `Publication`.
Completely independent of the attempt index `k`. -/
def compactProofBytesOfPublication (pub : Publication) : Bytes :=
  let batchA := pub.queries.take 10
  let batchB := pub.queries.drop 10
  let opsC1 := pub.openings.map QueryOpening8.c1
  let opsC2 := pub.openings.map QueryOpening8.c2
  let opsFold := pub.openings.map QueryOpening8.folded
  compactMagicBytes ++
  compactVariantBytes ++
  compactSemanticBytes pub.roots.1 pub.roots.2.1 pub.records ++
  compactValuesBytes (recordPayload pub.records 27) ++
  recordPayload pub.records 28 ++
  recordPayload pub.records 29 ++
  recordPayload pub.records 30 ++
  recordPayload pub.records 31 ++
  pub.openings.flatMap queryOpeningBytes ++
  paddedNodeSlot opsC1 (sortedUniqueIndices batchA false) 146 ++
  paddedNodeSlot opsC2 (sortedUniqueIndices batchA false) 146 ++
  paddedNodeSlot opsFold (sortedUniqueIndices batchA true) 128 ++
  paddedNodeSlot opsC1 (sortedUniqueIndices batchB false) 172 ++
  paddedNodeSlot opsC2 (sortedUniqueIndices batchB false) 172 ++
  paddedNodeSlot opsFold (sortedUniqueIndices batchB true) 150

/-- Concrete `alloc.vec.Vec U8` proof vector from a model `Publication` (truncating only beyond
`Usize.max`, which never happens on the 57,607-byte compact proof). -/
def compactProofVecOfPublication (pub : Publication) : alloc.vec.Vec U8 :=
  let bs := (compactProofBytesOfPublication pub).map byteToU8
  if h : bs.length ≤ Usize.max then
    alloc.vec.Vec.from bs h
  else
    alloc.vec.Vec.new U8

/-- Concrete `payload : Publication → AttemptValue` returning `(proof, canonicalAudit)`.
Independent of the attempt index `k`. -/
def compactPayload (pub : Publication) : AttemptValue :=
  (compactProofVecOfPublication pub, canonicalAudit)

/-- Attempt-indexed wrapper `Nat → Publication → AttemptValue` for `attemptEncoding`:
ignores the attempt index `k` completely. -/
def compactPayloadFn (_k : Nat) (pub : Publication) : AttemptValue :=
  compactPayload pub

/-- `compactPayloadFn` is completely independent of the attempt index `k`. -/
theorem compactPayloadFn_indep_of_attempt (k₁ k₂ : Nat) (pub : Publication) :
    compactPayloadFn k₁ pub = compactPayloadFn k₂ pub := rfl

/-- When the compact proof length fits in `Usize` (true for the 57,607-byte proof on 64-bit),
`(compactProofVecOfPublication pub).val.map sourceByte = compactProofBytesOfPublication pub`. -/
theorem compactProofVecOfPublication_bytes (pub : Publication)
    (hfit : (compactProofBytesOfPublication pub).length ≤ Usize.max) :
    (compactProofVecOfPublication pub).val.map sourceByte =
      compactProofBytesOfPublication pub := by
  unfold compactProofVecOfPublication
  have hlen : ((compactProofBytesOfPublication pub).map byteToU8).length ≤ Usize.max := by
    simpa [List.length_map] using hfit
  have hcomp : sourceByte ∘ byteToU8 = id := funext sourceByte_byteToU8
  simp only [hlen, ↓reduceDIte, alloc.vec.Vec.from_val, List.map_map, hcomp, List.map_id]

/-- Any `wire : alloc.vec.Vec U8` whose byte stream equals `compactProofBytesOfPublication pub`
equals `compactProofVecOfPublication pub`, so `(wire, canonicalAudit) = compactPayload pub`. -/
theorem publish_compact_eq_compactPayload_of_bytes
    (pub : Publication) (wire : alloc.vec.Vec U8)
    (hbytes : wire.val.map sourceByte = compactProofBytesOfPublication pub) :
    wire = compactProofVecOfPublication pub ∧
    (wire, canonicalAudit) = compactPayload pub := by
  have hfit : (compactProofBytesOfPublication pub).length ≤ Usize.max := by
    rw [← hbytes, List.length_map]
    exact wire.property
  have hvec : wire = compactProofVecOfPublication pub := by
    apply vec_u8_eq_of_sourceByte_map
    rw [hbytes, compactProofVecOfPublication_bytes pub hfit]
  exact ⟨hvec, by rw [hvec]; rfl⟩

#print axioms compactPayloadFn_indep_of_attempt
#print axioms compactProofVecOfPublication_bytes
#print axioms publish_compact_eq_compactPayload_of_bytes

end PTOP.R2L.S8
end
