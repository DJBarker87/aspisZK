import Encode

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify

abbrev Block := Array U8 32#usize
abbrev sha := SolanaDigest.Insts.Aspis_coreDigestDigest32
def keyBytes (parts : Slice (Slice U8)) := parts.val.flatMap fun s => bytes s.val
def value (d : Block) : Digest := digest (bytes d.val) 0

def SHA (H : Bytes → Block) : Prop :=
  ∀ parts : Slice (Slice U8),
    (do let v ← solana_sha256_hasher.hashv parts
        solana_hash.Hash.to_bytes v) = Result.ok (H (keyBytes parts))

theorem digest_into {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (parts : Slice (Slice U8)) (out : Block) :
    sha.digest_into s parts out = Result.ok (H (keyBytes parts)) := h parts

theorem digest_call {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (parts : Slice (Slice U8)) :
    sha.digest s parts = Result.ok (H (keyBytes parts)) := h parts

theorem octets_value (d : Block) : octets (value d) = bytes d.val := by
  have len : (bytes d.val).length = 32 := by simp [bytes]
  simp only [octets,value,digest,Equiv.symm_apply_apply]
  apply List.ext_getElem
  · rw [List.length_ofFn,len]
  intro i h1 h2
  rw [List.getElem_ofFn]
  simp [List.getElem?_eq_getElem h2]

theorem key_one (a : Slice U8) :
    keyBytes (Array.to_slice (Array.make 1#usize [a])) = bytes a.val := by
  simp [keyBytes]

theorem key_two (a b : Slice U8) :
    keyBytes (Array.to_slice (Array.make 2#usize [a,b])) = bytes a.val ++ bytes b.val := by
  simp [keyBytes]

def event (H : Bytes → Block) (k : Bytes) := (k,value (H k))

theorem checked_parent {H : Bytes → Block} {log : Trace} {a b : Digest}
    {path : List Bool} {data : Bytes} (right : Bool)
    (hit : event H (branch a b) ∈ log)
    (child : Checked log (if right then b else a) path data) :
    Checked log (value (H (branch a b))) (right :: path) data := by
  rw [Checked]
  exact ⟨a,b,hit,child⟩

def Prefixed (x : PrefixedNode) (d : Digest) :=
  bytes (x.val.drop 6) = [82,2] ++ octets d

theorem digest_back (x : PrefixedNode) :
    ∃ a back, PrefixedNode.digest_mut x = Result.ok (a,back) ∧
      ∀ d : Block, (back d).val = x.val.take 8 ++ d.val := by
  simp [PrefixedNode.digest_mut,core.array.TryFromMutArraySlice.try_from,
    core.result.Result.unwrap.mut,core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,Slice.len,Slice.length,List.slice,Usize.ofNatCore]
  simp [List.setSlice!, List.take_of_length_le,List.drop_eq_nil_of_le]

#print axioms digest_into
#print axioms digest_call
#print axioms octets_value
#print axioms key_one
#print axioms key_two
#print axioms checked_parent
#print axioms digest_back
end
end V2.Refine
