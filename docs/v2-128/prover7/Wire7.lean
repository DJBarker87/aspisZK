import End7

namespace V2.Prover7
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run V2.ZK3.Campaign.Seeded.Online
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

/-- Only children absent from the opened set are copied from a parent key. -/
def disclosed (u : Locations) (a b : Layers) : Prop :=
  ∀ n < 21, ∀ j ∈ (active u n).image sibling \ active u n, a n j = b n j

theorem sibling_bytes {u : Locations} {a b : Layers} (h : disclosed u a b) :
    siblings u a = siblings u b := by
  unfold siblings
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro n hn
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  rw [h n (List.mem_range.mp hn) j ((Finset.mem_sort _).mp hj)]

def hashed (O : Bytes → Block) (leaves : ℕ → Block) : Layers :=
  fun n j => value (fullMerkleLayer O leaves n j)

private theorem assemble (l : Log) (i : Fin 8)
    (sem fold cert : Bytes) (op : Fin 21 → Bytes) (a b c : Layers)
    (hs : sem = octets (root l i 0) ++ Wire.semantic l i)
    (hf : fold = Wire.folding l i) (hc : cert = Wire.certificate l i)
    (ho : ∀ j, op j = Wire.opening l i j)
    (ha : disclosed (fun j => (Exchange.line (Wire.indices l i j)).val) a (Wire.layer l i 0))
    (hb : disclosed (fun j => (Exchange.line (Wire.indices l i j)).val) b (Wire.layer l i 1))
    (hd : disclosed (fun j => (Wire.indices l i j).1.val) c (Wire.layer l i 2)) :
    let u : Locations := fun j => (Exchange.line (Wire.indices l i j)).val
    let v : Locations := fun j => (Wire.indices l i j).1.val
    let pad := fun (x : Bytes) (n : ℕ) => x ++ List.replicate (32*n-x.length) 0
    Wire.headerBytes ++ sem ++ fold ++ (List.ofFn op).flatten ++
      pad (siblings u a) 347 ++ pad (siblings u b) 347 ++ pad (siblings v c) 307 ++
      cert ++ (List.ofFn (Wire.hintsAt l i)).flatten = Wire.encode l i := by
  dsimp only
  rw [hs, hf, hc, funext ho, sibling_bytes ha, sibling_bytes hb, sibling_bytes hd,
    ← List.append_assoc Wire.headerBytes, Wire.encode]
  rfl

/-- A layout and the corresponding transcript frames, queried leaf data
and disclosed child digests suffice for equality to the model encoding.
The order of the queries also determines all 105 hints. -/
theorem encode_of_layout (l : Log) (i : Fin 8)
    (O : Bytes → Block) (s1 s2 sf : Block) (proof : alloc.vec.Vec U8)
    (base : Array (Array M31 1024#usize) 27#usize)
    (d h1 h2 : Array Quintic 1024#usize) (sem : alloc.vec.Vec U8)
    (ood inactive c0 c1 final cert : Bytes) (foldRoot : Block)
    (q : alloc.vec.Vec Decic) (hq : q.val.length = 256) (is : Fin 21 → Line₁)
    (layout : AttemptWireOk O s1 s2 sf proof base d h1 h2 sem ood inactive c0 c1 final cert foldRoot q hq is)
    (idx : ∀ j, is j = Wire.indices l i j)
    (hs : bytes sem.val = octets (root l i 0) ++ Wire.semantic l i)
    (hf : ood ++ inactive ++ c0 ++ octets (value foldRoot) ++ c1 ++ final = Wire.folding l i)
    (hc : cert = Wire.certificate l i)
    (ho : ∀ j, openingBytes O base h1 h2 d
      (fun k => absG (q.val[k.val]'(by rw [hq]; exact k.isLt))) s1 s2 sf
      (Exchange.line (is j)).val (Exchange.line (is j)).isLt = Wire.opening l i j)
    (ha : disclosed (fun j => (Exchange.line (is j)).val)
      (hashed O (c1LeafDigest O s1 (c1Col32 base d))) (Wire.layer l i 0))
    (hb : disclosed (fun j => (Exchange.line (is j)).val)
      (hashed O (c2LeafDigest O s2 (c2Col10 h1 h2))) (Wire.layer l i 1))
    (hd : disclosed (fun j => (is j).1.val)
      (hashed O (foldedLeafDigest O sf (foldedCol10 (alloc.vec.Vec.deref q)
        (by simpa [alloc.vec.Vec.deref] using hq)))) (Wire.layer l i 2)) :
    bytes proof.val = Wire.encode l i ∧ (Wire.encode l i).length = 65372 := by
  have ei := funext idx
  subst is
  obtain ⟨len,_,_,_,_,_,_,_,eq⟩ := layout
  have full := eq.trans (assemble l i _ _ _ _ _ _ _ hs hf hc ho ha hb hd)
  refine ⟨full,?_⟩
  rw [← full]
  simpa only [V2.ProverRefine2.bytes,List.length_map] using len

#print axioms sibling_bytes
#print axioms encode_of_layout
end
end V2.Prover7
