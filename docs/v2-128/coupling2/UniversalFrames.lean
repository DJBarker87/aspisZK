import Join

noncomputable section
namespace V2.Coupling.Publication
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ProverRefine5
open ZK3.Campaign.Seeded.Online ZK3.Honest.Trial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (H : MultiRho3.Hash) (p : ZK3.Hybrid.Lazy.Forest.Derivation.Public)
  (s : Digest) (i : Fin 8) (b : Parts) (l : Log)

def Absorbed (slot offset : ℕ) (payload : Bytes) :=
  ∃ pre, pre.length = offset ∧ Wire.keyAt l (.inr (i,Fin.ofNat 245 slot)) = pre ++ payload

theorem frame {slot offset payload} (h : Absorbed i l slot offset payload) :
    Wire.frame l i slot offset = payload := by
  obtain ⟨pre,len,key⟩ := h
  rw [Wire.frame,key,← len,List.drop_left]

theorem rows (slots : List ℕ) (offset : ℕ) (data : ℕ → Bytes)
    (eq : ∀ j ∈ slots, Absorbed i l j offset (data j)) :
    slots.flatMap (fun j => Wire.frame l i j offset) = slots.flatMap data := by
  induction slots with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.flatMap_cons,frame _ _ (eq j (.head _)),
      ih (fun k hk => eq k (.tail _ hk))]

theorem semantic (data : ℕ → Bytes)
    (sem : ProverRefine2.bytes b.sem.val =
      octets (root l i 0) ++ (List.range 28).flatMap data)
    (eq : ∀ j < 28, Absorbed i l (1+3*j) 34 (data j)) :
    ProverRefine2.bytes b.sem.val = octets (root l i 0) ++ ZK3.Campaign.Seeded.Online.Wire.semantic l i := by
  rw [sem, ZK3.Campaign.Seeded.Online.Wire.semantic]
  congr 1
  apply List.flatMap_congr
  intro j hj
  exact (frame _ _ (eq j (List.mem_range.mp hj))).symm

theorem folding (a : Absorbed i l 133 38 b.ood) (d : Absorbed i l 193 38 b.inactive)
    (c : Absorbed i l 196 38 b.c0) (r : Absorbed i l 200 38 (octets (value b.root) ++ b.c1))
    (f : Absorbed i l 204 38 b.final) : folds b = Wire.folding l i := by
  simp only [folds,Wire.folding,List.flatMap_cons,List.flatMap_nil,frame _ _ a,
    frame _ _ d,frame _ _ c,frame _ _ r,frame _ _ f,List.append_nil,List.append_assoc]

theorem certificate (data : ℕ → Bytes) (cert : b.cert = (List.range 6).flatMap data)
    (eq : ∀ j < 6, Absorbed i l (227+3*j) 38 (data j)) : b.cert = Wire.certificate l i := by
  rw [cert,Wire.certificate]
  apply List.flatMap_congr
  intro j hj
  exact (frame _ _ (eq j (List.mem_range.mp hj))).symm

theorem inverses (idx : b.indices = Wire.indices l i) (j : Fin 21) :
    hints b j = Wire.hintsAt l i j := by rw [hints,Wire.hintsAt,idx]

def folded (j : Fin 21) :=
  let u := (Exchange.line (b.indices j)).val
  let q : Fin 256 → G := fun k => absG (b.q.val[k.val]'(by rw [b.len]; exact k.isLt))
  (List.ofFn fun k : Fin 4 =>
    let g := ∑ z : Fin 256, q z *
      algebraMap F G (algebraMap M F (ZK3.Concrete.line
        (2 * (Domain.factored (4 * (u / 4) + k.val)).1 ^ 2 - 1) z.val 8))
    (List.ofFn (fun n : Fin 5 => le32 (Payload.quinticBasis (decicBasis g).1 n).val)).flatten ++
    (List.ofFn (fun n : Fin 5 => le32 (Payload.quinticBasis (decicBasis g).2 n).val)).flatten).flatten

def saltAt (k : Fin 10) (j : ℕ) :=
  octets (value ((block ∘ H) (octets (value (word H p s i k)) ++ le32 j)))

private theorem splitAtSize (x y : Bytes) {n : ℕ} (eq : x.length = n) :
    (x ++ y).take n = x ∧ (x ++ y).drop n = y := by
  rw [← eq,List.take_left,List.drop_left]; exact ⟨rfl,rfl⟩

theorem leaves (j : Fin 21)
    (c1 : Wire.dataAt l i j 0 = c1LeafBytes (c1Col32 b.base b.d)
      (Exchange.line (b.indices j)).val (Exchange.line (b.indices j)).isLt ++
      saltAt H p s i 7 (Exchange.line (b.indices j)).val)
    (c2 : Wire.dataAt l i j 1 = c2LeafBytes (c2Col10 b.h1 b.h2)
      (Exchange.line (b.indices j)).val (Exchange.line (b.indices j)).isLt ++
      saltAt H p s i 8 (Exchange.line (b.indices j)).val)
    (f : Wire.dataAt l i j 2 = folded b j ++
      saltAt H p s i 9 ((Exchange.line (b.indices j)).val / 4)) :
    openingAt H p s i b j = Wire.opening l i j := by
  have a := splitAtSize (c1LeafBytes (c1Col32 b.base b.d) _ (Exchange.line (b.indices j)).isLt)
    (saltAt H p s i 7 (Exchange.line (b.indices j)).val) (n := 512) List.length_ofFn
  have d := splitAtSize (c2LeafBytes (c2Col10 b.h1 b.h2) _ (Exchange.line (b.indices j)).isLt)
    (saltAt H p s i 8 (Exchange.line (b.indices j)).val) (n := 160) List.length_ofFn
  rw [Wire.opening,c1,c2,f,a.1,a.2,d.1,d.2,← List.append_assoc]
  rfl

open Exchange.Strict.Run in
theorem siblingBytes (u : Locations) (a d : Layers)
    (eq : ∀ n < 21, ∀ j ∈ (active u n).image sibling \ active u n, a n j = d n j) :
    siblings u a = siblings u d := by
  unfold siblings
  apply List.flatMap_congr
  intro n hn
  apply List.flatMap_congr
  intro j hj
  rw [eq n (List.mem_range.mp hn) j (by simpa only [Finset.mem_sort] using hj)]

def treeLeaves (tree : Fin 3) :=
  let O := block ∘ H
  if tree = 0 then c1LeafDigest O (word H p s i 7) (c1Col32 b.base b.d)
  else if tree = 1 then c2LeafDigest O (word H p s i 8) (c2Col10 b.h1 b.h2)
  else foldedLeafDigest O (word H p s i 9)
    (foldedCol10 (alloc.vec.Vec.deref b.q) (by simpa [alloc.vec.Vec.deref] using b.len))

open Exchange.Strict.Run in
theorem siblingsAt (idx : b.indices = Wire.indices l i) (tree : Fin 3)
    (eq : let u := fun j => location tree (b.indices j)
          ∀ n < 21, ∀ j ∈ (active u n).image sibling \ active u n,
            value (fullMerkleLayer (block ∘ H) (treeLeaves H p s i b tree) n j) =
              Wire.layer l i tree n j) :
    Coupling.path H p s i b tree = Wire.pad l i tree (if tree = 2 then 307 else 347) := by
  have bytes := siblingBytes (fun j => location tree (b.indices j))
    (fun n j => value (fullMerkleLayer (block ∘ H) (treeLeaves H p s i b tree) n j))
    (Wire.layer l i tree) eq
  unfold Wire.pad Wire.missing
  rw [← idx,← bytes]
  rfl

#print axioms semantic
#print axioms folding
#print axioms leaves
#print axioms siblingsAt
#print axioms certificate
#print axioms inverses
end V2.Coupling.Publication
