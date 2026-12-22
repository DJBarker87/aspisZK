import Attempt

noncomputable section
namespace V2.Coupling
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable (H : MultiRho3.Hash) (p : ZK3.Hybrid.Lazy.Forest.Derivation.Public)
  (s : Digest) (i : Fin 8) (b : Parts)

def folds := b.ood ++ b.inactive ++ b.c0 ++ octets (value b.root) ++ b.c1 ++ b.final
def hints (j : Fin 21) :=
  (List.ofFn fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor (b.indices j) k)⁻¹).val).flatten

def openingAt (j : Fin 21) :=
  let q : Fin 256 → G := fun k => absG (b.q.val[k.val]'(by rw [b.len]; exact k.isLt))
  openingBytes (block ∘ H) b.base b.h1 b.h2 b.d q
    (word H p s i 7) (word H p s i 8) (word H p s i 9)
    (Exchange.line (b.indices j)).val (Exchange.line (b.indices j)).isLt

def path (tree : Fin 3) :=
  let O := block ∘ H
  let loc : Exchange.Strict.Run.Locations := fun j => location tree (b.indices j)
  let leaves := if tree = 0 then c1LeafDigest O (word H p s i 7) (c1Col32 b.base b.d)
    else if tree = 1 then c2LeafDigest O (word H p s i 8) (c2Col10 b.h1 b.h2)
    else foldedLeafDigest O (word H p s i 9)
      (foldedCol10 (alloc.vec.Vec.deref b.q) (by simpa [alloc.vec.Vec.deref] using b.len))
  let sib := Exchange.Strict.Run.siblings loc (fun n j => value (fullMerkleLayer O leaves n j))
  sib ++ List.replicate (32 * (if tree = 2 then 307 else 347) - sib.length) 0

structure Frames (l : Log) : Prop where
  semantic : ProverRefine2.bytes b.sem.val = octets (root l i 0) ++ Wire.semantic l i
  folding : folds b = Wire.folding l i
  leaf : ∀ j, openingAt H p s i b j = Wire.opening l i j
  siblings : ∀ j, path H p s i b j = Wire.pad l i j (if j = 2 then 307 else 347)
  certificate : b.cert = Wire.certificate l i
  inverses : ∀ j, hints b j = Wire.hintsAt l i j

attribute [local irreducible] openingBytes fullMerkleLayer Exchange.Strict.Run.siblings

theorem assemble (v : alloc.vec.Vec U8) (l : Log) (layout : Layout H p s i v b)
    (f : Frames H p s i b l) : ProverRefine2.bytes v.val = Wire.encode l i := by
  have eq : ProverRefine2.bytes v.val = Wire.headerBytes ++ ProverRefine2.bytes b.sem.val ++
      folds b ++ (List.ofFn (openingAt H p s i b)).flatten ++ path H p s i b 0 ++
      path H p s i b 1 ++ path H p s i b 2 ++ b.cert ++ (List.ofFn (hints b)).flatten :=
    layout.2.2.2.2.2.2.2.2
  rw [eq,f.semantic,f.folding,funext f.leaf,f.siblings 0,f.siblings 1,f.siblings 2,
    f.certificate,funext f.inverses,← List.append_assoc]
  rfl

variable (e : Fin orderF ≃ F) (l : Log) (r : Retry5.Trial)

/-- Obligations at the three possible returns, for a live attempt only. -/
structure Agreement : Prop where
  rejected : r = .ok (.Err .Rejected) → (verdict e l i).isLeft
  transcript : r = .ok (.Err .Transcript) → verdict e l i = .inr none
  published : ∀ v ranks, r = .ok (.Ok (v,ranks)) →
    verdict e l i = .inr (some (challenges (replies l i))) ∧
    ∀ b, Layout H p s i v b → ∀ q, chooseSet (challenges (replies l i)).1.2 = some q →
      Frames H p s i b (release l i q)

theorem liveOf (w : Coins) (t : Fin 8 → Retry5.Trial)
    (localFacts : ∀ i, live e w l i → Classified H p s i (t i) ∧ Agreement H p s i e l (t i)) :
    AtLive e w l t := by
  constructor
  · intro j hj left
    obtain ⟨c,g⟩ := localFacts j hj
    rcases c with h | h | ⟨v,r,b,h,_⟩
    · exact h
    · rw [g.transcript h] at left; contradiction
    · rw [(g.published v r h).1] at left; contradiction
  · intro j hj scan
    obtain ⟨c,g⟩ := localFacts j hj
    rcases c with h | h | ⟨v,r,b,h,_⟩
    · have left := g.rejected h; rw [scan] at left; contradiction
    · exact h
    · have yes := (g.published v r h).1; rw [scan] at yes; cases yes
  · intro j hj win q hq
    obtain ⟨c,g⟩ := localFacts j hj
    rcases c with h | h | ⟨v,r,b,h,hb⟩
    · have left := g.rejected h; rw [win] at left; contradiction
    · have no := g.transcript h; rw [win] at no; cases no
    · exact ⟨v,r,h,assemble H p s j b v _ hb ((g.published v r h).2 b hb q hq)⟩

#print axioms assemble
#print axioms liveOf
end V2.Coupling
