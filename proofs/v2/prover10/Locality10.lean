import MerkleTreeRefine

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open V2.Sound.RO.Exchange
noncomputable section

abbrev Oracle := Bytes → Block
structure TreeInput where
  tag : U8
  seed : Block
  payload : ℕ → Bytes

namespace TreeInput
variable (t : TreeInput) (O P : Oracle)

def salt (i : ℕ) := octets (value t.seed) ++ le32 i

def leaf (i : ℕ) := [16, byte t.tag] ++ t.payload i ++ octets (value (O (t.salt i)))

def layer := fullMerkleLayer O (fun i => leafDigest O t.tag t.seed i (t.payload i))

def parent (d j : ℕ) :=
  [82,2] ++ octets (value (t.layer O d (2*j))) ++ octets (value (t.layer O d (2*j+1)))

/-- Keys are determined in the first run, including both children of each parent. -/
inductive Query : Bytes → Prop
  | salt_at (i : ℕ) (hi : i < 2^21) : Query (t.salt i)
  | leaf_at (i : ℕ) (hi : i < 2^21) : Query (t.leaf O i)
  | node_at (d j : ℕ) (hd : d < 21) (hj : j < 2^(21-(d+1))) : Query (t.parent O d j)

def Same : Prop :=
  (∀ i < 2^21, saltBlock O t.seed i = saltBlock P t.seed i) ∧
  ∀ d ≤ 21, ∀ j < 2^(21-d), t.layer O d j = t.layer P d j

private theorem children {d j : ℕ} (hd : d < 21) (hj : j < 2^(21-(d+1))) :
    2*j < 2^(21-d) ∧ 2*j+1 < 2^(21-d) := by
  have h : 2^(21-d) = 2^(21-(d+1))*2 := by
    rw [← pow_succ,show 21-(d+1)+1 = 21-d by omega]
  omega

theorem local_iff : (∀ k, t.Query O k → O k = P k) ↔ t.Same O P := by
  have step (R : Oracle) (d j : ℕ) :
      t.layer R (d+1) j = R (t.parent R d j) := by
    rw [layer,fullMerkleLayer]; rfl
  have zero (R : Oracle) (j : ℕ) : t.layer R 0 j = R (t.leaf R j) := by
    rw [layer,fullMerkleLayer]; rfl
  constructor
  · intro eq
    refine ⟨fun i hi => eq _ (.salt_at i hi),?_⟩
    intro d hd
    induction d with
    | zero =>
      intro j hj
      rw [zero,zero,eq _ (.leaf_at j hj),leaf,leaf,eq _ (.salt_at j hj)]
    | succ d ih =>
      intro j hj
      obtain ⟨left,right⟩ := children hd hj
      rw [step,step,eq _ (.node_at d j hd hj),parent,parent,
        ih (by omega) _ left,ih (by omega) _ right]
  · rintro ⟨salts,nodes⟩ _ h
    cases h with
    | salt_at i hi => exact salts i hi
    | leaf_at i hi =>
      have hn := nodes 0 (by decide) i hi
      have hs : O (t.salt i) = P (t.salt i) := salts i hi
      rw [zero,zero,leaf,leaf,← hs] at hn
      exact hn
    | node_at d j hd hj =>
      obtain ⟨left,right⟩ := children hd hj
      have hn := nodes (d+1) hd j hj
      rw [step,step,parent,parent,← nodes d hd.le _ left,← nodes d hd.le _ right] at hn
      exact hn

#print axioms local_iff
end TreeInput
end
end V2.Prover10
