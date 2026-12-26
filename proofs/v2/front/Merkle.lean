import front.Transcript

noncomputable section
namespace V2Model.D1Route.Concrete
open V2.SimSound3 V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint

variable {k : ℕ}

def vertexFee (p : Fin 3 × Vertex) :=
  2 + if N ≤ p.2.val + 1 then (if p.1 = 0 then 7 else 2) else 0

theorem fee_tree (x : AllWords) (v : Fields) (att : Fin 8) (t : Fin 3) (b : Vertex) :
    Work.blocks (Wire.tree x v (att,t) b).length = vertexFee (t,b) := by
  obtain ⟨j|j,rfl⟩ := vertex.surjective b
  · rw [leafLength]
    have le : N ≤ (vertex (.inl j)).val+1 := by rw [V2.SimSound3.vertex_inl_val]; omega
    simp only [vertexFee,le,↓reduceIte,Forest.width]
    split <;> decide
  · have lt : (vertex (.inr j)).val+1 < N := by rw [vertex_inr_val]; omega
    simp only [Wire.tree,Equiv.symm_apply_apply,vertexFee,Nat.not_le.mpr lt,↓reduceIte,
      branch,List.length_append,octets,List.length_ofFn,List.length_cons,List.length_nil]
    decide

private theorem suffix (v : Fields) (att : Fin 8) (vs : List (Fin 3 × Vertex))
    (x : AllWords) (tr : Exchange.Trace) (Q : ℕ) (hq : vs.length ≤ Q) (w : Words Q) :
    tr <:+ (execMerkle v att vs x tr Q hq w).2.1 := by
  induction vs generalizing x tr Q with
  | nil => exact List.suffix_refl _
  | cons p vs ih =>
    obtain ⟨t,b⟩ := p
    simp only [execMerkle]
    exact (List.suffix_cons _ _).trans (ih ..)

theorem merkle (v : Fields) (att : Fin 8) (vs : List (Fin 3 × Vertex))
    (x : AllWords) (tr : Exchange.Trace) (Q : ℕ) (hq : vs.length ≤ Q) (w : Words Q) :
    blocks ((execMerkle v att vs x tr Q hq w).2.1.take vs.length) =
      (vs.map vertexFee).sum := by
  induction vs generalizing x tr Q with
  | nil => rfl
  | cons p vs ih =>
    obtain ⟨t,b⟩ := p
    have size : 1 ≤ Q := by simp only [List.length_cons] at hq; omega
    let msg := Wire.tree x v (att,t) b
    let y := (tr.lookup msg).getD (tailWords size w).1
    let a := (msg,y)
    let u := Function.update x (V2.ZK3.Campaign.Seeded.Online.slot (.inl ((att,t),b))) y
    let res := execMerkle v att vs u (a::tr) (Q-1) (by simp at hq; omega) (tailWords size w).2
    have eq : res.2.1.take (vs.length+1) = res.2.1.take vs.length ++ [a] := by
      have suff : a :: tr <:+ res.2.1 := by
        exact suffix ..
      obtain ⟨l,hl⟩ := suff
      have len : res.2.1.length = (a::tr).length + vs.length := execMerkle_length ..
      rw [← hl,List.length_append] at len
      have same : l.length = vs.length := by omega
      rw [← hl,← same,List.take_left,List.take_append, Nat.add_sub_cancel_left,
        List.take_of_length_le (show l.length ≤ l.length+1 by omega)]
      rfl
    rw [List.map_cons,List.sum_cons,← fee_tree x v att t b]
    change blocks (res.2.1.take (vs.length+1)) = _
    rw [eq,blocks_append]
    have exactFee : blocks (res.2.1.take vs.length) = (vs.map vertexFee).sum := ih ..
    rw [exactFee,Nat.add_comm]
    simp [blocks,a,msg]

theorem leaves (s : V2.Sound.Sample) (t : Fin 3) :
    ((treeVerts s t).filter (fun p => decide (N ≤ p.2.val+1))).length ≤ 21 := by
  let l := (treeVerts s t).filter (fun p => decide (N ≤ p.2.val+1))
  have sub : l.toFinset ⊆ s.val.image (fun u => (t,ancVertex t u 0)) := by
    intro p hp
    obtain ⟨mem,hit⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨ht,u,hu,d,eq⟩ := (mem_treeVerts s t p).mp mem
    have large : N ≤ ancNat t u d := by
      rw [ancNat,eq]
      exact of_decide_eq_true hit
    have zero : d = 0 := by
      by_contra hn
      have hd : d.val ≠ 0 := fun h => hn (Fin.ext h)
      have hpow : 2^(22-d.val) ≤ N :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show 22 - d.val ≤ 21 by omega)
      exact (not_lt_of_ge (hpow.trans large)) (ancNat_bounds t u d).2
    subst d
    refine Finset.mem_image.mpr ⟨u,hu,Prod.ext ht.symm (Fin.ext ?_)⟩
    have e := ancVertex_val_succ t u 0
    exact Nat.add_right_cancel (e.trans eq)
  exact (List.toFinset_card_of_nodup ((treeVerts_nodup s t).filter _)).symm.le.trans
    ((Finset.card_le_card sub).trans (Finset.card_image_le.trans (sample_card_eq s).le))

theorem tree_cost (s : V2.Sound.Sample) (t : Fin 3) :
    ((treeVerts s t).map vertexFee).sum ≤
      2*(if t = 2 then 348 else 388) + (if t = 0 then 7 else 2)*21 := by
  let l := treeVerts s t
  have exactCost (xs : List (Fin 3 × Vertex)) (mem : ∀ p ∈ xs, p.1 = t) :
      (xs.map vertexFee).sum = 2*xs.length +
        (if t = 0 then 7 else 2) * (xs.filter (fun p => decide (N ≤ p.2.val+1))).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.map_cons,List.sum_cons,ih (fun p h => mem _ (List.mem_cons_of_mem _ h))]
      simp only [vertexFee,mem _ List.mem_cons_self,List.filter_cons,decide_eq_true_eq]
      split <;> simp only [List.length_cons,Nat.mul_succ] <;> omega
  rw [exactCost l (fun p h => ((mem_treeVerts s t p).mp h).1)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (treeVerts_length_le s t))
    (Nat.mul_le_mul_left _ (leaves s t))

theorem merkle_max (s : V2.Sound.Sample) :
    ((disclosedVerts s).map vertexFee).sum ≤ 2479 := by
  simp only [disclosedVerts,List.map_append,List.sum_append]
  exact Nat.add_le_add (Nat.add_le_add (tree_cost s 0) (tree_cost s 1)) (tree_cost s 2)

#print axioms fee_tree
#print axioms merkle
#print axioms leaves
#print axioms merkle_max
end V2Model.D1Route.Concrete
