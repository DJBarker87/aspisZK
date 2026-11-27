import AspisRR55BuildAlignment

/-! Explicit level/index receipts for the derived build route. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round55
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path
open Round50 Round51

/-- Read every level of the authenticated route at the exact owned index.
The level convention is buildNode's CHILD height, so the parent of a leaf is 0. -/
theorem route_positions (x : Public) (h : History) (r : SRun)
    (k : Nat) (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i : Nat) {ss : List (Fin 2)} {address : Bytes} {inputs : List Bytes}
    (route : BuildRoute b ss address inputs) (valid : b.valid x h r id t root i) :
    n = ss.length ∧ inputs.length = ss.length ∧
    (∃ j l, (j,l) ∈ b.leaves ∧ l.position = position ss i ∧ l.address = address) ∧
    ∀ level, level < ss.length → ∃ q : NodeReceipt,
      q ∈ b.nodes k id t i ∧ q.level = level ∧
      q.index = position (ss.drop (level+1)) i ∧ inputs[level]? = some (q.address x) := by
  induction route generalizing i with
  | leaf j l =>
    refine ⟨rfl,rfl,⟨j,l,by simp [TreeBuild.leaves],valid.2.2.1,rfl⟩,?_⟩
    intro level bound
    simp at bound
  | @left n j a b v ss address inputs child ih =>
    obtain ⟨height,len,⟨event,l,member,pos,addr⟩,nodes⟩ := ih (2*i) valid.2.2.2.1
    refine ⟨by simp [height],by simp [len],⟨event,l,List.mem_append_left _ member,?_,addr⟩,?_⟩
    · simpa [position,List.foldr_append] using pos
    · intro level bound
      by_cases below : level < ss.length
      · obtain ⟨q,mem,lev,idx,read⟩ := nodes level below
        refine ⟨q,List.mem_cons_of_mem _ (List.mem_append_left _ mem),lev,?_,?_⟩
        · simpa [List.drop_append, Nat.sub_eq_zero_of_le (by omega : level+1 ≤ ss.length),
            position,List.foldr_append] using idx
        · simpa [List.getElem?_append, len,below] using read
      · have eq : level = ss.length := by simp only [List.length_append,List.length_singleton] at bound; omega
        subst level
        refine ⟨⟨k,j,id,t,n,i,a.root,b.root⟩,List.mem_cons_self, height,?_,?_⟩
        · simp [position]
        · simp [List.getElem?_append,len,NodeReceipt.address,frameAddress]
  | @right n j a b v ss address inputs child ih =>
    obtain ⟨height,len,⟨event,l,member,pos,addr⟩,nodes⟩ := ih (2*i+1) valid.2.2.2.2
    refine ⟨by simp [height],by simp [len],⟨event,l,List.mem_append_right _ member,?_,addr⟩,?_⟩
    · simpa [position,List.foldr_append] using pos
    · intro level bound
      by_cases below : level < ss.length
      · obtain ⟨q,mem,lev,idx,read⟩ := nodes level below
        refine ⟨q,List.mem_cons_of_mem _ (List.mem_append_right _ mem),lev,?_,?_⟩
        · simpa [List.drop_append, Nat.sub_eq_zero_of_le (by omega : level+1 ≤ ss.length),
            position,List.foldr_append] using idx
        · simpa [List.getElem?_append,len,below] using read
      · have eq : level = ss.length := by simp only [List.length_append,List.length_singleton] at bound; omega
        subst level
        refine ⟨⟨k,j,id,t,n,i,a.root,b.root⟩,List.mem_cons_self,height,?_,?_⟩
        · simp [position]
        · simp [List.getElem?_append,len,NodeReceipt.address,frameAddress]

/-- Decoding checked low bits recovers the absolute index within the tree. -/
theorem position_index (depth index : Nat) (bound : index < 2^depth) :
    position (BinMultiproof.slots depth index) 0 = index := by
  induction depth generalizing index with
  | zero =>
    simp only [pow_zero] at bound
    have eq : index = 0 := by omega
    subst index
    rfl
  | succ depth ih =>
    have half : index/2 < 2^depth := by
      rw [pow_succ] at bound
      omega
    change 2 * position (BinMultiproof.slots depth (index/2)) 0 + index%2 = index
    rw [ih _ half]
    omega

/-- The verifier's level index is exactly integer division by the corresponding
power of two, not a position inferred from digest equality. -/
theorem position_drop (depth index level : Nat) (bound : index < 2^depth) :
    position ((BinMultiproof.slots depth index).drop level) 0 = index / 2^level := by
  induction level generalizing depth index with
  | zero => simpa using position_index depth index bound
  | succ level ih =>
    cases depth with
    | zero =>
      have : index = 0 := by simpa using bound
      subst index
      simp [BinMultiproof.slots,position]
    | succ depth =>
      have half : index/2 < 2^depth := by rw [pow_succ] at bound; omega
      change position ((BinMultiproof.slots depth (index/2)).drop level) 0 = _
      rw [ih depth (index/2) half,Nat.div_div_eq_div_mul,pow_succ]
      congr 1
      omega

#print axioms route_positions
#print axioms position_index
#print axioms position_drop
end AspisRR.Round55
end
