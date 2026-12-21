import extract6.Check

noncomputable section
namespace V2Model.Extract6
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3
open V2.Sound.RO.Exchange.Strict.Run V2.Campaign V2.Dense
set_option autoImplicit false
set_option maxRecDepth 4096

def same (a b : Leaves Exchange.Bytes) : Prop :=
  ∀ u ∈ first, a.first u = b.first u ∧ a.second u = b.second u ∧
    a.folded u.1 = b.folded u.1

theorem same_good (a b : Leaves Exchange.Bytes) (h : same a b) (rc : ExtractedTranscript)
    (u : Line₁) (hu : u ∈ first) :
    good (inputOf rc (decode a)) u = good (inputOf rc (decode b)) u := by
  obtain ⟨h₁,h₂,h₃⟩ := h u hu
  have pt (s : Lane) : batchPointM (inputOf rc (decode a)) (u,s) =
      batchPointM (inputOf rc (decode b)) (u,s) := by
    simp only [batchPointM,batchBaseM,inputOf,decode,readAt,h₁,h₂]
  simp only [good,testFibreM2,pt]
  simp only [readAt,inputOf,decode,h₃]

theorem same_matrix (a b : Leaves Exchange.Bytes) (h : same a b) (rc : ExtractedTranscript) :
    matrix (inputOf rc (decode a)) = matrix (inputOf rc (decode b)) := by
  funext i
  have hi : loc i ∈ first := List.mem_ofFn.mpr ⟨finProdFinEquiv i,by simp⟩
  simp only [matrix,assembleM2,gridM_val,bind_val,readAt,assembleRowM2,inputOf,decode,
    (h _ hi).1]

/-- No equality of lengths, absolute offsets or unvisited leaves is needed. -/
def agrees (short full : Exchange.Trace) (a : Offer) : Prop :=
  let s := (indexByteTraceM short).val
  let f := (indexByteTraceM full).val
  ∀ rc, replay s a = some rc → replay f a = some rc ∧
    same (atRoots s.merkle rc.roots) (atRoots f.merkle rc.roots)

theorem extendCheck (short full : Exchange.Trace) (a : Offer) (root : Digest) (y : Witness M)
    (ref : check short a root y = true) (ext : agrees short full a) :
    check full a root y = true := by
  unfold check at *
  rw [index_eq] at ref ⊢
  cases hs : replay (indexByteTraceM short).val a with
  | none => simp only [hs,Bool.false_eq_true] at ref
  | some rc =>
    obtain ⟨hf,heq⟩ := ext rc hs
    simp only [hs,hf,Bool.and_eq_true,leaves,cache_eq,memo_eq,List.all_eq_true] at ref ⊢
    obtain ⟨⟨⟨rootEq,canonical⟩,goodEq⟩,fit⟩ := ref
    refine ⟨⟨⟨rootEq,fun u hu => ?_⟩,fun u hu => ?_⟩,?_⟩
    · obtain ⟨h₁,h₂,h₃⟩ := heq u hu
      simpa only [clean,h₁,h₂,h₃] using canonical u hu
    · exact (same_good _ _ heq rc u hu).symm.trans (goodEq u hu)
    · exact congrArg (fun m => verify m y) (same_matrix _ _ heq rc).symm |>.trans fit

theorem extend (short full : Exchange.Trace) (a : Offer) (root : Digest) (y : Witness M)
    (ref : check short a root y = true) (ext : agrees short full a) :
    validPaths (indexByteTraceM full).val a root ∧ run full a scan = some y := by
  exact check_sound _ _ _ _ (extendCheck _ _ _ _ _ ref ext)

def byScan {j : ℕ} (z : Exchange.Trace) (b : Fin j → Offer) (sc : Scan) :
    CostM (Fin j → Option (Witness M)) := do
  let idx ← indexByteTraceM z
  tabM fun i => readD1M v2TableA v2TableB idx (b i).pay (b i).env
    (b i).proof (b i).claims (b i).counters sc

theorem pinned {j : ℕ} (z : Exchange.Trace) (b : Fin j → Offer) :
    byScan z b Geom.v2Scan = Pin3.runBatch z b := rfl

theorem empty_commits (z : Exchange.Trace) (a : Offer) :
    B3Replay.replayRows (Q := 2517) ⟨z,[]⟩ a = run z a Geom.v2Scan :=
  fixedScan z a

theorem cost {j : ℕ} (z : Exchange.Trace) (b : Fin j → Offer) (sc : Scan) :
    (byScan z b sc).cost.total ≤ 5912 * z.length + 99014419355 * j := by
  have h : (byScan z b sc).cost ≤ z.length • byteTraceEntryCost + j • perAcceptanceCostByte := by
    rw [byScan, bind_cost, tabM_cost]
    exact OpCost.add_le_add (indexByteTraceM_cost_le z)
      (sumFin_le_const fun i => readD1M_cost_le v2TableA v2TableB _
        (b i).pay (b i).env (b i).proof (b i).claims (b i).counters sc)
  have ht := OpCost.total_le_of_le h
  rw [OpCost.total_add, OpCost.total_smul, OpCost.total_smul, byteTraceEntryCost_exact.2.2,
    perAcceptanceCostByte_exact.2.2, Nat.mul_comm z.length, Nat.mul_comm j] at ht
  exact ht

#print axioms extend
#print axioms pinned
#print axioms empty_commits
#print axioms cost
end V2Model.Extract6
