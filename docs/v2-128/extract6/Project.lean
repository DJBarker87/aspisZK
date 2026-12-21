import extract6.Reader

namespace V2Model.Extract6
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3
open V2.Sound.RO.Exchange.Strict.Run V2.Campaign
set_option autoImplicit false
set_option maxRecDepth 4096

def loc (i : Mid) : Line₁ := (⟨i.1.val, by omega⟩, i.2)
def first := List.ofFn (fun i : Fin 256 => loc (finProdFinEquiv.symm i))

theorem first_len : first.length = 256 := List.length_ofFn

theorem first_idx (i : Mid) : V2.Dense.indices first first_len i = loc i := by
  unfold V2.Dense.indices first
  rw [List.get_eq_getElem,List.getElem_ofFn]
  change loc (finProdFinEquiv.symm (finProdFinEquiv i)) = _
  rw [Equiv.symm_apply_apply]

theorem distinct : first.Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j eq
  apply (finProdFinEquiv (m := 64) (n := 4)).symm.injective
  exact Prod.ext (Fin.ext (congrArg (fun u : Line₁ => u.1.val) eq)) (congrArg (fun u : Line₁ => u.2) eq)

attribute [local irreducible] first Geom.v2Scan
private theorem every {α : Type} [DecidableEq α] [Fintype α] (l : List α)
    (all : l.toFinset = Finset.univ) (i : α) : i ∈ l := by
  rw [← List.mem_toFinset,all]
  exact Finset.mem_univ i

/-- Fix the order left unspecified by Finset.toList. -/
noncomputable def scan : Scan where
  order := first ++ Geom.v2Scan.order.filter (fun i => decide (i ∉ first))
  distinct := List.nodup_append.mpr ⟨distinct, Geom.v2Scan.distinct.filter _,
    fun _ hi _ hj eq => (of_decide_eq_true (List.mem_filter.mp hj).2 : _ ∉ first) (eq ▸ hi)⟩
  all := by
    ext i
    have hi : i ∈ Geom.v2Scan.order := every _ Geom.v2Scan.all i
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,hi,true_and,decide_eq_true_eq,Finset.mem_univ,iff_true]
    exact Classical.em _

def fetch (t : Trie (ℕ × Key Exchange.Bytes)) (d answer : Digest) (i : ℕ) :=
  (trieLeafIdxM t (rootCutoffM t answer).val d [] i).val

def atRoots (t : Trie (ℕ × Key Exchange.Bytes)) (r : RootDigests) : Leaves Exchange.Bytes :=
  ⟨fun i => fetch t r.firstDigest r.firstAns (4*i.1.val+i.2.val),
   fun i => fetch t r.secondDigest r.secondAns (4*i.1.val+i.2.val),
   fun i => fetch t r.foldedDigest r.foldedAns i.val⟩

theorem atRoots_eq (t : Trie (ℕ × Key Exchange.Bytes)) (r : RootDigests) :
    atRoots t r = (recoverLeavesV2M t r).val := by
  rw [recoverLeavesV2M,bind_val,bind_val,bind_val,bind_val,bind_val,bind_val,mk_pure_val,gridM_val,gridM_val,tabM_val]
  rfl

/-- Delay the three large tables until a fibre is queried. -/
def decode (lv : Leaves Exchange.Bytes) : DecodedLeaves :=
  let ds := fun u => (stereoScaleM v2TableA v2TableB u).val
  let c1 := fun u => (decodeC1LeafScaledM3 (ds u).1 (ds u).2 (lv.first u)).val
  let c2 := fun u => (decodeC2LeafScaledM3 (ds u).1 (ds u).2 (lv.second u)).val
  ⟨fun c => (c1 c.1 c.2).1, fun c => (c1 c.1 c.2).2,
    fun c => c2 c.1 c.2, fun u => (decodeFoldLanesM3 (lv.folded u.1)).val u.2⟩

theorem decode_eq (lv : Leaves Exchange.Bytes) :
    decode lv = (decodeLeavesV3M v2TableA v2TableB lv).val := by
  rw [decodeLeavesV3M,bind_val,bind_val,bind_val,bind_val,mk_pure_val,gridM_val,gridM_val,gridM_val,tabM_val]
  rfl

def inputOf (rc : ExtractedTranscript) (dl : DecodedLeaves) : ConcreteInput :=
  ⟨dl.baseWord,dl.maskWord,dl.helperWord,dl.Vword,
    rc.finalCoeff,rc.gCoeff,rc.alpha0,rc.alpha1⟩

def canonical (tag n : ℕ) (x : Exchange.Bytes) :=
  x.length == 2 + 4*n + 32 && x.take 2 == [16,tag.toUInt8] &&
    (checkWordsM (x.drop 2) n).val

def clean (lv : Leaves Exchange.Bytes) (u : Line₁) :=
  canonical 113 128 (lv.first u) && canonical 241 40 (lv.second u) &&
    canonical 114 40 (lv.folded u.1)

def replay (idx : ByteTraceIndex) (a : Offer) :=
  (execreplayByteTranscriptM idx.fwd (publicBytes a.pay a.env)
    a.proof a.claims a.counters).val

def good (inp : ConcreteInput) (i : Line₁) :=
  (testFibreM2 v2TableA v2TableB inp i).val

theorem picked (inp : ConcreteInput) (ok : first.all (good inp) = true) :
    (filterFibresM2 v2TableA v2TableB inp scan).val = first := by
  rw [filterFibresM2,filterTakeM_val]
  unfold scan
  change ((first ++ Geom.v2Scan.order.filter (fun i => decide (i ∉ first))).filter (good inp)).take 256 = first
  rw [List.filter_append,List.filter_eq_self.mpr (List.all_eq_true.mp ok),← first_len,
      List.take_left]

#print axioms atRoots_eq
#print axioms decode_eq
#print axioms picked
end V2Model.Extract6
