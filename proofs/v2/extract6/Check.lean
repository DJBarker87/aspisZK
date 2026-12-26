import extract6.Solve
namespace V2Model.Extract6
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3
open V2.Sound.RO.Exchange.Strict.Run V2.Campaign V2.Dense
set_option autoImplicit false
set_option maxRecDepth 4096

def cache {α : Type} (f : Line₁ → α) : Unit × (Line₁ → α) :=
  let a := Array.ofFn fun i : Fin 64 => Array.ofFn fun j : Lane => f (loc (i,j))
  ((),fun u => if h : u.1.val < 64 then
    (a[u.1.val]'(by simpa [a] using h))[u.2.val]'(by simp [a]) else f u)

theorem cache_eq {α : Type} (f : Line₁ → α) : (cache f).2 = f := by
  funext u
  simp only [cache,Array.getElem_ofFn,loc,Fin.eta,Prod.mk.eta,dite_eq_ite,ite_self]

def leaves (idx : ByteTraceIndex) (rc : ExtractedTranscript) : Leaves Exchange.Bytes :=
  let lv := atRoots idx.merkle rc.roots
  ⟨(cache lv.first).2, (cache lv.second).2, lv.folded⟩

def memo (lv : Leaves Exchange.Bytes) : DecodedLeaves :=
  let ds := (cache fun u => (stereoScaleM v2TableA v2TableB u).val).2
  let c1 := (cache fun u => (decodeC1LeafScaledM3 (ds u).1 (ds u).2 (lv.first u)).val).2
  let c2 := (cache fun u => (decodeC2LeafScaledM3 (ds u).1 (ds u).2 (lv.second u)).val).2
  let v := (cache fun u => (decodeFoldLanesM3 (lv.folded u.1)).val u.2).2
  ⟨fun c => (c1 c.1 c.2).1, fun c => (c1 c.1 c.2).2, fun c => c2 c.1 c.2, v⟩

theorem memo_eq (lv : Leaves Exchange.Bytes) : memo lv = decode lv := by
  simp only [memo,cache_eq]
  rfl

def check (z : Exchange.Trace) (a : Offer) (root : Digest) (y : Witness M) : Bool :=
  let idx := (execindexByteTraceM z).val
  match replay idx a with
  | none => false
  | some rc =>
    let lv := leaves idx rc
    let inp := inputOf rc (memo lv)
    rc.roots.firstDigest == root && first.all (clean lv) &&
    first.all (good inp) && verify (assembleM2 v2TableA v2TableB inp.baseWord loc).val y

/-- Choose a complete scan explicitly. The byte index, per-offer reader,
filter, dense solve and unpermutation are the metered operations. -/
noncomputable def run (z : Exchange.Trace) (a : Offer) (sc : Scan) :=
  (readD1M v2TableA v2TableB (indexByteTraceM z).val a.pay a.env
    a.proof a.claims a.counters sc).val

def validPaths (idx : ByteTraceIndex) (a : Offer) (root : Digest) : Prop :=
  ∃ rc, replay idx a = some rc ∧ rc.roots.firstDigest = root ∧
    ∀ u ∈ first, clean (atRoots idx.merkle rc.roots) u = true

theorem check_sound (z : Exchange.Trace) (a : Offer) (root : Digest) (y : Witness M)
    (h : check z a root y = true) :
    validPaths (indexByteTraceM z).val a root ∧ run z a scan = some y := by
  unfold check at h
  rw [index_eq] at h
  let idx := (indexByteTraceM z).val
  cases hrc : replay idx a with
  | none =>
    simp only [idx] at hrc
    simp only [hrc,Bool.false_eq_true] at h
  | some rc =>
    have e : leaves idx rc = atRoots idx.merkle rc.roots := by
      simp only [leaves,cache_eq]
    simp only [idx] at hrc e
    simp only [hrc,Bool.and_eq_true,beq_iff_eq,e,memo_eq] at h
    obtain ⟨⟨⟨hr,hc⟩,hg⟩,hv⟩ := h
    refine ⟨⟨rc,hrc,hr,List.all_eq_true.mp hc⟩,?_⟩
    unfold replay at hrc
    rw [replay_eq] at hrc
    rw [run,readD1M,bind_val,hrc]
    dsimp only
    rw [bind_val,bind_val,← atRoots_eq,← decode_eq]
    exact solved _ _ _ hg (fits_of _ _ hv)

theorem fixedScan (z : Exchange.Trace) (a : Offer) :
    (Pin3.runBatch z (fun _ : Fin 1 => a)).val 0 = run z a Geom.v2Scan := by
  rw [Pin3.runBatch,bind_val,tabM_val]
  rfl

#print axioms check_sound
#print axioms fixedScan
end V2Model.Extract6
