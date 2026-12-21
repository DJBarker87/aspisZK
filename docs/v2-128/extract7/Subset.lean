import extract7.Selected
import extract6.Chain

noncomputable section
namespace V2Model.Extract7
open V2Model.Extract6 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3
open V2.Sound.RO.Exchange.Strict.Run V2.Campaign V2.Eliminate V2.Dense V2.Sound.Geom
open V2Model.B3 V2Model.B3Replay V2Model.B3Replay.Joint3Wired
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def reference (i : Fin 2) : Witness M :=
  if i = 0 then B3Replay.Transfer.capture.decode else B3Replay.Withdrawal.capture.decode

/-- The indices come from the reader. Check the leaf bytes reached at the
replayed roots and the 108 equations only at those indices. -/
def subset (z : Exchange.Trace) (a : Offer) (root : Digest) (sc : Scan) (y : Witness M) :=
  let idx := (indexByteTraceM z).val
  ∃ rc, Extract6.replay idx a = some rc ∧ rc.roots.firstDigest = root ∧
    let lv := atRoots idx.merkle rc.roots
    let inp := inputOf rc (Extract6.decode lv)
    (selected inp sc).length = 256 ∧
    (∀ u ∈ selected inp sc, clean lv u = true) ∧ selectedFits inp sc y

theorem recover (z : Exchange.Trace) (a : Offer) (root : Digest) (sc : Scan) (y : Witness M)
    (cert : subset z a root sc y) : Extract6.run z a sc = some y := by
  obtain ⟨rc,hr,_,len,_,eq⟩ := cert
  rw [evaluatedAt _ _ _ _ hr]
  exact selectedRows _ _ _ len eq

private theorem firstFits (inp : ConcreteInput) (y : Witness M)
    (pick : selected inp scan = first) (fit : fits (matAt inp loc) y) :
    selectedFits inp scan y := by
  intro u hu j
  obtain ⟨i,hi⟩ := (V2.Dense.range first first_len u).mpr (pick ▸ hu)
  rw [first_idx] at hi
  subst u
  rw [← row_eq_at inp loc i]
  exact fit j i

theorem checkedSubset (z : Exchange.Trace) (a : Offer) (root : Digest) (y : Witness M)
    (ok : check z a root y = true) : subset z a root scan y := by
  obtain ⟨rc,hr,hd,hc⟩ := (check_sound z a root y ok).1
  let inp := inputOf rc (Extract6.decode (atRoots (indexByteTraceM z).val.merkle rc.roots))
  unfold check at ok
  simp only [index_eq,hr,Bool.and_eq_true,leaves,cache_eq,memo_eq] at ok
  have pick : selected inp scan = first := by
    have h := picked inp ok.1.2
    rw [filterFibresM2,filterTakeM_val] at h
    exact h
  refine ⟨rc,hr,hd,pick ▸ first_len,?_,?_⟩
  · change ∀ u ∈ selected inp scan, _
    rw [pick]
    exact hc
  · exact firstFits inp y pick (fits_of _ _ ok.2)

theorem recorded (i : Fin 2) :
    subset (logAt i) (offers i) (rootAt i) scan (reference i) := by
  fin_cases i
  · exact checkedSubset _ _ _ _ tVerified
  · exact checkedSubset _ _ _ _ wVerified

/-- Same batch, empty capture and spend conclusion as Extract6.onBatch. -/
theorem onSubset (z : Exchange.Trace) (i : Fin 2)
    (cert : subset z (offers i) (rootAt i) v2Scan (reference i)) :
    (Pin3.runBatch z offers).val i = replayRows (Q := 2517) ⟨z,[]⟩ (offers i) ∧
    ((Pin3.runBatch z offers).val i).map
      (entryOf (offers i) ((Payment.validated _ _).mpr ⟨(replay_accepts_both i).1,rfl⟩)) =
        some (proverEntry i) ∧ Spend (proverEntry i).pub (proverEntry i).wit := by
  have fixed : (Pin3.runBatch z offers).val i = replayRows (Q := 2517) ⟨z,[]⟩ (offers i) := by
    rw [empty_commits,Pin3.runBatch,bind_val,tabM_val]
    rfl
  refine ⟨fixed,?_⟩
  rw [fixed,empty_commits,recover _ _ _ _ _ cert,← recover _ _ _ _ _ (recorded i)]
  exact (payments i).2.2.2

#print axioms recover
#print axioms checkedSubset
#print axioms recorded
#print axioms onSubset
end V2Model.Extract7
