import extract6.AnyScan

noncomputable section
namespace V2Model.Extract7
open V2Model.Extract6 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3
open V2.Sound.RO.Exchange.Strict.Run V2.Campaign V2.Eliminate V2.Dense V2.Sound.Geom
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def selected (inp : ConcreteInput) (sc : Scan) :=
  (sc.order.filter (good inp)).take 256

private theorem contains {α : Type} [DecidableEq α] [Fintype α]
    (l : List α) (h : l.toFinset = Finset.univ) (i : α) : i ∈ l :=
  List.mem_toFinset.mp (by rw [h]; exact Finset.mem_univ i)

theorem enough (inp : ConcreteInput) (sc : Scan) (ok : first.all (good inp) = true) :
    (selected inp sc).length = 256 := by
  let l := sc.order.filter (good inp)
  have sub : first.toFinset ⊆ l.toFinset := by
    intro i hi
    have mem : i ∈ sc.order := contains _ sc.all i
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨mem,List.all_eq_true.mp ok i (List.mem_toFinset.mp hi)⟩)
  have many := (Finset.card_le_card sub).trans (List.toFinset_card_le l)
  rw [List.toFinset_card_of_nodup distinct,first_len] at many
  exact (List.length_take).trans (min_eq_left many)

theorem evaluatedAt (z : Exchange.Trace) (a : Offer) (sc : Scan) (rc : ExtractedTranscript)
    (hr : replay (indexByteTraceM z).val a = some rc) :
    run z a sc = afterPick
      (inputOf rc (decode (atRoots (indexByteTraceM z).val.merkle rc.roots)))
      (selected (inputOf rc (decode (atRoots (indexByteTraceM z).val.merkle rc.roots))) sc) := by
  unfold Extract6.replay at hr
  rw [replay_eq] at hr
  rw [Extract6.run,readD1M,bind_val,hr]
  dsimp only
  rw [bind_val,bind_val,← atRoots_eq,← decode_eq,run_eq,filterFibresM2,filterTakeM_val]
  rfl

theorem hasAnswer (z : Exchange.Trace) (a : Offer) (root : Digest) (y : Witness M)
    (ok : check z a root y = true) (sc : Scan) :
    ∃ w, run z a sc = some w := by
  obtain ⟨rc,hr,_⟩ := (check_sound z a root y ok).1
  let inp := inputOf rc (decode (atRoots (indexByteTraceM z).val.merkle rc.roots))
  unfold check at ok
  simp only [index_eq,hr,Bool.and_eq_true,leaves,cache_eq,memo_eq] at ok
  have len := enough inp sc ok.1.2
  have reg := regularAt inp _ len ((sc.distinct.filter (good inp)).take)
  obtain ⟨B,hB,_⟩ := sweep_correct (todo := order) _ reg
    (fun j hj => (hj (complete j)).elim)
  rw [evaluatedAt _ _ _ _ hr]
  change ∃ w, afterPick inp (selected inp sc) = some w
  rw [afterPick,dite_eq_left len]
  change ∃ w, finish (matAt inp (indices _ len)) = some w
  rw [finish,solveM_val,hB]
  exact ⟨_,rfl⟩

/-- Only equations on the 256 indices actually chosen by the reader. -/
def selectedFits (inp : ConcreteInput) (sc : Scan) (y : Witness M) :=
  ∀ u ∈ selected inp sc, ∀ j : Channel,
    action (channel y j) (assembleRowM2 v2TableA v2TableB inp.baseWord u).val =
      (assembleRowM2 v2TableA v2TableB inp.baseWord u).val (.inr j)

theorem selectedRows (inp : ConcreteInput) (sc : Scan) (y : Witness M)
    (len : (selected inp sc).length = 256) (eq : selectedFits inp sc y) :
    afterPick inp (selected inp sc) = some y := by
  rw [afterPick,dite_eq_left len]
  change finish (matAt inp (indices _ len)) = some y
  apply finish_eq _ _ (regularAt inp _ len ((sc.distinct.filter (good inp)).take))
  intro j r
  rw [row_eq_at]
  exact eq (indices _ len r) ((V2.Dense.range _ len _).mp ⟨r,rfl⟩) j

theorem blank {k : ℕ} (z : Exchange.Trace) (b : Fin k → Offer) (i : Fin k)
    (empty : (b i).proof = []) : (Pin3.runBatch z b).val i = none := by
  have fmt (pub : Exchange.Bytes) : (checkFormatM pub []).val = false := by
    simp [checkFormatM,bind_val]
  rw [Pin3.runBatch,bind_val,tabM_val]
  dsimp only
  rw [readD1M,empty,bind_val,replayByteTranscriptM,bind_val,fmt]
  rfl

#print axioms hasAnswer
#print axioms selectedRows
#print axioms blank
end V2Model.Extract7
