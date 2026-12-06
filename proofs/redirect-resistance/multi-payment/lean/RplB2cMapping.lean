import RplB2cClosure

/-! The W2 own list is decoded from the actual replaced publication's siblings.
The depth-18 seed answer is never overwritten by below-root tasks. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.B2c
open PVSim PVSim.Causal PVSim.Prelude V1Close PTOP.ComposeReplayX
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem path_siblings_congr {A D : Type} (a : A) (left right : Nat → D) (n pos : Nat)
    (same : ∀ m < n, left m = right m) : path a left n pos = path a right n pos := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    simp only [path]
    split <;> rw [same n (by omega),ih _ (fun m hm => same m (by omega))]

/-- Keep the height symbolic while comparing publication encodings. -/
def openingPathAt (height : Nat) (o : TreeOpening8) : WOpening Bytes State height :=
  path (AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt)
    (fun n => o.siblings.getD n (fun _ => 0)) height o.position

def publishedOwnAt (height : Nat) (pub : PVSim.Causal.Publication) (t : Fin 3) :
    List (WOpening Bytes State height) := pub.openings.map fun q => openingPathAt height (opening q t)

def ownAt (height : Nat) (tr : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3) :
    List (WOpening Bytes State height) := pub.openings.map fun q =>
  let o := opening q t
  path (AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt)
    (fun n => labels tr t n (siblingIndex8 (o.position/2^n))) height o.position

def publishedOwn (pub : PVSim.Causal.Publication) (t : Fin 3) : List (WOpening Bytes State 18) :=
  publishedOwnAt 18 pub t

theorem replaceOpening_path (height : Nat) (hh : height ≤ 18) (tr : TreeReader) (t : Fin 3) (o : TreeOpening8) :
    openingPathAt height (replaceOpening tr t o) = path
      (AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt)
      (fun n => labels tr t n (siblingIndex8 (o.position/2^n))) height o.position := by
  dsimp only [openingPathAt,replaceOpening]
  apply path_siblings_congr
  intro n hn
  have hn' : n < 18 := by omega
  change (((List.range 18).map (fun m => labels tr t m (siblingIndex8 (o.position/2^m))))[n]?).getD
    (fun _ => 0) = _
  simp only [List.getElem?_map,List.getElem?_range,hn',ite_true,Option.map_some,Option.getD_some]

theorem replace_query_opening (tr : TreeReader) (q : QueryOpening8) (t : Fin 3) :
    opening {q with c1 := replaceOpening tr 0 q.c1, c2 := replaceOpening tr 1 q.c2, folded := replaceOpening tr 2 q.folded} t = replaceOpening tr t (opening q t) := by
  fin_cases t <;> simp [opening]

theorem published_own_at_eq (height : Nat) (hh : height ≤ 18) (tr : TreeReader)
    (pub : PVSim.Causal.Publication) (t : Fin 3) :
    publishedOwnAt height (replacePublication tr pub) t = ownAt height tr pub t := by
  simp only [publishedOwnAt,replacePublication,List.map_map,ownAt]
  apply List.map_congr_left
  intro q hq
  dsimp only [Function.comp_apply]
  rw [replace_query_opening]
  exact replaceOpening_path height hh tr t (opening q t)

theorem published_own_eq (tr : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3) :
    publishedOwn (replacePublication tr pub) t = own tr pub t :=
  published_own_at_eq 18 le_rfl tr pub t

theorem root_label_untouched (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (t : Fin 3) :
    labels (execute K (treeTasks pub) before).1 t treeHeightX 0 = labels before t treeHeightX 0 := by
  apply execute_untouched K (treeTasks pub) before (treeSlot t treeHeightX 0)
  intro a ha same
  obtain ⟨u,n,j,hn,hj,eq⟩ := task_target pub a ha
  have hs := slot_injective u t n treeHeightX (j/2^n) 0 (by omega) le_rfl
    (quotient_width j n (by omega) (bounded u j hj)) (by simp [PModel.width]) (eq.symm.trans same)
  omega

#print axioms path_siblings_congr
#print axioms replaceOpening_path
#print axioms replace_query_opening
#print axioms published_own_at_eq
#print axioms published_own_eq
#print axioms root_label_untouched
end ManySpend.Rpl.B2c
