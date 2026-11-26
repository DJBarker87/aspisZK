import AspisPrivacyCertificate63_70bl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Every original parent on a bounded replay chain occurs as a pair in
that ordered chain. This is the converse direction needed for output
closure; the existing parent_range_memberX goes from replay to source. -/
theorem parent_range_contains70 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (f : Nat → Nat → State) (q : Nat)
    (answer_added : ∀ l, l < 18 → tr block (base+PModel.offset 18 (l+1)+(q/2^l)/2) =
      f (l+1) ((q/2^l)/2)) :
    ∀ n l, l+n ≤ 18 → ∀ r, l ≤ r → r < l+n →
      (frameAddress x (.node (f r (2*((q/2^r)/2))) (f r (2*((q/2^r)/2)+1))),
        f (r+1) ((q/2^r)/2)) ∈
      parentReadsX x tr block base l (q/2^l) (f l (q/2^l))
        ((List.range' l n).map fun j => f j (siblingIndex8 (q/2^j))) := by
  intro n
  induction n with
  | zero => intro l bound r lower upper; omega
  | succ n ih =>
    intro l bound r lower upper
    have lt_added : l < 18 := by omega
    have div_added : (q/2^l)/2 = q/2^(l+1) := by
      rw [Nat.div_div_eq_div_mul,pow_succ]
    simp only [List.range'_succ,List.map_cons,parentReadsX,treeHeightX,List.mem_cons]
    by_cases same_added : r = l
    · subst r
      left
      rw [answer_added l lt_added,parent_frameX]
    · right
      rw [answer_added l lt_added,div_added]
      exact ih (l+1) (by omega) r (by omega) (by omega)

/-- Every native parent of a queried path occurs in the replay, provided
its bounded ORIGINAL reader coordinates have been attached. -/
theorem parent_tree_contains70 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (q : Nat) (query_added : q < 2^18)
    (coordinates_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      tr block (base+PModel.offset 18 l+idx) = PModel.foldRow x (treeBackend36s H tree) d l idx)
    (r : Nat) (level_added : r < 18) :
    (nativeTreeAddress36s x H d tree (r+1) ((q/2^r)/2),
      PModel.foldRow x (treeBackend36s H tree) d (r+1) ((q/2^r)/2)) ∈
    parentReadsX x tr block base 0 q (PModel.foldRow x (treeBackend36s H tree) d 0 q)
      ((List.range 18).map fun j => PModel.foldRow x (treeBackend36s H tree) d j (siblingIndex8 (q/2^j))) := by
  have answer_added (l : Nat) (bound_added : l < 18) :=
    coordinates_added (l+1) ((q/2^l)/2) (by omega) (query_parent_boundsX q l query_added bound_added).2.2.2
  have h := parent_range_contains70 x tr block base (PModel.foldRow x (treeBackend36s H tree) d) q
    answer_added 18 0 (by omega) r (by omega) level_added
  simpa only [nativeTreeAddress36s,Nat.pow_zero,Nat.div_one,← List.range_eq_range'] using h

#print axioms parent_range_contains70
#print axioms parent_tree_contains70
end PTOP.AspisPrivacyCertificate62
