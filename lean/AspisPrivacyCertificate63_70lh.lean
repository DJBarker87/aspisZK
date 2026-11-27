import AspisPrivacyCertificate63_70lg
import AspisPrivacyCertificate63_70fr
import AspisPrivacyCertificate63_70kw
import AspisPrivacyCertificate63_70kn
import AspisPrivacyCertificate63_70f
import AspisPrivacyCertificate63_70kt
import AspisPrivacyCertificate63_70kq
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeReadback47P
open PTOP.ComposeArithmetic24P PVSim.PreludeJoin AspisRR.Fixed
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

set_option maxRecDepth 4096
/-- Symbolic enumeration of a parent path. The induction is on a small
list spine; no native transcript induction or recurrence evaluation occurs. -/
theorem parent_range_enumeration70 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (f : Nat → Nat → State) (q : Nat)
    (answer_added : ∀ l, l < 18 → tr block (base+PModel.offset 18 (l+1)+(q/2^l)/2) =
      f (l+1) ((q/2^l)/2)) :
    ∀ n l, l+n ≤ 18 →
      parentReadsX x tr block base l (q/2^l) (f l (q/2^l))
        ((List.range' l n).map fun j => f j (siblingIndex8 (q/2^j))) =
      (List.range' l n).map (fun r =>
        (AspisRR.Repaired.frameAddress x (.node (f r (2*((q/2^r)/2))) (f r (2*((q/2^r)/2)+1))),
         f (r+1) ((q/2^r)/2))) := by
  intro n
  induction n with
  | zero => intro l bound; rfl
  | succ n ih =>
    intro l bound
    have lt_added : l < 18 := by omega
    have div_added : (q/2^l)/2 = q/2^(l+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]
    simp only [List.range'_succ,List.map_cons,parentReadsX,treeHeightX]
    rw [answer_added l lt_added,parent_frameX]
    congr 1
    rw [div_added]
    exact ih (l+1) (by omega)

/-- Complete original native path, including its leaf and eighteen parents. -/
theorem path_tree_enumeration70 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (H : Hash) (d : PModel.Input) (tree : TreeFlavour36s)
    (q : Nat) (query_added : q < 2^18)
    (coordinates_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      tr block (base+PModel.offset 18 l+idx) = PModel.foldRow x (treeBackend36s H tree) d l idx) :
    pathReadsX x tr block base
      (TreeOpening8.mk (publicationTree70 tree) q
        ⟨treeTag36s tree,d.payload q,d.salt q,PModel.leafWord x (treeBackend36s H tree) d q⟩
        ((List.range 18).map fun l => PModel.foldRow x (treeBackend36s H tree) d l (siblingIndex8 (q/2^l)))) =
      (nativeTreeAddress36s x H d tree 0 q,PModel.foldRow x (treeBackend36s H tree) d 0 q) ::
      ((List.range 18).map fun l =>
        (nativeTreeAddress36s x H d tree (l+1) (q/2^(l+1)),
          PModel.foldRow x (treeBackend36s H tree) d (l+1) (q/2^(l+1)))) := by
  have answers (l : Nat) (lb : l < 18) := coordinates_added (l+1) ((q/2^l)/2) (by omega)
    (query_parent_boundsX q l query_added lb).2.2.2
  have parents := parent_range_enumeration70 x tr block base (PModel.foldRow x (treeBackend36s H tree) d) q answers 18 0 (by omega)
  simp only [Nat.pow_zero,Nat.div_one,←List.range_eq_range'] at parents
  simp only [pathReadsX]
  change (nativeTreeAddress36s x H d tree 0 q,PModel.foldRow x (treeBackend36s H tree) d 0 q) ::
    parentReadsX x tr block base 0 q (PModel.foldRow x (treeBackend36s H tree) d 0 q)
      ((List.range 18).map fun l => PModel.foldRow x (treeBackend36s H tree) d l (siblingIndex8 (q/2^l))) = _
  rw [parents]
  congr 1
  apply List.map_congr_left
  intro l lm
  rw [show q/2^(l+1) = (q/2^l)/2 by rw [Nat.div_div_eq_div_mul,pow_succ]]
  rfl

#print axioms parent_range_enumeration70
#print axioms path_tree_enumeration70
end PTOP.AspisPrivacyCertificate62
