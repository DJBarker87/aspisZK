import AspisPrivacyCertificate63_70bl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Canonical original reader coordinate of a native forest ordinal. -/
def treeCoordinate70 (tree : TreeFlavour36s) (n : Nat) : Block33 × Nat :=
  match tree with
  | .c1 => (.prefixTranscript,n)
  | .c2 => (.prefixTranscript,2*2^18+6+n)
  | .folded => (.opening,10+2*2^18+n)

/-- At a tree ordinal, the original site identifies the literal block and
ordinal. This discharges the binding rather than assuming equal readers. -/
theorem tree_site_coordinate70 (tree : TreeFlavour36s) (n : Nat)
    (bound_added : n < PModel.offset 18 19) (b : Block33) (i : Nat)
    (site_added : site33 b i = treeSite33 (treeNumber36s tree) n) :
    (b,i) = treeCoordinate70 tree n := by
  cases tree with
  | c1 =>
    have h := site_c1_inj44 b i n bound_added
      (site_added.trans (prefix_c1_site36s n bound_added).symm)
    exact Prod.ext h.1 h.2
  | c2 =>
    have h := site_c2_inj47 b i n bound_added
      (site_added.trans (prefix_c2_site36s n bound_added).symm)
    exact Prod.ext h.1 h.2
  | folded =>
    have h := site_open_tree_inj47 b i n bound_added
      (site_added.trans (opening_tree_site36s n bound_added).symm)
    exact Prod.ext h.1 h.2

/-- Two actual native reads at one tree site are the very same entry.
This needs neither source safety nor Good nor a stability premise. -/
theorem native_tree_site_entry70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (a b : (Occurrence33 × Bytes) × State)
    (left_added : a ∈ nativeHistory68 s0 store x u)
    (right_added : b ∈ nativeHistory68 s0 store x u)
    (tree : TreeFlavour36s) (k n : Nat) (bound_added : n < PModel.offset 18 19)
    (left_site_added : callSite36s a.1.1 = (k,treeSite33 (treeNumber36s tree) n))
    (right_site_added : callSite36s b.1.1 = (k,treeSite33 (treeNumber36s tree) n)) : a = b := by
  have left_coord := tree_site_coordinate70 tree n bound_added _ _ (congrArg Prod.snd left_site_added)
  have right_coord := tree_site_coordinate70 tree n bound_added _ _ (congrArg Prod.snd right_site_added)
  have label_added : a.1.1 = b.1.1 := Prod.ext
    ((congrArg Prod.fst left_site_added).trans (congrArg Prod.fst right_site_added).symm)
    (left_coord.trans right_coord.symm)
  exact label_eq_of_nodup62 (fun e => e.1.1) _
    (eval_roles_nodup33 _ _ (guarded_range33 (withCoins50 s0 (jointCoins62 u)) store).2)
    a b left_added right_added label_added

#print axioms tree_site_coordinate70
#print axioms native_tree_site_entry70
end PTOP.AspisPrivacyCertificate62
