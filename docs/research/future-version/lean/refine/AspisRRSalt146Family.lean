import AspisRRSalt145End
import AspisRRSalt144Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt146
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145

/-- Internal retained data; only `familyReplay` below is public. -/
structure FamilyTrace where
  salts : List State
  payload : Nat → Bytes
  tree : View Bytes State State

def retainTree (salts : List State) (pay : Nat → Bytes)
    (tree : Program Bytes State State) : Program Bytes State FamilyTrace :=
  bind (Round87.capture tree) fun v => .done ⟨salts,pay,v⟩

private theorem retainTree_eval (H : Bytes → State) (salts : List State)
    (pay : Nat → Bytes) (tree : Program Bytes State State) :
    eval H (retainTree salts pay tree) = ((eval H tree).1, ⟨salts,pay,eval H tree⟩) := by
  simp only [retainTree, eval_bind, Round87.capture_eval, eval, List.append_nil]

def family (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) : Program Bytes State FamilyTrace :=
  bind (readList (famInputs P m s k f)) fun salts =>
  retainTree salts pay (program nodeC (famAddr f.val pay (fun i => salts[i]?.getD 0)) 18 0)

def projectFamilyView (v : View Bytes State FamilyTrace) : View Bytes State State :=
  (v.1,v.2.tree.2)

private theorem derive_tree_projection (H : Bytes → State)
    (derive : Program Bytes State (List State)) (pay : Nat → Bytes)
    (build : List State → Program Bytes State State) :
    projectFamilyView (eval H (bind derive (fun salts => retainTree salts pay (build salts)))) =
      eval H (bind derive build) := by
  simp only [projectFamilyView, eval_bind, retainTree_eval]

/-- Projection preserves the entire ordered read history, not just the root. -/
theorem family_projection (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (H : Bytes → State) :
    projectFamilyView (eval H (family P m s k f pay)) =
      eval H (orderedFamily P m s k f pay) :=
  derive_tree_projection H (readList (famInputs P m s k f)) pay
    (fun salts => program nodeC (famAddr f.val pay (fun i => salts[i]?.getD 0)) 18 0)

/-- Postorder positions of a leaf and its sibling subtree roots, bottom up.
These are read positions in the retained tree, never additional oracle reads. -/
def openingSlots : Nat → Nat → Nat × List Nat
  | 0, _ => (0,[])
  | h+1, i =>
      if i < 2^h then
        let q := openingSlots h i
        (q.1, q.2 ++ [2 * AspisRR.Round89.cellCount h - 1])
      else
        let q := openingSlots h (i-2^h)
        (AspisRR.Round89.cellCount h + q.1,
         q.2.map (AspisRR.Round89.cellCount h + ·) ++ [AspisRR.Round89.cellCount h - 1])

structure Opening where
  position : Fin 262144
  leafInput : Bytes
  label : State
  siblings : List State

def opening (f : Fin 3) (t : FamilyTrace) (i : Fin 262144) : Opening :=
  let slots := openingSlots 18 i.val
  let answers := t.tree.1.map Prod.snd
  ⟨i, famAddr f.val t.payload (fun j => t.salts[j]?.getD 0) i.val,
    answers[slots.1]?.getD 0, slots.2.map (fun j => answers[j]?.getD 0)⟩

/-- Public family data consists of the actual root and the selected openings.
In particular it contains neither the full salt tape nor the tree input log. -/
def familyReplay (f : Fin 3) (shown : List (Fin 262144)) (t : FamilyTrace) :
    State × List Opening := (t.tree.2, shown.map (opening f t))

/-- Named materialisation of the actual installed family output. -/
def installedTrace (f : Fin 3) (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (H : Bytes → State) : FamilyTrace :=
  ⟨List.ofFn salts, pay,
    eval H (program nodeC (famAddr f.val pay (familySalt salts)) 18 0)⟩

theorem family_retains_actual (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (H : Bytes → State)
    (salts : Fin 262144 → State) :
    (eval (complete (Round102.install (addrR P m s k f) salts emptyTable) H)
      (family P m s k f pay)).2 = installedTrace f pay salts H := by
  let K := complete (Round102.install (addrR P m s k f) salts emptyTable) H
  have hk : ∀ i, K (addrR P m s k f i) = salts i := fun i =>
    complete_cached _ _ _ _ (Round102.install_at _
      (family_derivation_injective P m s k f) salts emptyTable i)
  have vals : (famInputs P m s k f).map K = List.ofFn salts := by
    simp only [famInputs, List.map_ofFn, Function.comp_def, hk]
  have lookup : (fun i => (List.ofFn salts)[i]?.getD 0) = familySalt salts := by
    funext i
    by_cases hi : i < 262144
    · simp only [familySalt, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
    · simp only [familySalt, List.getElem?_ofFn, dite_eq_right hi, Option.getD_none]
  change (eval K _).2 = _
  simp only [family, eval_bind, retainTree_eval, readList_eval, vals, lookup]
  have ht := tree_eval_installed P m s k f salts H (familyLeaf f pay salts) 18 0
  rw [family_leaf_address] at ht
  change FamilyTrace.mk _ _ (eval K _) = _
  rw [ht]
  rfl

#print axioms family_projection
#print axioms family_retains_actual
end AspisRR.RoundSalt146
end
