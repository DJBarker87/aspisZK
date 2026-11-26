import AspisRRSalt146Call

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt146
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145

private theorem opening_congr (f : Fin 3) (t u : FamilyTrace) (i : Fin 262144)
    (input : famAddr f.val t.payload (fun j => t.salts[j]?.getD 0) i.val =
      famAddr f.val u.payload (fun j => u.salts[j]?.getD 0) i.val)
    (answers : t.tree.1.map Prod.snd = u.tree.1.map Prod.snd) :
    opening f t i = opening f u i := by
  simp only [opening, input, answers]

private theorem replay_congr (f : Fin 3) (shown : List (Fin 262144)) (t u : FamilyTrace)
    (root : t.tree.2 = u.tree.2)
    (answers : t.tree.1.map Prod.snd = u.tree.1.map Prod.snd)
    (input : ∀ i ∈ shown,
      famAddr f.val t.payload (fun j => t.salts[j]?.getD 0) i.val =
      famAddr f.val u.payload (fun j => u.salts[j]?.getD 0) i.val) :
    familyReplay f shown t = familyReplay f shown u := by
  apply Prod.ext root
  apply List.map_congr_left
  intro i hi
  exact opening_congr f t u i (input i hi) answers

private theorem renamed_answers (v w : View Bytes State State) (e : Bytes → Bytes)
    (h : w = (v.1.map (fun av => (e av.1,av.2)),v.2)) :
    w.2 = v.2 ∧ w.1.map Prod.snd = v.1.map Prod.snd := by
  rw [h]
  simp only [List.map_map, Function.comp_def]
  exact ⟨True.intro,True.intro⟩

/-- A1 implies equality of the actual root and every selected opening.
The unshown condition is on honest publication, not on adversary queries. -/
theorem family_replay_swap (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (selected : Fin 262144) (replacement : State)
    (shown : List (Fin 262144)) (unshown : ∀ i ∈ shown, i ≠ selected)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement))
    (H : Bytes → State) :
    let fresh := Function.update salts selected replacement
    let e := Equiv.swap (familyLeaf f pay salts selected.val).address
      (familyLeaf f pay fresh selected.val).address
    familyReplay f shown (installedTrace f pay fresh (H ∘ e)) =
      familyReplay f shown (installedTrace f pay salts H) := by
  dsimp only
  have ht := RoundSalt137.tree_read_swap_height18 H
    (familyLeaf f pay salts selected.val).address
    (familyLeaf f pay (Function.update salts selected replacement) selected.val).address
    (familyLeaf f pay salts) (familyLeaf f pay (Function.update salts selected replacement))
    (family_leaf_pairing f pay salts selected replacement oldDistinct newDistinct)
    (RoundSalt128.leaf_nodes_unaffected H _ _ _)
  rw [family_leaf_address, family_leaf_address] at ht
  have inv := renamed_answers _ _ _ ht
  apply replay_congr
  · exact inv.1
  · exact inv.2
  · intro i hi
    simp only [installedTrace, famAddr, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some,
      Function.update_of_ne (unshown i hi)]

/-- The public family data here is extracted from the actual installed run. -/
theorem installed_family_replay_swap (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (selected : Fin 262144) (replacement : State)
    (shown : List (Fin 262144)) (unshown : ∀ i ∈ shown, i ≠ selected)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement))
    (H : Bytes → State) :
    let fresh := Function.update salts selected replacement
    let e := Equiv.swap (familyLeaf f pay salts selected.val).address
      (familyLeaf f pay fresh selected.val).address
    familyReplay f shown ((eval
      (complete (Round102.install (addrR P m s k f) fresh emptyTable) (H ∘ e))
      (family P m s k f pay)).2) =
    familyReplay f shown ((eval
      (complete (Round102.install (addrR P m s k f) salts emptyTable) H)
      (family P m s k f pay)).2) := by
  dsimp only
  rw [family_retains_actual, family_retains_actual]
  exact family_replay_swap f pay salts selected replacement shown unshown oldDistinct newDistinct H

#print axioms family_replay_swap
#print axioms installed_family_replay_swap
end AspisRR.RoundSalt146
end
