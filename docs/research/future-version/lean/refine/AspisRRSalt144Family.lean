import AspisRRSalt143Pair

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt144
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt46 AspisRR.RoundSalt143

/-- The total salt lookup used by the installed family. -/
def familySalt (v : Fin 262144 → State) (i : Nat) : State :=
  if hi : i < 262144 then v ⟨i,hi⟩ else 0

theorem family_derivation_injective (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) : Function.Injective (addrR P m s k f) := by
  intro i j h
  obtain ⟨_, _, _, hi, _⟩ := AspisRR.Round123.salt_fields _ _ _ _ _ _ _ _ _ _ h
  exact RoundSalt2.idx32_injective hi

theorem leaf_ne_family_derivation (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) (i : Fin 262144) (l : Leaf) :
    l.address ≠ addrR P m s k f i := by
  intro eq
  have h := congrArg List.head? eq
  rw [PVSim.Round23.leaf_exact] at h
  simp [addrR, Round121.saltFrame, AspisRR.Round123.salt_domain,
    Round84.privateTag] at h

theorem node_ne_family_derivation (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) (i : Fin 262144) (l r : State) :
    nodeC l r ≠ addrR P m s k f i := by
  intro eq
  have h := congrArg List.head? eq
  simp [nodeC, addrR, Round121.saltFrame, AspisRR.Round123.salt_domain,
    Round84.privateTag] at h

/-- Complete tree histories depend only on leaf and node answers. -/
theorem tree_eval_congr (H K : Bytes → State) (leaf : Nat → Leaf)
    (hl : ∀ i, K (leaf i).address = H (leaf i).address)
    (hn : ∀ l r, K (nodeC l r) = H (nodeC l r)) :
    ∀ height i, eval K (program nodeC (fun j => (leaf j).address) height i) =
      eval H (program nodeC (fun j => (leaf j).address) height i) := by
  intro height
  induction height with
  | zero => intro i; simp only [program, eval, hl]
  | succ height ih => intro i; simp only [program, eval_bind, ih, eval, hn]

/-- Installing derivation answers never changes a tree query. -/
theorem tree_eval_installed (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (salts : Fin 262144 → State) (H : Bytes → State)
    (leaf : Nat → Leaf) (height i : Nat) :
    eval (complete (Round102.install (addrR P m s k f) salts emptyTable) H)
      (program nodeC (fun j => (leaf j).address) height i) =
      eval H (program nodeC (fun j => (leaf j).address) height i) := by
  apply tree_eval_congr
  · intro j
    rw [complete, Round102.install_outside _ _ _ _
      (fun b => Ne.symm (leaf_ne_family_derivation P m s k f b (leaf j)))]
    rfl
  · intro l r
    rw [complete, Round102.install_outside _ _ _ _
      (fun b => Ne.symm (node_ne_family_derivation P m s k f b l r))]
    rfl

/-- Exact characteristic equation including the derivation-read prefix. -/
theorem installed_family_history (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (H : Bytes → State) :
    let tree := eval H (program nodeC (famAddr f.val pay (familySalt salts)) 18 0)
    eval (complete (Round102.install (addrR P m s k f) salts emptyTable) H)
      (orderedFamily P m s k f pay) =
      (List.ofFn (fun i : Fin 262144 => (addrR P m s k f i, salts i)) ++ tree.1, tree.2) := by
  dsimp only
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
  have logs : (famInputs P m s k f).map (fun a => (a, K a)) =
      List.ofFn (fun i => (addrR P m s k f i, salts i)) := by
    simp only [famInputs, List.map_ofFn, Function.comp_def, hk]
  change eval K (orderedFamily P m s k f pay) = _
  simp only [orderedFamily, eval_bind, readList_eval, vals, logs, lookup]
  change (_ ++ (eval K _).1, (eval K _).2) = _
  have ht := tree_eval_installed P m s k f salts H
    (fun i => { instanceId := ⟨0,0⟩, root := 0, position := i,
                tag := Round84.treeTag (famT f.val), payload := pay i,
                salt := familySalt salts i, label := 0 }) 18 0
  have ha : (fun i => ({ instanceId := ⟨0,0⟩, root := 0, position := i,
      tag := Round84.treeTag (famT f.val), payload := pay i,
      salt := familySalt salts i, label := 0 } : Leaf).address) =
      famAddr f.val pay (familySalt salts) := rfl
  rw [ha] at ht
  change eval K (program nodeC (famAddr f.val pay (familySalt salts)) 18 0) = _ at ht
  rw [ht]

#print axioms family_derivation_injective
#print axioms leaf_ne_family_derivation
#print axioms node_ne_family_derivation
#print axioms tree_eval_congr
#print axioms tree_eval_installed
#print axioms installed_family_history
end AspisRR.RoundSalt144
end
