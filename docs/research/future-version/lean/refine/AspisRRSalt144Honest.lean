import AspisRRSalt144Family

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt144
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt46 AspisRR.RoundSalt143
attribute [local instance] Classical.propDecidable

/-- Metadata does not enter the salted leaf address. -/
def familyLeaf (f : Fin 3) (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (i : Nat) : Leaf :=
  { instanceId := ⟨0,0⟩, root := 0, position := i,
    tag := Round84.treeTag (famT f.val), payload := pay i,
    salt := familySalt salts i, label := 0 }

theorem family_leaf_address (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) :
    (fun i => (familyLeaf f pay salts i).address) = famAddr f.val pay (familySalt salts) := rfl

/-- The materialised-stage pairing specialises to the actual family grammar. -/
theorem family_leaf_pairing (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (selected : Fin 262144) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement)) :
    ∀ j < 262144, (familyLeaf f pay (Function.update salts selected replacement) j).address =
      Equiv.swap (familyLeaf f pay salts selected.val).address
        (familyLeaf f pay (Function.update salts selected replacement) selected.val).address
        (familyLeaf f pay salts j).address := by
  intro j hj
  have h := salt_leaf_pairing 18 (familyLeaf f pay (fun _ => 0)) salts selected
    replacement oldDistinct newDistinct j hj
  simpa only [saltLeaves, show (2:Nat)^18 = 262144 from rfl,
    dite_eq_left hj, dite_eq_left selected.isLt, familyLeaf, familySalt] using h

/-- Tree histories contain no derivation key, so the prefix-answer update has
no effect on their answer fields. -/
theorem tree_history_map (H : Bytes → State) (leaf : Nat → Leaf)
    (d : Bytes) (replacement : State) (rename : Bytes → Bytes)
    (hl : ∀ i, (leaf i).address ≠ d) (hn : ∀ l r, nodeC l r ≠ d) :
    ∀ height i,
      (eval H (program nodeC (fun j => (leaf j).address) height i)).1.map
        (fun av => if av.1 = d then (av.1,replacement) else (rename av.1,av.2)) =
      (eval H (program nodeC (fun j => (leaf j).address) height i)).1.map
        (fun av => (rename av.1,av.2)) := by
  intro height
  induction height with
  | zero => intro i; simp only [program, eval, List.map_cons, List.map_nil, ite_eq_right (hl i)]
  | succ height ih =>
    intro i
    simp only [program, eval_bind, eval, List.map_append, List.map_cons, List.map_nil,
      ih, ite_eq_right (hn _ _)]

/-- A1 at the installed honest-family stage, including its derivation reads. -/
theorem honest_stage_swap (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (selected : Fin 262144) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement))
    (H : Bytes → State) :
    let derive := fun i : Fin 262144 => addrR P m s k f i
    let fresh := Function.update salts selected replacement
    let a := famAddr f.val pay (familySalt salts) selected.val
    let b := famAddr f.val pay (familySalt fresh) selected.val
    let swap := Equiv.swap a b
    let K := complete (Round102.install derive salts emptyTable) H
    let K' := complete (Round102.install derive fresh emptyTable) (H ∘ swap)
    eval K' (orderedFamily P m s k f pay) =
      ((eval K (orderedFamily P m s k f pay)).1.map (fun av =>
        if av.1 = derive selected then (av.1,replacement) else (swap av.1,av.2)),
       (eval K (orderedFamily P m s k f pay)).2) := by
  dsimp only
  rw [installed_family_history, installed_family_history]
  let a := famAddr f.val pay (familySalt salts) selected.val
  let b := famAddr f.val pay (familySalt (Function.update salts selected replacement)) selected.val
  let swap := Equiv.swap a b
  have addrAt : ∀ v i, (familyLeaf f pay v i).address = famAddr f.val pay (familySalt v) i :=
    fun _ _ => rfl
  have tree := RoundSalt137.tree_read_swap_bounded H a b
    (familyLeaf f pay salts) (familyLeaf f pay (Function.update salts selected replacement))
    (RoundSalt128.leaf_nodes_unaffected H (familyLeaf f pay salts selected.val)
      (familyLeaf f pay (Function.update salts selected replacement) selected.val) _) 18 0
    (by simpa only [zero_add, one_mul, a, b, addrAt, show (2:Nat)^18 = 262144 from rfl] using
      family_leaf_pairing f pay salts selected replacement oldDistinct newDistinct)
  rw [family_leaf_address, family_leaf_address] at tree
  change eval (H ∘ swap) _ = _ at tree
  have prefixLog :
      (List.ofFn (fun i : Fin 262144 => (addrR P m s k f i, salts i))).map
        (fun av => if av.1 = addrR P m s k f selected then (av.1,replacement)
          else (swap av.1,av.2)) =
      List.ofFn (fun i => (addrR P m s k f i, Function.update salts selected replacement i)) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    dsimp only [Function.comp_apply]
    by_cases hi : i = selected
    · subst i; simp only [ite_eq_left rfl, Function.update_self]
    · have hd : addrR P m s k f i ≠ addrR P m s k f selected :=
        fun eq => hi (family_derivation_injective P m s k f eq)
      have ha : addrR P m s k f i ≠ a :=
        Ne.symm (leaf_ne_family_derivation P m s k f i (familyLeaf f pay salts selected.val))
      have hb : addrR P m s k f i ≠ b :=
        Ne.symm (leaf_ne_family_derivation P m s k f i
          (familyLeaf f pay (Function.update salts selected replacement) selected.val))
      simp only [Function.comp_apply, ite_eq_right hd, Function.update_of_ne hi,
        swap, Equiv.swap_apply_of_ne_of_ne ha hb]
  have tm := tree_history_map H (familyLeaf f pay salts) (addrR P m s k f selected)
    replacement swap (fun i => leaf_ne_family_derivation P m s k f selected _)
    (fun l r => node_ne_family_derivation P m s k f selected l r) 18 0
  rw [family_leaf_address] at tm
  change (_ ++ (eval (H ∘ swap) _).1, (eval (H ∘ swap) _).2) =
    (((List.ofFn (fun i : Fin 262144 => (addrR P m s k f i, salts i))) ++
      (eval H (program nodeC (famAddr f.val pay (familySalt salts)) 18 0)).1).map
        (fun av => if av.1 = addrR P m s k f selected then (av.1,replacement)
          else (swap av.1,av.2)), _)
  simp only [List.map_append, prefixLog, tm]
  rw [tree]

#print axioms family_leaf_address
#print axioms family_leaf_pairing
#print axioms tree_history_map
#print axioms honest_stage_swap
end AspisRR.RoundSalt144
end
