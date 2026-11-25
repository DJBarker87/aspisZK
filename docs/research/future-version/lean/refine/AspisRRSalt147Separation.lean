import AspisRRSalt147Attempt

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt147
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146

/-- The selected global update is exactly the selected local salt update. -/
theorem salts_update_same {n : Nat} (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) :
    saltsAt (Function.update v (coordinate m k f i) r) m k f =
      Function.update (saltsAt v m k f) i r := by
  funext j
  by_cases h : j = i
  · subst j; simp only [saltsAt, Function.update_self]
  · have hn : coordinate m k f j ≠ coordinate m k f i := by
      intro eq
      have e := coordinate_injective (show
        (fun x : Fin n × (Fin 8 × (Fin 3 × Fin 262144)) =>
          coordinate x.1 x.2.1 x.2.2.1 x.2.2.2) (m,k,f,j) =
        (fun x : Fin n × (Fin 8 × (Fin 3 × Fin 262144)) =>
          coordinate x.1 x.2.1 x.2.2.1 x.2.2.2) (m,k,f,i) from eq)
      exact h (congrArg (fun x => x.2.2.2) e)
    simp only [saltsAt, Function.update_of_ne h, Function.update_of_ne hn]

/-- All other stages keep exactly their previous salts. -/
theorem salts_update_other {n : Nat} (v : Values n) (m m' : Fin n) (k k' : Fin 8)
    (f f' : Fin 3) (i : Fin 262144) (r : State)
    (ne : (m',k',f') ≠ (m,k,f)) :
    saltsAt (Function.update v (coordinate m k f i) r) m' k' f' = saltsAt v m' k' f' := by
  funext j
  apply Function.update_of_ne
  intro eq
  have e := coordinate_injective (show
    (fun x : Fin n × (Fin 8 × (Fin 3 × Fin 262144)) =>
      coordinate x.1 x.2.1 x.2.2.1 x.2.2.2) (m',k',f',j) =
    (fun x : Fin n × (Fin 8 × (Fin 3 × Fin 262144)) =>
      coordinate x.1 x.2.1 x.2.2.1 x.2.2.2) (m,k,f,i) from eq)
  exact ne (congrArg (fun x => (x.1,x.2.1,x.2.2.1)) e)

theorem salts_injective {n : Nat} (v : Values n) (hv : Function.Injective v)
    (m : Fin n) (k : Fin 8) (f : Fin 3) : Function.Injective (saltsAt v m k f) := by
  intro i j eq
  have e := @coordinate_injective n (m,k,f,i) (m,k,f,j) (hv eq)
  exact congrArg (fun x => x.2.2.2) e

private theorem tree_fixed (H : Bytes → State) (a b : Leaf) (leaf : Nat → Leaf) :
    ∀ h start, (∀ i, start*2^h ≤ i → i < (start+1)*2^h →
      (leaf i).address ≠ a.address ∧ (leaf i).address ≠ b.address) →
    eval (H ∘ Equiv.swap a.address b.address)
      (program nodeC (fun i => (leaf i).address) h start) =
      eval H (program nodeC (fun i => (leaf i).address) h start) := by
  intro h
  induction h with
  | zero =>
      intro start avoid
      have ha := avoid start (by simp) (by simp)
      simp only [program, eval, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
  | succ h ih =>
      intro start avoid
      have left := ih (2*start) (fun i lo hi => avoid i (by
        simp only [pow_succ] at *; nlinarith) (by simp only [pow_succ] at *; nlinarith))
      have right := ih (2*start+1) (fun i lo hi => avoid i (by
        simp only [pow_succ] at *; nlinarith) (by simp only [pow_succ] at *; nlinarith))
      have hn (l r : State) : Equiv.swap a.address b.address (nodeC l r) = nodeC l r :=
        Equiv.swap_apply_of_ne_of_ne (Ne.symm (RoundSalt128.leaf_ne_nodeC a l r))
          (Ne.symm (RoundSalt128.leaf_ne_nodeC b l r))
      simp only [program, eval_bind, left, right, eval, Function.comp_apply, hn]

/-- Other stages cannot read either swapped leaf: their salts differ in both
collision-free worlds, regardless of their payloads. -/
theorem other_trace_fixed {n : Nat} (v : Values n) (m m' : Fin n) (k k' : Fin 8)
    (f f' : Fin 3) (i : Fin 262144) (r : State)
    (oldDistinct : Function.Injective v)
    (newDistinct : Function.Injective (Function.update v (coordinate m k f i) r))
    (ne : (m',k',f') ≠ (m,k,f)) (pay targetPay : Nat → Bytes) (H : Bytes → State) :
    let a := familyLeaf f targetPay (saltsAt v m k f) i.val
    let b := familyLeaf f targetPay (Function.update (saltsAt v m k f) i r) i.val
    installedTrace f' pay (saltsAt v m' k' f') (H ∘ Equiv.swap a.address b.address) =
      installedTrace f' pay (saltsAt v m' k' f') H := by
  dsimp only
  have avoid (j : Fin 262144) : coordinate m' k' f' j ≠ coordinate m k f i := by
    intro eq
    have e := @coordinate_injective n (m',k',f',j) (m,k,f,i) eq
    exact ne (congrArg (fun x => (x.1,x.2.1,x.2.2.1)) e)
  have tree := tree_fixed H
    (familyLeaf f targetPay (saltsAt v m k f) i.val)
    (familyLeaf f targetPay (Function.update (saltsAt v m k f) i r) i.val)
    (familyLeaf f' pay (saltsAt v m' k' f')) 18 0 (by
      intro j lo hi
      have hj : j < 262144 := by simpa using hi
      constructor
      · intro eq
        have hs := Round124.address_salt _ _ eq
        simp only [familyLeaf, familySalt, dite_eq_left hj, dite_eq_left i.isLt, saltsAt] at hs
        exact avoid ⟨j,hj⟩ (oldDistinct hs)
      · intro eq
        have hs := Round124.address_salt _ _ eq
        simp only [familyLeaf, familySalt, dite_eq_left hj, dite_eq_left i.isLt,
          Function.update_self, saltsAt] at hs
        apply avoid ⟨j,hj⟩
        apply newDistinct
        simpa only [Function.update_of_ne (avoid ⟨j,hj⟩), Function.update_self] using hs)
  rw [family_leaf_address] at tree
  simp only [installedTrace, tree]

#print axioms salts_update_same
#print axioms salts_update_other
#print axioms salts_injective
#print axioms other_trace_fixed
end AspisRR.RoundSalt147
end
