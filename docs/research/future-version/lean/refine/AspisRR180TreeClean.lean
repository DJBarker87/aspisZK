import AspisRR180Fresh

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round180
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179
attribute [local instance] Classical.propDecidable
attribute [local irreducible] perfect program Round174.stagedTable fixedLeaf

theorem partial_of_oracle (installed current : Table Bytes State) (H : Bytes → State)
    (tr : List (Bytes × State))
    (agree : ∀ input value, installed input = some value → H input = value)
    (consistent : ∀ e ∈ tr, e.2 = H e.1) (distinct : (tr.map Prod.fst).Nodup)
    (missing : ∀ input ∈ tr.map Prod.fst, installed input = none → current input = none) :
    PartialFresh installed current tr := by
  induction tr generalizing current with
  | nil => trivial
  | cons e es ih =>
    have nd := List.nodup_cons.mp distinct
    refine ⟨?_,ih (put current e.1 e.2)
      (fun e he => consistent e (List.mem_cons_of_mem _ he)) nd.2 ?_⟩
    · cases hit : installed e.1 with
      | none => exact missing e.1 List.mem_cons_self hit
      | some value => exact (consistent e List.mem_cons_self).trans (agree e.1 value hit)
    · intro input mem absent
      have ne : input ≠ e.1 := by intro eq; subst input; exact nd.1 mem
      simpa only [put,if_neg ne] using missing input (List.mem_cons_of_mem _ mem) absent

theorem fixed_leaf_coords (salt : Fin Round168.Fixed.N → State)
    (good : Function.Injective salt) (a b : Fin 2) (i j : Nat)
    (hi : i < Round168.Fixed.L) (hj : j < Round168.Fixed.L)
    (same : fixedLeaf salt a i = fixedLeaf salt b j) : a = b ∧ i = j := by
  have coords := Round166.leafAddress_injective salt good (by
    simpa only [fixedLeaf] using same)
  have ai := leafCoord_parts a i hi
  have bj := leafCoord_parts b j hj
  have v := congrArg Fin.val coords
  have call : a.val = b.val := by rw [← ai.1,← bj.1,v]
  have pos : i = j := by rw [← ai.2,← bj.2,v]
  exact ⟨Fin.ext call,pos⟩

theorem clean_fixed_trees (salt : Fin Round168.Fixed.N → State)
    (good : Function.Injective salt) (H : Bytes → State)
    (clean : ∀ x ∈ (perfect 18 0).inputs (fixedLeaf salt 0) H ++
        (perfect 18 0).inputs (fixedLeaf salt 1) H,
      ∀ y ∈ (perfect 18 0).inputs (fixedLeaf salt 0) H ++
        (perfect 18 0).inputs (fixedLeaf salt 1) H, H x = H y → x = y) :
    ((perfect 18 0).inputs (fixedLeaf salt 0) H).Nodup ∧
    ((perfect 18 0).inputs (fixedLeaf salt 1) H).Nodup ∧
    (∀ x ∈ (perfect 18 0).inputs (fixedLeaf salt 0) H,
      ∀ y ∈ (perfect 18 0).inputs (fixedLeaf salt 1) H, x ≠ y) := by
  have bound (i : Nat) (mem : i ∈ (perfect 18 0).leaves) : i < Round168.Fixed.L := by
    simpa only [Nat.zero_add,Nat.one_mul,show (2:Nat)^18 = Round168.Fixed.L from rfl] using
      (perfect_leaf_bounds 18 0 i mem).2
  have width (a : Fin 2) (i : Nat) : (fixedLeaf salt a i).length = 514 := by
    simpa only [fixedLeaf] using Round166.leafAddress_length salt (leafCoord a i)
  have localClean (a : Fin 2) : ∀ x ∈ (perfect 18 0).inputs (fixedLeaf salt a) H,
      ∀ y ∈ (perfect 18 0).inputs (fixedLeaf salt a) H, H x = H y → x = y := by
    have cases : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases cases with rfl|rfl
    · exact fun x hx y hy => clean x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)
    · exact fun x hx y hy => clean x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)
  have nd (a : Fin 2) : ((perfect 18 0).inputs (fixedLeaf salt a) H).Nodup :=
    inputs_nodup _ H _ (width a) (perfect_leaves_nodup 18 0)
      (fun i hi j hj eq => (fixed_leaf_coords salt good a a i j (bound i hi) (bound j hj) eq).2)
      (localClean a)
  refine ⟨nd 0,nd 1,SeparateTrees.inputs_disjoint _ _ H _ _ (width 0) (width 1) ?_ clean⟩
  intro i hi j hj eq
  have impossible := (fixed_leaf_coords salt good 0 1 i j (bound i hi) (bound j hj) eq).1
  exact (by decide : (0:Fin 2) ≠ 1) impossible

theorem leaf_in_inputs (a : Nat → Bytes) (H : Bytes → State) (tree : Round176.HashTree)
    (i : Nat) (mem : i ∈ tree.leaves) : a i ∈ tree.inputs a H := by
  induction tree with
  | leaf j => cases List.mem_singleton.mp mem; exact List.mem_cons_self
  | node l r il ir =>
    rcases List.mem_append.mp mem with left|right
    · exact List.mem_append_left _ (List.mem_append_left _ (il left))
    · exact List.mem_append_left _ (List.mem_append_right _ (ir right))

theorem perfect_leaf_mem (n i j : Nat) (lo : i*2^n ≤ j) (hi : j < (i+1)*2^n) :
    j ∈ (perfect n i).leaves := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero,Nat.mul_one] at lo hi
    have eq : j = i := by omega
    simp only [perfect,leaves,List.mem_singleton,eq]
  | succ n ih =>
    rw [pow_succ] at lo hi
    change j ∈ (perfect n (2*i)).leaves ++ (perfect n (2*i+1)).leaves
    by_cases left : j < (2*i+1)*2^n
    · exact List.mem_append_left _ (ih (2*i) (by nlinarith) left)
    · exact List.mem_append_right _ (ih (2*i+1) (by omega) (by nlinarith))

theorem openings_in_tree (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (entry : Bytes × State)
    (mem : entry ∈ (eval H (openings (fixedLeaf salt a))).1) :
    entry.1 ∈ (perfect 18 0).inputs (fixedLeaf salt a) H := by
  rw [openings_eval] at mem
  rcases List.mem_cons.mp mem with eq|mem
  · cases eq
    exact leaf_in_inputs _ H _ 0 (perfect_leaf_mem 18 0 0 (by decide) (by decide))
  · cases List.mem_singleton.mp mem
    exact leaf_in_inputs _ H _ 1 (perfect_leaf_mem 18 0 1 (by decide) (by decide))

#print axioms partial_of_oracle
#print axioms fixed_leaf_coords
#print axioms clean_fixed_trees
#print axioms leaf_in_inputs
#print axioms perfect_leaf_mem
#print axioms openings_in_tree
end AspisRR.Round180
end
