import AspisRR186Full
import AspisRR183PublicReference

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round186
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

instance coinsNonempty : Nonempty (Fin Round168.coinCount) :=
  ⟨⟨0, Fintype.card_pos⟩⟩

/-- The private carrier: coins, salt vector, eligible labels, and one
non-dependent sample of each honest tree. -/
abbrev V : Type := Fin Round168.coinCount × ((Fin Round168.Fixed.N → State) × Lab)
abbrev X (tree : Round176.HashTree) : Type := V × (FullTree tree × FullTree tree)

def guardsX (tree : Round176.HashTree) (x : X tree) : List State :=
  saltList x.1.2.1 0 ++ childListG (leafVal 0 x.1.2.2) tree x.2.1 ++
    saltList x.1.2.1 1 ++ childListG (leafVal 1 x.1.2.2) tree x.2.2

def dangerX (tree : Round176.HashTree) (x : X tree) (input : Bytes) : Prop :=
  (∃ j, Round56.SuppliedLabel input (x.1.2.2 j)) ∨
    Round167.secretInput (Round168.decodeCoins x.1.1) Round168.seedCandidate input ∨
    ∃ value ∈ guardsX tree x, bytes value = Round123.seedSuffix (Round176.touchCandidate input)

theorem leaves_length_perfect (n i : Nat) : (perfect n i).leaves.length = 2^n := by
  induction n generalizing i with
  | zero => simp [perfect, Round176.HashTree.leaves]
  | succ n ih => simp only [perfect, Round176.HashTree.leaves, List.length_append, ih]; ring

theorem internal_perfect (n i : Nat) : internal (perfect n i) + 1 = 2^n := by
  induction n generalizing i with
  | zero => simp [perfect, internal]
  | succ n ih =>
    have a := ih (2*i)
    have b := ih (2*i+1)
    simp only [perfect, internal]
    rw [pow_succ]
    omega

theorem guards_length (tree : Round176.HashTree) (hi : internal tree = 262143) (x : X tree) :
    (guardsX tree x).length = 1048574 := by
  have l := leaves_length_perfect 18 0
  simp only [guardsX, List.length_append, saltList, List.length_map, child_listG_length, hi, l]
  norm_num

theorem mp_v_lab : MP (fun v : V => v.2.2) := mp_comp mp_snd mp_snd

theorem mp_salt (tree : Round176.HashTree) : MP (fun x : X tree => x.1.2.1) := by
  have h1 : MP (Prod.fst : V × (FullTree tree × FullTree tree) → V) := mp_fst
  have h2 : MP (fun v : V => v.2.1) := mp_comp (mp_snd : MP (Prod.snd : Fin Round168.coinCount × _ → _)) mp_fst
  exact mp_comp (π := Prod.fst) (σ := fun v : V => v.2.1) h1 h2

theorem mp_lab_tree0 (tree : Round176.HashTree) : MP (fun x : X tree => (x.1.2.2, x.2.1)) := by
  have h1 : MP (Prod.map id Prod.fst : V × (FullTree tree × FullTree tree) → V × FullTree tree) :=
    mp_map mp_id mp_fst
  have h2 : MP (Prod.map (fun v : V => v.2.2) id : V × FullTree tree → Lab × FullTree tree) :=
    mp_map mp_v_lab mp_id
  exact mp_comp h1 h2

theorem mp_lab_tree1 (tree : Round176.HashTree) : MP (fun x : X tree => (x.1.2.2, x.2.2)) := by
  have h1 : MP (Prod.map id Prod.snd : V × (FullTree tree × FullTree tree) → V × FullTree tree) :=
    mp_map mp_id mp_snd
  have h2 : MP (Prod.map (fun v : V => v.2.2) id : V × FullTree tree → Lab × FullTree tree) :=
    mp_map mp_v_lab mp_id
  exact mp_comp h1 h2

theorem mp_lab (tree : Round176.HashTree) : MP (fun x : X tree => x.1.2.2) :=
  mp_comp (π := Prod.fst) (σ := fun v : V => v.2.2)
    (mp_fst : MP (Prod.fst : V × (FullTree tree × FullTree tree) → V)) mp_v_lab

theorem mp_coins (tree : Round176.HashTree) : MP (fun x : X tree => x.1.1) :=
  mp_comp (π := Prod.fst) (σ := fun v : V => v.1)
    (mp_fst : MP (Prod.fst : V × (FullTree tree × FullTree tree) → V)) mp_fst

theorem nth_append_add (A B : List State) (j : Nat) : nth (A ++ B) (A.length + j) = nth B j := by
  simp [nth, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

theorem guards_pos_uniform (tree : Round176.HashTree) (hi : internal tree = 262143) (k : Nat)
    (hk : k < 1048574) : Uni (fun x : X tree => nth (guardsX tree x) k) := by
  have l := leaves_length_perfect 18 0
  have la : (perfect 18 0).leaves.length = 262144 := by rw [l]; norm_num
  have lA : ∀ x : X tree, (saltList x.1.2.1 0).length = 262144 := fun x => by
    simp only [saltList, List.length_map, la]
  have lB : ∀ x : X tree, (childListG (leafVal 0 x.1.2.2) tree x.2.1).length = 262143 := fun x => by
    rw [child_listG_length, hi]
  have lC : ∀ x : X tree, (saltList x.1.2.1 1).length = 262144 := fun x => by
    simp only [saltList, List.length_map, la]
  have hAB : ∀ x : X tree, (saltList x.1.2.1 0 ++ childListG (leafVal 0 x.1.2.2) tree x.2.1).length =
      524287 := fun x => by simp only [List.length_append, lA x, lB x]
  have hABC : ∀ x : X tree, (saltList x.1.2.1 0 ++ childListG (leafVal 0 x.1.2.2) tree x.2.1 ++
      saltList x.1.2.1 1).length = 786431 := fun x => by
    simp only [List.length_append, lA x, lB x, lC x]
  rcases lt_or_ge k 262144 with h1 | h1
  · have e : (fun x : X tree => nth (guardsX tree x) k) =
        (fun s : Fin Round168.Fixed.N → State => nth (saltList s 0) k) ∘ (fun x : X tree => x.1.2.1) := by
      funext x
      simp only [Function.comp, guardsX]
      rw [nth_append_left _ _ k (by rw [hABC x]; omega),
        nth_append_left _ _ k (by rw [hAB x]; omega),
        nth_append_left _ _ k (by rw [lA x]; exact h1)]
    rw [e]
    exact uni_comp (mp_salt tree) (uni_saltList 0 k (by rw [la]; exact h1))
  · rcases lt_or_ge k 524287 with h2 | h2
    · obtain ⟨j, rfl⟩ : ∃ j, k = 262144 + j := ⟨k - 262144, by omega⟩
      have hj : j < internal tree := by omega
      have e : (fun x : X tree => nth (guardsX tree x) (262144 + j)) =
          (fun q : Lab × FullTree tree => nth (childListG (leafVal 0 q.1) tree q.2) j) ∘
            (fun x : X tree => (x.1.2.2, x.2.1)) := by
        funext x
        simp only [Function.comp, guardsX]
        rw [nth_append_left _ _ _ (by rw [hABC x]; omega),
          nth_append_left _ _ _ (by rw [hAB x]; omega)]
        have := nth_append_add (saltList x.1.2.1 0) (childListG (leafVal 0 x.1.2.2) tree x.2.1) j
        rw [lA x] at this
        exact this
      rw [e]
      exact uni_comp (mp_lab_tree0 tree) (child_pos_uniform 0 tree j hj)
    · rcases lt_or_ge k 786431 with h3 | h3
      · obtain ⟨j, rfl⟩ : ∃ j, k = 524287 + j := ⟨k - 524287, by omega⟩
        have hj : j < (perfect 18 0).leaves.length := by rw [la]; omega
        have e : (fun x : X tree => nth (guardsX tree x) (524287 + j)) =
            (fun s : Fin Round168.Fixed.N → State => nth (saltList s 1) j) ∘
              (fun x : X tree => x.1.2.1) := by
          funext x
          simp only [Function.comp, guardsX]
          rw [nth_append_left _ _ _ (by rw [hABC x]; omega)]
          have := nth_append_add (saltList x.1.2.1 0 ++ childListG (leafVal 0 x.1.2.2) tree x.2.1)
            (saltList x.1.2.1 1) j
          rw [hAB x] at this
          exact this
        rw [e]
        exact uni_comp (mp_salt tree) (uni_saltList 1 j hj)
      · obtain ⟨j, rfl⟩ : ∃ j, k = 786431 + j := ⟨k - 786431, by omega⟩
        have hj : j < internal tree := by omega
        have e : (fun x : X tree => nth (guardsX tree x) (786431 + j)) =
            (fun q : Lab × FullTree tree => nth (childListG (leafVal 1 q.1) tree q.2) j) ∘
              (fun x : X tree => (x.1.2.2, x.2.2)) := by
          funext x
          simp only [Function.comp, guardsX]
          have := nth_append_add (saltList x.1.2.1 0 ++ childListG (leafVal 0 x.1.2.2) tree x.2.1 ++
            saltList x.1.2.1 1) (childListG (leafVal 1 x.1.2.2) tree x.2.2) j
          rw [hABC x] at this
          exact this
        rw [e]
        exact uni_comp (mp_lab_tree1 tree) (child_pos_uniform 1 tree j hj)

theorem sub_uniform_of_uni {Y : Type} [Fintype Y] [Nonempty Y] (good : Y → Prop) {ρ : Y → State}
    (h : Uni ρ) : Round183.SubUniform good ρ := by
  intro f hf
  refine le_trans (mean_mono (g := fun y => f (ρ y)) (fun y => ?_)) (le_of_eq (h f))
  by_cases g : good y
  · rw [if_pos g]
  · rw [if_neg g]; exact hf _


theorem danger_x_iff (tree : Round176.HashTree) (hi : internal tree = 262143) (x : X tree)
    (input : Bytes) :
    Round183.abstractDanger (B := 524284) (S := 2) (G := 1048574)
      (fun j (x : X tree) => x.1.2.2 j) (fun i x => Round168.decodeCoins x.1.1 i)
      (fun g x => nth (guardsX tree x) g.val) (fun _ => Round168.seedCandidate)
      (fun _ => Round176.touchCandidate) x input ↔ dangerX tree x input := by
  unfold Round183.abstractDanger dangerX Round167.secretInput
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  have len := guards_length tree hi x
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨nth (guardsX tree x) g.val, ?_, hg⟩
    have : g.val < (guardsX tree x).length := by rw [len]; exact g.isLt
    simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
    exact List.getElem_mem this
  · rintro ⟨value, mem, hv⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp mem
    refine ⟨⟨idx, by rw [← len]; exact hidx⟩, ?_⟩
    simpa only [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      using hv

/-- The three-term first-bad estimate on the explicit carrier, for any suffix
program and any base cache. Marginals only: seeds, labels, salts and left-child
values. -/
theorem kernel_X {O : Type} (tree : Round176.HashTree) (hi : internal tree = 262143) (W Q : Nat)
    (p : Program Bytes State O) (base : Table Bytes State) :
    mean (fun x : X tree => lazyMean (Round182.budgetReference Q W [] p) base (fun z =>
      if Function.Injective x.1.2.1 ∧ ∃ input answer, (input, answer) ∈ z.1 ∧ dangerX tree x input
      then (1:ℚ) else 0)) ≤ Round179.threeTerm W Q := by
  have step := Round183.abstract_budget_reference_three_term (O := O) (X := X tree)
    (fun x => Function.Injective x.1.2.1) (B := 524284) (S := 2) (G := 1048574) W Q
    (fun j x => x.1.2.2 j) (fun i x => Round168.decodeCoins x.1.1 i)
    (fun g x => nth (guardsX tree x) g.val)
    (fun j => sub_uniform_of_uni _ (uni_comp (mp_lab tree) (uni_coordinate j)))
    (fun i => sub_uniform_of_uni _ (uni_comp (mp_coins tree) (uni_seed i)))
    (fun g => sub_uniform_of_uni _ (guards_pos_uniform tree hi g.val (by have := g.isLt; omega)))
    (fun _ => Round168.seedCandidate) (fun _ => Round176.touchCandidate) p base
  refine le_trans (le_of_eq ?_) (step.trans (le_of_eq ?_))
  · apply mean_congr
    intro x
    refine congrArg (lazyMean (Round182.budgetReference Q W [] p) base) (funext fun z => ?_)
    simp only [danger_x_iff tree hi x]
  · simp only [Round179.threeTerm, Nat.cast_ofNat]

#print axioms danger_x_iff
#print axioms kernel_X

#print axioms guards_length
#print axioms guards_pos_uniform
end AspisRR.Round186
end
