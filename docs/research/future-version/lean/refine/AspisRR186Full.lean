import AspisRR186First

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

/-! ## Measure-preserving maps and uniform coordinates -/

/-- `π` pushes the uniform law of `X` to the uniform law of `Y`. -/
def MP {X Y : Type} [Fintype X] [Fintype Y] (π : X → Y) : Prop :=
  ∀ f : Y → ℚ, mean (fun x => f (π x)) = mean f

/-- `ρ` is a uniform `State`-coordinate. -/
def Uni {Y : Type} [Fintype Y] (ρ : Y → State) : Prop :=
  ∀ f : State → ℚ, mean (fun y => f (ρ y)) = mean f

theorem mp_id {X : Type} [Fintype X] : MP (id : X → X) := fun _ => rfl

theorem mp_comp {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {π : X → Y} {σ : Y → Z}
    (h1 : MP π) (h2 : MP σ) : MP (σ ∘ π) := by
  intro f
  exact (h1 (fun y => f (σ y))).trans (h2 f)

theorem mp_fst {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] : MP (Prod.fst : X × Y → X) := by
  intro f
  have := mean_prod (fun (x : X) (_ : Y) => f x)
  simp only [mean_const] at this
  exact this

theorem mp_snd {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] : MP (Prod.snd : X × Y → Y) := by
  intro f
  have := mean_prod (fun (_ : X) (y : Y) => f y)
  simp only [mean_const] at this
  exact this

theorem mp_map {X Y X' Y' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    {π : X → X'} {σ : Y → Y'} (h1 : MP π) (h2 : MP σ) : MP (Prod.map π σ) := by
  intro f
  have e1 := mean_prod (fun (x : X) (y : Y) => f (π x, σ y))
  have e2 : mean f = mean (fun x : X' => mean (fun y : Y' => f (x, y))) :=
    mean_prod (fun (x : X') (y : Y') => f (x, y))
  have e1' : mean (fun p : X × Y => f (Prod.map π σ p)) = _ := e1
  rw [e1', e2]
  have inner : ∀ x : X, mean (fun y : Y => f (π x, σ y)) = mean (fun y' : Y' => f (π x, y')) :=
    fun x => h2 (fun y' => f (π x, y'))
  simp only [inner]
  exact h1 (fun x' => mean (fun y' : Y' => f (x', y')))

theorem uni_comp {X Y : Type} [Fintype X] [Fintype Y] {π : X → Y} {ρ : Y → State}
    (h1 : MP π) (h2 : Uni ρ) : Uni (ρ ∘ π) := by
  intro f
  exact (h1 (fun y => f (ρ y))).trans (h2 f)

theorem uni_coordinate {n : Nat} (i : Fin n) : Uni (fun s : Fin n → State => s i) :=
  fun f => Round123.mean_coordinate i f

theorem uni_id : Uni (id : State → State) := fun _ => rfl

theorem uni_seed (i : Fin 2) : Uni (fun coins : Fin Round168.coinCount => Round168.decodeCoins coins i) := by
  intro f
  exact (Round168.coins_law (fun t => f (t i))).trans (Round168.seed_uniform i f)

#print axioms mp_map
#print axioms uni_seed

/-! ## The non-dependent tree carrier -/

def FullTree : Round176.HashTree → Type
  | .leaf _ => State
  | .node l r => FullTree l × FullTree r × State

instance fullFinite : (tree : Round176.HashTree) → Fintype (FullTree tree)
  | .leaf _ => inferInstanceAs (Fintype State)
  | .node l r => @instFintypeProd _ _ (fullFinite l)
      (@instFintypeProd _ _ (fullFinite r) inferInstance)

instance fullNonempty : (tree : Round176.HashTree) → Nonempty (FullTree tree)
  | .leaf _ => inferInstanceAs (Nonempty State)
  | .node l r => @instNonemptyProd _ _ (fullNonempty l)
      (@instNonemptyProd _ _ (fullNonempty r) inferInstance)

def projCell : (v : Option State) → State → PartialTree.Cell v
  | some _, _ => ()
  | none, x => x

def projS (a : Nat → Bytes) (t : Table Bytes State) :
    (tree : Round176.HashTree) → FullTree tree → PartialTree.Samples a t tree
  | .leaf i, x => projCell (t (a i)) x
  | .node l r, x => (projS a t l x.1, projS a t r x.2.1, x.2.2)

theorem mean_cell (v : Option State) (f : PartialTree.Cell v → ℚ) :
    mean (fun x : State => f (projCell v x)) = mean f := by
  cases v with
  | none => rfl
  | some y =>
    have h : (fun x : State => f (projCell (some y) x)) = fun _ => f () := rfl
    rw [h, mean_const]
    exact (mean_const (f ())).symm

theorem mean_proj (a : Nat → Bytes) (t : Table Bytes State) :
    ∀ (tree : Round176.HashTree) (f : PartialTree.Samples a t tree → ℚ),
      mean (fun x : FullTree tree => f (projS a t tree x)) = mean f
  | .leaf i, f => mean_cell (t (a i)) f
  | .node l r, f => by
    have ihl := mean_proj a t l
    have ihr := mean_proj a t r
    change mean (fun x : FullTree l × (FullTree r × State) =>
        f (projS a t l x.1, projS a t r x.2.1, x.2.2)) =
      mean (fun s : PartialTree.Samples a t l × (PartialTree.Samples a t r × State) => f s)
    rw [mean_prod (fun (x1 : FullTree l) (rest : FullTree r × State) =>
        f (projS a t l x1, projS a t r rest.1, rest.2)),
      mean_prod (fun (s1 : PartialTree.Samples a t l) (rest : PartialTree.Samples a t r × State) =>
        f (s1, rest))]
    have step : ∀ s1 : PartialTree.Samples a t l,
        mean (fun rest : FullTree r × State => f (s1, projS a t r rest.1, rest.2)) =
        mean (fun rest : PartialTree.Samples a t r × State => f (s1, rest)) := by
      intro s1
      rw [mean_prod (fun (x2 : FullTree r) (x3 : State) => f (s1, projS a t r x2, x3)),
        mean_prod (fun (s2 : PartialTree.Samples a t r) (x3 : State) => f (s1, s2, x3))]
      exact ihr (fun s2 => mean (fun x3 : State => f (s1, s2, x3)))
    simp only [step (projS a t l _)]
    exact ihl (fun s1 => mean (fun rest : PartialTree.Samples a t r × State => f (s1, rest)))

#print axioms mean_proj

/-! ## Explicit leaf and root values of the full carrier -/

abbrev Lab : Type := Fin Round174.B → State

def leafVal (c : Fin 2) (labels : Lab) (p : Nat) (x : State) : State :=
  if h : 2 ≤ p ∧ p < Round168.Fixed.L then labels (Round174.hiddenIndex c ⟨p, h.2⟩ h.1) else x

def rootG (lv : Nat → State → State) : (tree : Round176.HashTree) → FullTree tree → State
  | .leaf p, x => lv p x
  | .node _ _, x => x.2.2

def childListG (lv : Nat → State → State) : (tree : Round176.HashTree) → FullTree tree → List State
  | .leaf _, _ => []
  | .node l r, x => childListG lv l x.1 ++ childListG lv r x.2.1 ++ [rootG lv l x.1]

def internal : Round176.HashTree → Nat
  | .leaf _ => 0
  | .node l r => internal l + internal r + 1

theorem child_listG_length (lv : Nat → State → State) :
    ∀ (tree : Round176.HashTree) (x : FullTree tree), (childListG lv tree x).length = internal tree
  | .leaf _, _ => rfl
  | .node l r, x => by
    simp only [childListG, List.length_append, List.length_singleton, internal,
      child_listG_length lv l x.1, child_listG_length lv r x.2.1]

theorem staged_leaf_get (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Lab) (good : Function.Injective salt) (c : Fin 2) (p : Nat)
    (hp : p < Round168.Fixed.L) (x : State) :
    ((Round174.stagedTable coins salt labels) (fixedLeaf salt c p)).getD x = leafVal c labels p x := by
  have parts := leafCoord_parts c p hp
  by_cases h : 2 ≤ p
  · have hh : 2 ≤ p ∧ p < Round168.Fixed.L := ⟨h, hp⟩
    have coord : leafCoord c p = Round174.hiddenCoord (Round174.hiddenIndex c ⟨p, hp⟩ h) := by
      apply Fin.ext
      rw [Round174.hiddenIndex_parts c ⟨p, hp⟩ h]
      have := c.isLt
      simp only [leafCoord, Nat.mod_eq_of_lt hp]
    have addr : fixedLeaf salt c p = Round174.hiddenAddress salt (Round174.hiddenIndex c ⟨p, hp⟩ h) := by
      unfold fixedLeaf Round174.hiddenAddress
      rw [coord]
    have inst : Round174.stagedTable coins salt labels (fixedLeaf salt c p) =
        some (labels (Round174.hiddenIndex c ⟨p, hp⟩ h)) := by
      rw [addr]
      unfold Round174.stagedTable
      exact Round102.install_at (Round174.hiddenAddress salt)
        (Round174.hiddenAddress_injective salt good) labels _ _
    rw [inst, leafVal, dif_pos hh]
    rfl
  · have hh : ¬ (2 ≤ p ∧ p < Round168.Fixed.L) := fun hh => h hh.1
    have none : Round174.stagedTable coins salt labels (fixedLeaf salt c p) = none := by
      unfold Round174.stagedTable
      rw [Round102.install_outside _ _ _ _ (fun j heq => ?_),
        Round102.install_outside _ _ _ _ (fun i heq => ?_)]
      · rfl
      · exact Round168.derivation_leaf_separate coins salt i (leafCoord c p) heq
      · have inj := Round166.leafAddress_injective salt good (by
          unfold Round174.hiddenAddress at heq
          exact heq)
        have hc := Round174.hiddenCoord_parts j
        have v := congrArg Fin.val inj
        have := j.isLt
        dsimp only [Round174.perCall, Round168.Fixed.L] at *
        omega
    rw [none, leafVal, dif_neg hh]
    rfl

theorem answer_proj (v : Option State) (x : State) :
    PartialTree.answer v (projCell v x) = v.getD x := by
  cases v <;> rfl

theorem root_proj (a : Nat → Bytes) (t : Table Bytes State) (lv : Nat → State → State) :
    ∀ (tree : Round176.HashTree) (_ : ∀ p ∈ tree.leaves, ∀ x : State, (t (a p)).getD x = lv p x)
      (x : FullTree tree),
      PartialTree.root a t tree (projS a t tree x) = rootG lv tree x
  | .leaf p, hl, x =>
    (answer_proj (t (a p)) (x : State)).trans (hl p List.mem_cons_self (x : State))
  | .node _ _, _, _ => rfl

theorem child_proj (a : Nat → Bytes) (t : Table Bytes State) (lv : Nat → State → State) :
    ∀ (tree : Round176.HashTree) (_ : ∀ p ∈ tree.leaves, ∀ x : State, (t (a p)).getD x = lv p x)
      (x : FullTree tree),
      childList a t tree (projS a t tree x) = childListG lv tree x
  | .leaf _, _, _ => rfl
  | .node l r, hl, x => by
    have hl1 : ∀ p ∈ l.leaves, ∀ x : State, (t (a p)).getD x = lv p x :=
      fun p hp => hl p (List.mem_append_left _ hp)
    have hr1 : ∀ p ∈ r.leaves, ∀ x : State, (t (a p)).getD x = lv p x :=
      fun p hp => hl p (List.mem_append_right _ hp)
    simp only [childList, childListG, projS, child_proj a t lv l hl1 x.1,
      child_proj a t lv r hr1 x.2.1, root_proj a t lv l hl1 x.1]

#print axioms staged_leaf_get
#print axioms root_proj
#print axioms child_proj

/-! ## Uniform positions of the guard lists -/

def nth (L : List State) (k : Nat) : State := L.getD k (Classical.arbitrary State)

theorem nth_append_left (A B : List State) (k : Nat) (h : k < A.length) :
    nth (A ++ B) k = nth A k := by
  simp [nth, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem nth_append_right (A B : List State) (k : Nat) (h : A.length ≤ k) :
    nth (A ++ B) k = nth B (k - A.length) := by
  simp [nth, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem mp_third (X A B : Type) [Fintype X] [Fintype A] [Fintype B] [Nonempty X] [Nonempty A]
    [Nonempty B] : MP (fun q : X × (A × (B × State)) => q.2.2.2) := by
  intro f
  have h1 := mean_prod (fun (_ : X) (r : A × (B × State)) => f r.2.2)
  have h2 := mean_prod (fun (_ : A) (r : B × State) => f r.2)
  have h3 := mean_prod (fun (_ : B) (y : State) => f y)
  simp only [mean_const] at h1 h2 h3
  rw [h1]
  have : (fun r : A × (B × State) => f r.2.2) = fun r => f r.2.2 := rfl
  rw [h2, h3]

theorem uni_rootG (c : Fin 2) (l : Round176.HashTree) :
    Uni (fun q : Lab × FullTree l => rootG (leafVal c q.1) l q.2) := by
  cases l with
  | leaf p =>
    by_cases h : 2 ≤ p ∧ p < Round168.Fixed.L
    · have e : (fun q : Lab × FullTree (.leaf p) => rootG (leafVal c q.1) (.leaf p) q.2) =
          (fun s : Lab => s (Round174.hiddenIndex c ⟨p, h.2⟩ h.1)) ∘ Prod.fst := by
        funext q
        exact dif_pos h
      rw [e]
      exact uni_comp mp_fst (uni_coordinate _)
    · have e : (fun q : Lab × FullTree (.leaf p) => rootG (leafVal c q.1) (.leaf p) q.2) =
          (id : State → State) ∘ Prod.snd := by
        funext q
        exact dif_neg h
      rw [e]
      exact uni_comp mp_snd uni_id
  | node l' r' =>
    have e : (fun q : Lab × FullTree (.node l' r') => rootG (leafVal c q.1) (.node l' r') q.2) =
        (id : State → State) ∘ (fun q : Lab × FullTree (.node l' r') => q.2.2.2) := rfl
    rw [e]
    exact uni_comp (mp_third Lab (FullTree l') (FullTree r')) uni_id

theorem child_pos_uniform (c : Fin 2) : ∀ (tree : Round176.HashTree) (k : Nat), k < internal tree →
    Uni (fun q : Lab × FullTree tree => nth (childListG (leafVal c q.1) tree q.2) k)
  | .leaf _, k, hk => absurd hk (Nat.not_lt_zero _)
  | .node l r, k, hk => by
    have ihl := child_pos_uniform c l
    have ihr := child_pos_uniform c r
    have hA : ∀ q : Lab × FullTree (.node l r),
        (childListG (leafVal c q.1) l q.2.1).length = internal l := fun q => child_listG_length _ l _
    have hB : ∀ q : Lab × FullTree (.node l r),
        (childListG (leafVal c q.1) r q.2.2.1).length = internal r := fun q => child_listG_length _ r _
    rcases lt_or_ge k (internal l) with h1 | h1
    · have e : (fun q : Lab × FullTree (.node l r) =>
          nth (childListG (leafVal c q.1) (.node l r) q.2) k) =
          (fun p : Lab × FullTree l => nth (childListG (leafVal c p.1) l p.2) k) ∘
            Prod.map id Prod.fst := by
        funext q
        simp only [Function.comp, Prod.map, id, childListG]
        rw [nth_append_left _ _ k (by simp only [List.length_append, hA q, hB q]; omega),
          nth_append_left _ _ k (by rw [hA q]; exact h1)]
      rw [e]
      exact uni_comp (mp_map mp_id mp_fst) (ihl k h1)
    · rcases lt_or_ge k (internal l + internal r) with h2 | h2
      · have e : (fun q : Lab × FullTree (.node l r) =>
            nth (childListG (leafVal c q.1) (.node l r) q.2) k) =
            (fun p : Lab × FullTree r => nth (childListG (leafVal c p.1) r p.2) (k - internal l)) ∘
              Prod.map id (Prod.fst ∘ Prod.snd) := by
          funext q
          simp only [Function.comp, Prod.map, id, childListG]
          rw [nth_append_left _ _ k (by simp only [List.length_append, hA q, hB q]; omega),
            nth_append_right _ _ k (by rw [hA q]; exact h1), hA q]
        rw [e]
        exact uni_comp (mp_map mp_id (mp_comp mp_snd mp_fst)) (ihr (k - internal l) (by omega))
      · have hk' : k = internal l + internal r := by simp only [internal] at hk; omega
        have e : (fun q : Lab × FullTree (.node l r) =>
            nth (childListG (leafVal c q.1) (.node l r) q.2) k) =
            (fun p : Lab × FullTree l => rootG (leafVal c p.1) l p.2) ∘ Prod.map id Prod.fst := by
          funext q
          simp only [Function.comp, Prod.map, id, childListG]
          rw [nth_append_right _ _ k (by simp only [List.length_append, hA q, hB q]; omega)]
          simp only [List.length_append, hA q, hB q, hk', Nat.sub_self]
          rfl
        rw [e]
        exact uni_comp (mp_map mp_id mp_fst) (uni_rootG c l)

theorem uni_saltList (a : Fin 2) (k : Nat) (hk : k < (perfect 18 0).leaves.length) :
    Uni (fun s : Fin Round168.Fixed.N → State => nth (saltList s a) k) := by
  have e : (fun s : Fin Round168.Fixed.N → State => nth (saltList s a) k) =
      fun s => s (leafCoord a ((perfect 18 0).leaves[k]'hk)) := by
    funext s
    simp [nth, saltList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk]
  rw [e]
  exact uni_coordinate _

#print axioms child_pos_uniform
#print axioms uni_saltList
end AspisRR.Round186
end
