import AspisRR186Kernel
import AspisRR191Statement
import AspisRR183PublicReference

/-! Round 197, scope item (2), first generalized piece: the tree-derived guard
marginals and the three-term first-bad estimate on an explicit carrier of `n`
honest trees (round 186's `kernel_X` is the case of two trees).

The carrier of `XN n tree` is: `n` seeds, `n * 262144` salts (one coordinate per
call and leaf position), the `Bc n = n * 262142` hidden label coordinates, and one
non-dependent sample `FullTree tree` of the honest tree of every call. The guard
list of call `a` is its salts followed by the child values of its tree, 524,287
entries; the guard family has `Gc n = n * 524287` members. Every coordinate is a
uniform `State` coordinate (`gd_uni`, `seed_uni`, `lab_uni`), hence the estimate
`threeTermN n W Q` holds for every program and base cache (`kernel_XN`). The
decoders and the predicate `good` are arbitrary. This module does not connect the
carrier to the `N`-call experiment or to `chargedTerminal`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round197
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
open AspisRR.Round186 AspisRR.Round191
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

abbrev KL : Nat := 262144
abbrev PG : Nat := 524287

/-- A coordinate of a function space is uniform on any finite nonempty codomain. -/
theorem mp_coord {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] (j : I) :
    MP (fun c : I → A => c j) := by
  intro f
  rw [resample_cell j]
  simp only [Function.update_self, mean_const]

/-- `uni_coordinate` for an arbitrary index type. -/
theorem uni_coord {I : Type} [Fintype I] [DecidableEq I] (j : I) :
    Uni (fun s : I → State => s j) := fun f => mp_coord (A := State) j f

/-! ### Leaf values and the generic tree lemmas -/

def hiddenN (n : Nat) (a : Fin n) (p : Fin KL) (h : 2 ≤ p.val) : Fin (Bc n) :=
  ⟨a.val * 262142 + (p.val - 2), by
    have := a.isLt
    have : p.val < 262144 := p.isLt
    show a.val * 262142 + (p.val - 2) < n * 262142
    omega⟩

/-- The value of leaf `p` of call `a`: a hidden label coordinate for `p ≥ 2`, the
call's own free sample otherwise. -/
def leafValN {n : Nat} (a : Fin n) (labs : Fin (Bc n) → State) (p : Nat) (x : State) : State :=
  if h : 2 ≤ p ∧ p < KL then labs (hiddenN n a ⟨p, h.2⟩ h.1) else x

theorem leaf_uni {n : Nat} (a : Fin n) (p : Nat) :
    Uni (fun q : (Fin (Bc n) → State) × State => leafValN a q.1 p q.2) := by
  by_cases h : 2 ≤ p ∧ p < KL
  · have e : (fun q : (Fin (Bc n) → State) × State => leafValN a q.1 p q.2) =
        (fun s : Fin (Bc n) → State => s (hiddenN n a ⟨p, h.2⟩ h.1)) ∘ Prod.fst := by
      funext q
      exact dif_pos h
    rw [e]
    exact uni_comp mp_fst (uni_coordinate _)
  · have e : (fun q : (Fin (Bc n) → State) × State => leafValN a q.1 p q.2) =
        (id : State → State) ∘ Prod.snd := by
      funext q
      exact dif_neg h
    rw [e]
    exact uni_comp mp_snd uni_id

theorem uni_rootG_gen {L : Type} [Fintype L] [Nonempty L] (lv : L → Nat → State → State)
    (hl : ∀ p, Uni (fun q : L × State => lv q.1 p q.2)) (l : Round176.HashTree) :
    Uni (fun q : L × FullTree l => rootG (lv q.1) l q.2) := by
  cases l with
  | leaf p => exact hl p
  | node l' r' =>
    have e : (fun q : L × FullTree (.node l' r') => rootG (lv q.1) (.node l' r') q.2) =
        (id : State → State) ∘ (fun q : L × FullTree (.node l' r') => q.2.2.2) := rfl
    rw [e]
    exact uni_comp (mp_third L (FullTree l') (FullTree r')) uni_id

theorem child_pos_uniform_gen {L : Type} [Fintype L] [Nonempty L] (lv : L → Nat → State → State)
    (hl : ∀ p, Uni (fun q : L × State => lv q.1 p q.2)) :
    ∀ (tree : Round176.HashTree) (k : Nat), k < internal tree →
    Uni (fun q : L × FullTree tree => nth (childListG (lv q.1) tree q.2) k)
  | .leaf _, k, hk => absurd hk (Nat.not_lt_zero _)
  | .node l r, k, hk => by
    have ihl := child_pos_uniform_gen lv hl l
    have ihr := child_pos_uniform_gen lv hl r
    have hA : ∀ q : L × FullTree (.node l r),
        (childListG (lv q.1) l q.2.1).length = internal l := fun q => child_listG_length _ l _
    have hB : ∀ q : L × FullTree (.node l r),
        (childListG (lv q.1) r q.2.2.1).length = internal r := fun q => child_listG_length _ r _
    rcases lt_or_ge k (internal l) with h1 | h1
    · have e : (fun q : L × FullTree (.node l r) =>
          nth (childListG (lv q.1) (.node l r) q.2) k) =
          (fun p : L × FullTree l => nth (childListG (lv p.1) l p.2) k) ∘
            Prod.map id Prod.fst := by
        funext q
        simp only [Function.comp, Prod.map, id, childListG]
        rw [nth_append_left _ _ k (by simp only [List.length_append, hA q, hB q]; omega),
          nth_append_left _ _ k (by rw [hA q]; exact h1)]
      rw [e]
      exact uni_comp (mp_map mp_id mp_fst) (ihl k h1)
    · rcases lt_or_ge k (internal l + internal r) with h2 | h2
      · have e : (fun q : L × FullTree (.node l r) =>
            nth (childListG (lv q.1) (.node l r) q.2) k) =
            (fun p : L × FullTree r => nth (childListG (lv p.1) r p.2) (k - internal l)) ∘
              Prod.map id (Prod.fst ∘ Prod.snd) := by
          funext q
          simp only [Function.comp, Prod.map, id, childListG]
          rw [nth_append_left _ _ k (by simp only [List.length_append, hA q, hB q]; omega),
            nth_append_right _ _ k (by rw [hA q]; exact h1), hA q]
        rw [e]
        exact uni_comp (mp_map mp_id (mp_comp mp_snd mp_fst)) (ihr (k - internal l) (by omega))
      · have hk' : k = internal l + internal r := by simp only [internal] at hk; omega
        have e : (fun q : L × FullTree (.node l r) =>
            nth (childListG (lv q.1) (.node l r) q.2) k) =
            (fun p : L × FullTree l => rootG (lv p.1) l p.2) ∘ Prod.map id Prod.fst := by
          funext q
          simp only [Function.comp, Prod.map, id, childListG]
          rw [nth_append_right _ _ k (by simp only [List.length_append, hA q, hB q]; omega)]
          simp only [List.length_append, hA q, hB q, hk', Nat.sub_self]
          rfl
        rw [e]
        exact uni_comp (mp_map mp_id mp_fst) (uni_rootG_gen lv hl l)

/-! ### The carrier of `n` trees and its guard family -/

abbrev SaltN (n : Nat) : Type := Fin n × Fin KL → State

abbrev XN (n : Nat) (tree : Round176.HashTree) : Type :=
  (Fin n → State) × (SaltN n × ((Fin (Bc n) → State) × (Fin n → FullTree tree)))

def saltListN {n : Nat} (s : SaltN n) (a : Fin n) : List State :=
  (perfect 18 0).leaves.map (fun p => s (a, ⟨p % KL, Nat.mod_lt _ (by norm_num)⟩))

def guardsCall {n : Nat} (tree : Round176.HashTree) (x : XN n tree) (a : Fin n) : List State :=
  saltListN x.2.1 a ++ childListG (leafValN a x.2.2.1) tree (x.2.2.2 a)

def guardCall {n : Nat} (g : Fin (Gc n)) : Fin n :=
  ⟨g.val / PG, (Nat.div_lt_iff_lt_mul (by norm_num)).2 g.isLt⟩

/-- Guard number `g` is entry `g % 524287` of the guard list of call `g / 524287`. -/
def gdN {n : Nat} (tree : Round176.HashTree) (x : XN n tree) (g : Fin (Gc n)) : State :=
  nth (guardsCall tree x (guardCall g)) (g.val % PG)

theorem saltListN_length {n : Nat} (s : SaltN n) (a : Fin n) : (saltListN s a).length = KL := by
  have l := leaves_length_perfect 18 0
  simp only [saltListN, List.length_map, l]
  norm_num

theorem guardsCall_length {n : Nat} (tree : Round176.HashTree) (hi : internal tree = 262143)
    (x : XN n tree) (a : Fin n) : (guardsCall tree x a).length = PG := by
  simp only [guardsCall, List.length_append, saltListN_length, child_listG_length, hi]

theorem seed_uni {n : Nat} (tree : Round176.HashTree) (i : Fin n) :
    Uni (fun x : XN n tree => x.1 i) :=
  uni_comp (π := Prod.fst) (mp_fst : MP (Prod.fst : (Fin n → State) × _ → _)) (uni_coordinate i)

theorem mp_labN {n : Nat} (tree : Round176.HashTree) :
    MP (fun x : XN n tree => x.2.2.1) :=
  mp_comp (π := fun x : XN n tree => x.2.2) (σ := Prod.fst)
    (mp_comp (π := Prod.snd) (σ := Prod.snd) mp_snd mp_snd) mp_fst

theorem lab_uni {n : Nat} (tree : Round176.HashTree) (j : Fin (Bc n)) :
    Uni (fun x : XN n tree => x.2.2.1 j) :=
  uni_comp (mp_labN tree) (uni_coordinate j)

theorem mp_saltN {n : Nat} (tree : Round176.HashTree) : MP (fun x : XN n tree => x.2.1) :=
  mp_comp (π := Prod.snd) (σ := Prod.fst) mp_snd mp_fst

theorem mp_labTree {n : Nat} (tree : Round176.HashTree) (a : Fin n) :
    MP (fun x : XN n tree => (x.2.2.1, x.2.2.2 a)) :=
  mp_comp (π := fun x : XN n tree => x.2.2)
    (σ := fun q : (Fin (Bc n) → State) × (Fin n → FullTree tree) => (q.1, q.2 a))
    (mp_comp (π := Prod.snd) (σ := Prod.snd) mp_snd mp_snd)
    (mp_map (π := id) (σ := fun t : Fin n → FullTree tree => t a) mp_id (mp_coord a))

theorem gd_uni {n : Nat} (tree : Round176.HashTree) (hi : internal tree = 262143)
    (g : Fin (Gc n)) : Uni (fun x : XN n tree => gdN tree x g) := by
  have hr : g.val % PG < PG := Nat.mod_lt _ (by norm_num)
  have hl : ∀ (x : XN n tree), (saltListN x.2.1 (guardCall g)).length = KL :=
    fun x => saltListN_length _ _
  have hc : ∀ (x : XN n tree),
      (childListG (leafValN (guardCall g) x.2.2.1) tree (x.2.2.2 (guardCall g))).length = 262143 :=
    fun x => by rw [child_listG_length, hi]
  rcases lt_or_ge (g.val % PG) KL with h1 | h1
  · have hk : g.val % PG < (perfect 18 0).leaves.length := by
      rw [leaves_length_perfect]; simpa [KL] using h1
    have e : (fun x : XN n tree => gdN tree x g) =
        (fun s : SaltN n => nth (saltListN s (guardCall g)) (g.val % PG)) ∘
          (fun x : XN n tree => x.2.1) := by
      funext x
      simp only [Function.comp, gdN, guardsCall]
      exact nth_append_left _ _ _ (by rw [hl x]; exact h1)
    rw [e]
    refine uni_comp (mp_saltN tree) ?_
    have e2 : (fun s : SaltN n => nth (saltListN s (guardCall g)) (g.val % PG)) =
        fun s => s (guardCall g, ⟨((perfect 18 0).leaves[g.val % PG]'hk) % KL,
          Nat.mod_lt _ (by norm_num)⟩) := by
      funext s
      simp [nth, saltListN, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk]
    rw [e2]
    exact uni_coord _
  · obtain ⟨j, hj⟩ : ∃ j, g.val % PG = KL + j := ⟨g.val % PG - KL, by omega⟩
    have hjl : j < internal tree := by rw [hi]; simp only [PG, KL] at hr hj ⊢; omega
    have e : (fun x : XN n tree => gdN tree x g) =
        (fun q : (Fin (Bc n) → State) × FullTree tree =>
          nth (childListG (leafValN (guardCall g) q.1) tree q.2) j) ∘
          (fun x : XN n tree => (x.2.2.1, x.2.2.2 (guardCall g))) := by
      funext x
      simp only [Function.comp, gdN, guardsCall]
      rw [hj, nth_append_right _ _ _ (by rw [hl x]; omega), hl x]
      simp
    rw [e]
    exact uni_comp (mp_labTree tree (guardCall g))
      (child_pos_uniform_gen (fun labs => leafValN (guardCall g) labs)
        (fun p => leaf_uni (guardCall g) p) tree j hjl)

/-- The three-term first-bad estimate on the carrier of `n` honest trees, for every
program, base cache, predicate `good` and pair of decoders. -/
theorem kernel_XN {O : Type} (n : Nat) (tree : Round176.HashTree) (hi : internal tree = 262143)
    (good : XN n tree → Prop) (W Q : Nat)
    (seedDecode : Fin n → Bytes → Bytes) (guardDecode : Fin (Gc n) → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State) :
    mean (fun x : XN n tree => lazyMean (Round182.budgetReference Q W [] p) base (fun z =>
      if good x ∧ ∃ input answer, (input, answer) ∈ z.1 ∧
        Round183.abstractDanger (B := Bc n) (S := n) (G := Gc n)
          (fun j (x : XN n tree) => x.2.2.1 j) (fun i (x : XN n tree) => x.1 i) (fun g x => gdN tree x g)
          seedDecode guardDecode x input
      then (1:ℚ) else 0)) ≤ threeTermN n W Q :=
  Round183.abstract_budget_reference_three_term (O := O) (X := XN n tree) good W Q
    (fun j (x : XN n tree) => x.2.2.1 j) (fun i (x : XN n tree) => x.1 i) (fun g x => gdN tree x g)
    (fun j => sub_uniform_of_uni _ (lab_uni tree j))
    (fun i => sub_uniform_of_uni _ (seed_uni tree i))
    (fun g => sub_uniform_of_uni _ (gd_uni tree hi g))
    seedDecode guardDecode p base

#print axioms mp_coord
#print axioms leaf_uni
#print axioms child_pos_uniform_gen
#print axioms guardsCall_length
#print axioms gd_uni
#print axioms kernel_XN
end AspisRR.Round197
end
