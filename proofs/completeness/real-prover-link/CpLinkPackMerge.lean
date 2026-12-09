import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Round B (C2) Functional Correctness of `one_tx::pack` — Piece 1: Multiproof Node Merging (`CpLinkPackMerge`)

Exact functional correctness of the zero-hash multiproof merging stage of `one_tx::pack`
(`crates/aspis-r1-cost-probe/src/one_tx.rs:994-1114`: `supplied_positions`, `pack_tree`,
`collect_batch_nodes`, `known_node`, `append_merged_nodes`):

1. **`mem_suppliedPositions_iff`**:
   For every strictly increasing leaf-index list `L`, `(d, s) ∈ suppliedPositions D L` iff
   `d < D`, some query `q ∈ L` occupies `(d, s ^^^ 1)` (`q / 2^d = s ^^^ 1`), and NO query
   `q ∈ L` occupies `(d, s)` (`q / 2^d ≠ s`).
2. **`suppliedPositions_merged_subset_union` (Zero-Hash Merge Invariant)**:
   Whenever `M = A ∪ B` (strictly increasing; in `one_tx::pack`, `A = distinct_sorted(queries[0..SPLIT])`,
   `B = distinct_sorted(queries[SPLIT..22])`, `M = distinct_sorted(queries[0..22])`), every
   sibling position `p ∈ suppliedPositions D M` is ALREADY in `suppliedPositions D A ∪ suppliedPositions D B`.
   Thus `one_tx::pack` never recomputes a single Merkle hash.
3. **Exact Worst-Case Slot Capacity Bounds (`format::SLOT_NODES = [296, 296, 254]`)**:
   - `suppliedPositions_length_telescoping`:
     `(suppliedPositions D L).length + L.length = (∑ d ∈ Finset.Ico 1 D, (levelAt d L).length) + 2 * (levelAt D L).length`.
   - **`suppliedPositions_18_le_296`**: for any strictly increasing `L` with `L.length ≤ 22` and
     `∀ q ∈ L, q < 2^18` (trees 0 and 1: C1 and C2), `(suppliedPositions 18 L).length ≤ 296`.
   - **`suppliedPositions_18_folded_le_254`**: for any strictly increasing `L` with `L.length ≤ 22` and
     `∀ q ∈ L, q < 2^16` (tree 2: folded tree, `q / 4 < 2^16`), `(suppliedPositions 18 L).length ≤ 254`.
   Thus `if merged.len() > format::SLOT_NODES[tree] { return Err(Error::Merkle); }` can never fail.
4. **`packTreeModel_eq_merged_nodes`**:
   When Batch 0 and Batch 1 carry nodes from the same Merkle tree `nodeVal : Nat × Nat → α`,
   `appendMergedNodes (knownA ++ knownB) (suppliedPositions D M)` ALWAYS succeeds (`some`) and
   outputs the exact canonical merged node stream `(suppliedPositions D M).map nodeVal`.

Pure Mathlib; 32-bit compliant (zero `System.Platform.numBits = 64` or `I1.PlatformWord64`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace CpLink

open scoped BigOperators

/-! ## 1. Binary Sibling Arithmetic (`x ^^^ 1` and `x / 2`) -/

/-- Sibling node index at the same Merkle level (`x ^ 1` in Rust `one_tx.rs:1001,1004`). -/
def merkleSib (x : Nat) : Nat := x ^^^ 1

theorem merkleSib_eq (x : Nat) : merkleSib x = if x % 2 = 0 then x + 1 else x - 1 := by
  unfold merkleSib
  have hmod := Nat.mod_two_eq_zero_or_one x
  have hdiv : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
  rcases hmod with h0 | h1
  · rw [if_pos h0]
    have hbit : Nat.testBit x 0 = false := by
      rw [Nat.testBit_zero]; simp [h0]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        have h1m : (x + 1) % 2 = 1 := by omega
        simp [hbit, Nat.testBit_zero, h1m]
    | succ k =>
        have h1k : Nat.testBit 1 (k + 1) = false := by
          rw [Nat.testBit_succ]; simp
        rw [h1k, Bool.xor_false]
        have hx1 : (x + 1) / 2 = x / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hx1]
  · rw [if_neg (by omega)]
    have hbit : Nat.testBit x 0 = true := by
      rw [Nat.testBit_zero]; simp [h1]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        have hm : (x - 1) % 2 = 0 := by omega
        simp [hbit, Nat.testBit_zero, hm]
    | succ k =>
        have h1k : Nat.testBit 1 (k + 1) = false := by
          rw [Nat.testBit_succ]; simp
        rw [h1k, Bool.xor_false]
        have hx1 : (x - 1) / 2 = x / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hx1]

theorem merkleSib_involutive (x : Nat) : merkleSib (merkleSib x) = x := by
  rw [merkleSib_eq, merkleSib_eq]
  split_ifs <;> omega

theorem merkleSib_ne_self (x : Nat) : merkleSib x ≠ x := by
  rw [merkleSib_eq]
  split_ifs <;> omega

theorem merkleSib_div_two (x : Nat) : merkleSib x / 2 = x / 2 := by
  rw [merkleSib_eq]
  split_ifs <;> omega

theorem div_two_eq_iff (x y : Nat) : x / 2 = y / 2 ↔ x = y ∨ y = merkleSib x := by
  rw [merkleSib_eq]
  split_ifs <;> omega

theorem lt_of_div_two_lt {x y : Nat} (h : x / 2 < y / 2) : x < y := by
  omega

theorem eq_merkleSib_of_lt_of_div_two_eq {x y : Nat} (hlt : x < y) (hd : x / 2 = y / 2) :
    y = merkleSib x := by
  rw [merkleSib_eq]
  split_ifs <;> omega

theorem div_two_lt_of_lt_of_ne_merkleSib {x y : Nat} (hlt : x < y) (hne : y ≠ merkleSib x) :
    x / 2 < y / 2 := by
  rw [merkleSib_eq] at hne
  split_ifs at hne <;> omega

/-! ## 2. Exact Model of `one_tx::supplied_positions` -/

/-- One depth iteration of `one_tx::supplied_positions` (`one_tx.rs:999-1009`):
returns `(emittedSiblingsAtThisDepth, nextLevelParents)`. -/
def siblingStep : List Nat → List Nat × List Nat
  | [] => ([], [])
  | [x] => ([merkleSib x], [x / 2])
  | x :: y :: rest =>
      if y = merkleSib x then
        let r := siblingStep rest
        (r.1, (x / 2) :: r.2)
      else
        let r := siblingStep (y :: rest)
        (merkleSib x :: r.1, (x / 2) :: r.2)

/-- Iterated level list at depth `d` (`level` after `d` iterations of `siblingStep`). -/
def levelAt : Nat → List Nat → List Nat
  | 0, L => L
  | d + 1, L => (siblingStep (levelAt d L)).2

/-- Exact recursive model of `one_tx::supplied_positions` starting at `depth` for `rem` levels. -/
def suppliedPositionsFrom (depth : Nat) : Nat → List Nat → List (Nat × Nat)
  | 0, _ => []
  | rem + 1, L =>
      let r := siblingStep L
      r.1.map (fun s => (depth, s)) ++ suppliedPositionsFrom (depth + 1) rem r.2

/-- Exact functional model of `one_tx::supplied_positions` for tree height `D` (`D = 18` in `one_tx.rs`). -/
def suppliedPositions (D : Nat) (L : List Nat) : List (Nat × Nat) :=
  suppliedPositionsFrom 0 D L

/-! ## 3. Exact Invariants of `siblingStep` on Strictly Increasing Lists -/

theorem siblingStep_next_mem (L : List Nat) :
    ∀ p, p ∈ (siblingStep L).2 ↔ ∃ x ∈ L, x / 2 = p := by
  match L with
  | [] =>
      intro p; simp [siblingStep]
  | [x] =>
      intro p; simp [siblingStep, eq_comm]
  | x :: y :: rest =>
      intro p
      unfold siblingStep
      by_cases h : y = merkleSib x
      · rw [if_pos h]
        rw [List.mem_cons, siblingStep_next_mem rest p]
        constructor
        · rintro (rfl | ⟨z, hz, hzp⟩)
          · exact ⟨x, List.mem_cons_self, rfl⟩
          · exact ⟨z, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz), hzp⟩
        · rintro ⟨z, hz, hzp⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inl hzp.symm
          · rcases List.mem_cons.mp hz' with rfl | hz''
            · left; rw [← hzp, h, merkleSib_div_two]
            · exact Or.inr ⟨z, hz'', hzp⟩
      · rw [if_neg h]
        rw [List.mem_cons, siblingStep_next_mem (y :: rest) p]
        constructor
        · rintro (rfl | ⟨z, hz, hzp⟩)
          · exact ⟨x, List.mem_cons_self, rfl⟩
          · exact ⟨z, List.mem_cons_of_mem _ hz, hzp⟩
        · rintro ⟨z, hz, hzp⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inl hzp.symm
          · exact Or.inr ⟨z, hz', hzp⟩

theorem siblingStep_next_pairwise (L : List Nat) (hL : L.Pairwise (· < ·)) :
    (siblingStep L).2.Pairwise (· < ·) := by
  match L with
  | [] => simp [siblingStep]
  | [x] => simp [siblingStep]
  | x :: y :: rest =>
      unfold siblingStep
      have hxy : x < y := (List.pairwise_cons.mp hL).1 y List.mem_cons_self
      have hxrest : ∀ z ∈ rest, x < z := fun z hz =>
        (List.pairwise_cons.mp hL).1 z (List.mem_cons_of_mem _ hz)
      have hyrest : ∀ z ∈ rest, y < z :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hL).2).1
      have hrest : rest.Pairwise (· < ·) :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hL).2).2
      by_cases h : y = merkleSib x
      · rw [if_pos h]
        rw [List.pairwise_cons]
        refine ⟨?_, siblingStep_next_pairwise rest hrest⟩
        intro p hp
        obtain ⟨z, hz, rfl⟩ := (siblingStep_next_mem rest p).mp hp
        have hyz : y < z := hyrest z hz
        have hxm : x % 2 = 0 ∧ y = x + 1 := by
          rw [merkleSib_eq] at h
          split_ifs at h with he <;> omega
        omega
      · rw [if_neg h]
        rw [List.pairwise_cons]
        refine ⟨?_, siblingStep_next_pairwise (y :: rest) (List.pairwise_cons.mp hL).2⟩
        intro p hp
        obtain ⟨z, hz, rfl⟩ := (siblingStep_next_mem (y :: rest) p).mp hp
        have hxd : x / 2 < y / 2 := div_two_lt_of_lt_of_ne_merkleSib hxy h
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxd
        · have hyz : y < z := hyrest z hz'
          omega

theorem siblingStep_sibs_mem (L : List Nat) (hL : L.Pairwise (· < ·)) :
    ∀ s, s ∈ (siblingStep L).1 ↔ merkleSib s ∈ L ∧ s ∉ L := by
  match L with
  | [] =>
      intro s; simp [siblingStep]
  | [x] =>
      intro s
      simp only [siblingStep, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨merkleSib_involutive x, merkleSib_ne_self x⟩
      · rintro ⟨h1, _⟩
        have := congrArg merkleSib h1
        rw [merkleSib_involutive] at this
        exact this
  | x :: y :: rest =>
      intro s
      unfold siblingStep
      have hxy : x < y := (List.pairwise_cons.mp hL).1 y List.mem_cons_self
      have hxrest : ∀ z ∈ rest, x < z := fun z hz =>
        (List.pairwise_cons.mp hL).1 z (List.mem_cons_of_mem _ hz)
      have hyrest : ∀ z ∈ rest, y < z :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hL).2).1
      have hrest : rest.Pairwise (· < ·) :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hL).2).2
      by_cases h : y = merkleSib x
      · rw [if_pos h]
        rw [siblingStep_sibs_mem rest hrest s]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1), ?_⟩
          intro hmem
          rcases List.mem_cons.mp hmem with hsx | hmem'
          · subst hsx
            have hms : merkleSib s ∈ rest := h1
            have := hyrest (merkleSib s) hms
            omega
          · rcases List.mem_cons.mp hmem' with hsy | hmem''
            · subst hsy
              have hms : merkleSib s ∈ rest := h1
              rw [h, merkleSib_involutive] at hms
              have := hxrest x hms
              omega
            · exact h2 hmem''
        · rintro ⟨h1, h2⟩
          have hnsx : s ≠ x := fun h' => h2 (h' ▸ List.mem_cons_self)
          have hnsy : s ≠ y := fun h' => h2 (h' ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hms_ne_x : merkleSib s ≠ x := by
            intro h'
            apply hnsy
            rw [h, ← h', merkleSib_involutive]
          have hms_ne_y : merkleSib s ≠ y := by
            intro h'
            apply hnsx
            have := congrArg merkleSib h'
            rw [merkleSib_involutive, h, merkleSib_involutive] at this
            exact this
          rcases List.mem_cons.mp h1 with h1' | h1'
          · exact absurd h1' hms_ne_x
          · rcases List.mem_cons.mp h1' with h1'' | h1''
            · exact absurd h1'' hms_ne_y
            · exact ⟨h1'', fun hs => h2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))⟩
      · rw [if_neg h]
        rw [List.mem_cons, siblingStep_sibs_mem (y :: rest) (List.pairwise_cons.mp hL).2 s]
        have hxd : x / 2 < y / 2 := div_two_lt_of_lt_of_ne_merkleSib hxy h
        have hms_lt : ∀ z ∈ y :: rest, merkleSib x < z := by
          intro z hz
          have hxz : y ≤ z := by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact le_rfl
            · exact le_of_lt (hyrest z hz')
          have hmsd : merkleSib x / 2 = x / 2 := merkleSib_div_two x
          omega
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · refine ⟨by rw [merkleSib_involutive]; exact List.mem_cons_self, ?_⟩
            intro hmem
            rcases List.mem_cons.mp hmem with h' | h'
            · exact merkleSib_ne_self x h'
            · have := hms_lt (merkleSib x) h'; omega
          · refine ⟨List.mem_cons_of_mem _ h1, ?_⟩
            intro hmem
            rcases List.mem_cons.mp hmem with hsx | hmem'
            · subst hsx
              have := hms_lt (merkleSib s) h1; omega
            · exact h2 hmem'
        · rintro ⟨h1, h2⟩
          rcases List.mem_cons.mp h1 with h1' | h1'
          · left
            have := congrArg merkleSib h1'
            rw [merkleSib_involutive] at this
            exact this
          · right
            exact ⟨h1', fun hs => h2 (List.mem_cons_of_mem _ hs)⟩

/-- Exact telescoping count identity at every Merkle level: `s_d + a_d = 2 * a_{d+1}`. -/
theorem siblingStep_length_formula (L : List Nat) :
    (siblingStep L).1.length + L.length = 2 * (siblingStep L).2.length := by
  match L with
  | [] => simp [siblingStep]
  | [x] => simp [siblingStep]
  | x :: y :: rest =>
      unfold siblingStep
      by_cases h : y = merkleSib x
      · rw [if_pos h]
        have ih := siblingStep_length_formula rest
        simp only [List.length_cons] at ih ⊢
        omega
      · rw [if_neg h]
        have ih := siblingStep_length_formula (y :: rest)
        simp only [List.length_cons] at ih ⊢
        omega

theorem siblingStep_next_length_le (L : List Nat) :
    (siblingStep L).2.length ≤ L.length := by
  match L with
  | [] => simp [siblingStep]
  | [x] => simp [siblingStep]
  | x :: y :: rest =>
      unfold siblingStep
      by_cases h : y = merkleSib x
      · rw [if_pos h]
        have ih := siblingStep_next_length_le rest
        simp only [List.length_cons] at ih ⊢
        omega
      · rw [if_neg h]
        have ih := siblingStep_next_length_le (y :: rest)
        simp only [List.length_cons] at ih ⊢
        omega

/-! ## 4. Global Characterization & Zero-Hash Subset-Union Theorem -/

theorem levelAt_pairwise (d : Nat) (L : List Nat) (hL : L.Pairwise (· < ·)) :
    (levelAt d L).Pairwise (· < ·) := by
  induction d with
  | zero => exact hL
  | succ d ih => exact siblingStep_next_pairwise (levelAt d L) ih

theorem levelAt_mem (d : Nat) (L : List Nat) :
    ∀ p, p ∈ levelAt d L ↔ ∃ q ∈ L, q / 2 ^ d = p := by
  induction d with
  | zero =>
      intro p; simp [levelAt]
  | succ d ih =>
      intro p
      simp only [levelAt]
      rw [siblingStep_next_mem]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨q, hq, rfl⟩ := (ih x).mp hx
        exact ⟨q, hq, by rw [Nat.div_div_eq_div_mul, pow_succ]⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨q / 2 ^ d, (ih _).mpr ⟨q, hq, rfl⟩, ?_⟩
        rw [Nat.div_div_eq_div_mul, pow_succ]

theorem levelAt_length_le (d : Nat) (L : List Nat) :
    (levelAt d L).length ≤ L.length := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (siblingStep_next_length_le _) ih

private theorem suppliedPositionsFrom_mem (depth rem : Nat) (L : List Nat)
    (hL : L.Pairwise (· < ·)) :
    ∀ d s, (d, s) ∈ suppliedPositionsFrom depth rem L ↔
      depth ≤ d ∧ d < depth + rem ∧
      (∃ q ∈ L, q / 2 ^ (d - depth) = merkleSib s) ∧
      (∀ q ∈ L, q / 2 ^ (d - depth) ≠ s) := by
  induction rem generalizing depth L with
  | zero =>
      intro d s
      simp [suppliedPositionsFrom]
      omega
  | succ rem ih =>
      intro d s
      simp only [suppliedPositionsFrom, List.mem_append, List.mem_map, Prod.mk.injEq]
      have hnext := siblingStep_next_pairwise L hL
      rw [ih (depth + 1) (siblingStep L).2 hnext d s]
      constructor
      · rintro (⟨s', hs', rfl, rfl⟩ | ⟨hge, hlt, ⟨p, hp, hpeq⟩, hne⟩)
        · have hsm := (siblingStep_sibs_mem L hL s').mp hs'
          refine ⟨le_rfl, by omega, ⟨merkleSib s', hsm.1, by rw [Nat.sub_self, pow_zero, Nat.div_one]⟩, ?_⟩
          intro q hq heq
          simp only [Nat.sub_self, pow_zero, Nat.div_one] at heq
          exact hsm.2 (heq ▸ hq)
        · obtain ⟨q, hq, rfl⟩ := (siblingStep_next_mem L p).mp hp
          have hsub : d - depth = (d - (depth + 1)) + 1 := by omega
          refine ⟨by omega, by omega, ⟨q, hq, ?_⟩, ?_⟩
          · rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul]; exact hpeq
          · intro q' hq' heq
            have hp' : q' / 2 ∈ (siblingStep L).2 :=
              (siblingStep_next_mem L (q' / 2)).mpr ⟨q', hq', rfl⟩
            apply hne (q' / 2) hp'
            rw [Nat.div_div_eq_div_mul, ← pow_succ', ← hsub]
            exact heq
      · rintro ⟨hge, hlt, ⟨q, hq, hqeq⟩, hne⟩
        by_cases hd : d = depth
        · subst hd
          left
          simp only [Nat.sub_self, pow_zero, Nat.div_one] at hqeq hne
          refine ⟨s, (siblingStep_sibs_mem L hL s).mpr ⟨hqeq ▸ hq, fun hs => hne s hs rfl⟩, rfl, rfl⟩
        · right
          have hsub : d - depth = (d - (depth + 1)) + 1 := by omega
          refine ⟨by omega, by omega, ⟨q / 2, (siblingStep_next_mem L _).mpr ⟨q, hq, rfl⟩, ?_⟩, ?_⟩
          · rw [Nat.div_div_eq_div_mul, ← pow_succ', ← hsub]; exact hqeq
          · intro p hp heq
            obtain ⟨q', hq', rfl⟩ := (siblingStep_next_mem L p).mp hp
            apply hne q' hq'
            rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul]
            exact heq

/-- **Exact Characterization of `one_tx::supplied_positions`**:
`(d, s) ∈ suppliedPositions D L` iff `d < D`, some query `q ∈ L` occupies `(d, s ^^^ 1)`,
and no query `q ∈ L` occupies `(d, s)`. -/
theorem mem_suppliedPositions_iff (D : Nat) (L : List Nat) (hL : L.Pairwise (· < ·)) (d s : Nat) :
    (d, s) ∈ suppliedPositions D L ↔
      d < D ∧ (∃ q ∈ L, q / 2 ^ d = merkleSib s) ∧ (∀ q ∈ L, q / 2 ^ d ≠ s) := by
  unfold suppliedPositions
  rw [suppliedPositionsFrom_mem 0 D L hL d s]
  simp

/-- **Core Zero-Hash Multiproof-Merge Theorem (`one_tx::pack_tree`)**:
Whenever `M` is the union of two batches `A` and `B` (`∀ q, q ∈ M ↔ q ∈ A ∨ q ∈ B`, all strictly
increasing), every sibling position required by the merged multiproof `suppliedPositions D M` is
ALREADY present in `suppliedPositions D A ∪ suppliedPositions D B`. -/
theorem suppliedPositions_merged_subset_union (D : Nat) (M A B : List Nat)
    (hM : M.Pairwise (· < ·)) (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hU : ∀ q, q ∈ M ↔ q ∈ A ∨ q ∈ B) :
    ∀ p ∈ suppliedPositions D M, p ∈ suppliedPositions D A ∨ p ∈ suppliedPositions D B := by
  rintro ⟨d, s⟩ hp
  rw [mem_suppliedPositions_iff D M hM d s] at hp
  obtain ⟨hd, ⟨q, hqM, hqeq⟩, hneM⟩ := hp
  rcases (hU q).mp hqM with hqA | hqB
  · left
    rw [mem_suppliedPositions_iff D A hA d s]
    exact ⟨hd, ⟨q, hqA, hqeq⟩, fun q' hq' => hneM q' ((hU q').mpr (Or.inl hq'))⟩
  · right
    rw [mem_suppliedPositions_iff D B hB d s]
    exact ⟨hd, ⟨q, hqB, hqeq⟩, fun q' hq' => hneM q' ((hU q').mpr (Or.inr hq'))⟩

/-! ## 5. Exact Slot-Capacity Bounds (`SLOT_NODES = [296, 296, 254]`) -/

private theorem suppliedPositionsFrom_length_telescoping (depth rem : Nat) (L : List Nat) :
    (suppliedPositionsFrom depth rem L).length + L.length =
      (∑ d ∈ Finset.Ico 1 rem, (levelAt d L).length) +
        (if rem = 0 then L.length else 2 * (levelAt rem L).length) := by
  induction rem generalizing depth L with
  | zero =>
      simp [suppliedPositionsFrom]
  | succ rem ih =>
      simp only [suppliedPositionsFrom, List.length_append, List.length_map]
      have hstep := siblingStep_length_formula L
      have ih' := ih (depth + 1) (siblingStep L).2
      have hlev : ∀ d, levelAt d (siblingStep L).2 = levelAt (d + 1) L := by
        intro d
        induction d with
        | zero => rfl
        | succ k ihk => simp only [levelAt, ihk]
      cases rem with
      | zero =>
          simp only [Finset.Ico_eq_empty_of_le (le_refl 1), Finset.sum_empty, zero_add,
            Nat.succ_ne_zero, ↓reduceIte, levelAt]
          simp only [suppliedPositionsFrom, List.length_nil, add_zero]
          exact hstep
      | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte] at ih' ⊢
          have hsum : ∑ d ∈ Finset.Ico 1 (m + 2), (levelAt d L).length =
              (levelAt 1 L).length + ∑ d ∈ Finset.Ico 1 (m + 1), (levelAt d (siblingStep L).2).length := by
            rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2)]
            congr 1
            refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
            · intro d hd; simp only [Finset.mem_Ico] at hd ⊢; omega
            · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
            · intro b hb; simp only [Finset.mem_Ico] at hb
              exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro d hd; simp only [Finset.mem_Ico] at hd
              rw [hlev (d - 1)]
              have : d - 1 + 1 = d := by omega
              rw [this]
          rw [hsum]
          rw [hlev (m + 1)] at ih'
          have h1 : (levelAt 1 L).length = (siblingStep L).2.length := rfl
          omega

/-- Exact telescoping node-count formula for `suppliedPositions D L` (`D ≥ 1`). -/
theorem suppliedPositions_length_telescoping (D : Nat) (hD : 1 ≤ D) (L : List Nat) :
    (suppliedPositions D L).length + L.length =
      (∑ d ∈ Finset.Ico 1 D, (levelAt d L).length) + 2 * (levelAt D L).length := by
  unfold suppliedPositions
  have h := suppliedPositionsFrom_length_telescoping 0 D L
  rw [if_neg (by omega)] at h
  exact h

private theorem pairwise_lt_length_le_bound
    (L : List Nat) (N : Nat) (hP : L.Pairwise (· < ·)) (hB : ∀ x ∈ L, x < N) : L.length ≤ N := by
  have hnd : L.Nodup := hP.imp (fun {a b} h => ne_of_lt h)
  have hsub : L.toFinset ⊆ Finset.range N := by
    intro x hx
    exact Finset.mem_range.mpr (hB x (List.mem_toFinset.mp hx))
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card hsub
    _ = N := Finset.card_range N

theorem levelAt_length_le_pow (d B : Nat) (L : List Nat)
    (hL : L.Pairwise (· < ·)) (hB : ∀ q ∈ L, q < 2 ^ B) :
    (levelAt d L).length ≤ if d ≤ B then 2 ^ (B - d) else 1 := by
  apply pairwise_lt_length_le_bound _ _ (levelAt_pairwise d L hL)
  intro p hp
  obtain ⟨q, hq, rfl⟩ := (levelAt_mem d L p).mp hp
  have hqB := hB q hq
  split_ifs with hle
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)]
    rw [← pow_add, Nat.sub_add_cancel hle]
    exact hqB
  · have hpow : 2 ^ B ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.div_lt_of_lt_mul (by omega)

/-- **Exact Slot Capacity Bound for Trees 0 & 1 (`format::SLOT_NODES[0] = SLOT_NODES[1] = 296`)**:
Every strictly increasing list of at most 22 leaf indices `< 2^18` produces at most **296**
supplied sibling nodes at depth 18. -/
theorem suppliedPositions_18_le_296 (L : List Nat)
    (hL : L.Pairwise (· < ·)) (hlen : L.length ≤ 22) (hbound : ∀ q ∈ L, q < 2 ^ 18) :
    (suppliedPositions 18 L).length ≤ 296 := by
  have htel := suppliedPositions_length_telescoping 18 (by omega) L
  have hle_orig : ∀ d, (levelAt d L).length ≤ L.length := fun d => levelAt_length_le d L
  have h14 : (levelAt 14 L).length ≤ 16 := by
    simpa using levelAt_length_le_pow 14 18 L hL hbound
  have h15 : (levelAt 15 L).length ≤ 8 := by
    simpa using levelAt_length_le_pow 15 18 L hL hbound
  have h16 : (levelAt 16 L).length ≤ 4 := by
    simpa using levelAt_length_le_pow 16 18 L hL hbound
  have h17 : (levelAt 17 L).length ≤ 2 := by
    simpa using levelAt_length_le_pow 17 18 L hL hbound
  have h18 : (levelAt 18 L).length ≤ 1 := by
    simpa using levelAt_length_le_pow 18 18 L hL hbound
  have hsplit : ∑ d ∈ Finset.Ico 1 18, (levelAt d L).length =
      (∑ d ∈ Finset.Ico 1 14, (levelAt d L).length) +
      ((levelAt 14 L).length + (levelAt 15 L).length + (levelAt 16 L).length + (levelAt 17 L).length) := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ 17),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 16),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 15),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 14)]
    omega
  have hlow : ∑ d ∈ Finset.Ico 1 14, (levelAt d L).length ≤ 13 * L.length := by
    calc ∑ d ∈ Finset.Ico 1 14, (levelAt d L).length
        ≤ ∑ _d ∈ Finset.Ico 1 14, L.length := Finset.sum_le_sum (fun d _ => hle_orig d)
      _ = 13 * L.length := by simp
  omega

/-- **Exact Slot Capacity Bound for Folded Tree 2 (`format::SLOT_NODES[2] = 254`)**:
Every strictly increasing list of at most 22 folded indices `< 2^16` produces at most **254**
supplied sibling nodes at depth 18. -/
theorem suppliedPositions_18_folded_le_254 (L : List Nat)
    (hL : L.Pairwise (· < ·)) (hlen : L.length ≤ 22) (hbound : ∀ q ∈ L, q < 2 ^ 16) :
    (suppliedPositions 18 L).length ≤ 254 := by
  have htel := suppliedPositions_length_telescoping 18 (by omega) L
  have hle_orig : ∀ d, (levelAt d L).length ≤ L.length := fun d => levelAt_length_le d L
  have h12 : (levelAt 12 L).length ≤ 16 := by
    simpa using levelAt_length_le_pow 12 16 L hL hbound
  have h13 : (levelAt 13 L).length ≤ 8 := by
    simpa using levelAt_length_le_pow 13 16 L hL hbound
  have h14 : (levelAt 14 L).length ≤ 4 := by
    simpa using levelAt_length_le_pow 14 16 L hL hbound
  have h15 : (levelAt 15 L).length ≤ 2 := by
    simpa using levelAt_length_le_pow 15 16 L hL hbound
  have h16 : (levelAt 16 L).length ≤ 1 := by
    simpa using levelAt_length_le_pow 16 16 L hL hbound
  have h17 : (levelAt 17 L).length ≤ 1 := by
    simpa using levelAt_length_le_pow 17 16 L hL hbound
  have h18 : (levelAt 18 L).length ≤ 1 := by
    simpa using levelAt_length_le_pow 18 16 L hL hbound
  have hsplit : ∑ d ∈ Finset.Ico 1 18, (levelAt d L).length =
      (∑ d ∈ Finset.Ico 1 12, (levelAt d L).length) +
      ((levelAt 12 L).length + (levelAt 13 L).length + (levelAt 14 L).length +
       (levelAt 15 L).length + (levelAt 16 L).length + (levelAt 17 L).length) := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ 17),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 16),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 15),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 14),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 13),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 12)]
    omega
  have hlow : ∑ d ∈ Finset.Ico 1 12, (levelAt d L).length ≤ 11 * L.length := by
    calc ∑ d ∈ Finset.Ico 1 12, (levelAt d L).length
        ≤ ∑ _d ∈ Finset.Ico 1 12, L.length := Finset.sum_le_sum (fun d _ => hle_orig d)
      _ = 11 * L.length := by simp
  omega

/-! ## 6. Exact Correctness of `known_node` & `append_merged_nodes` (`pack_tree`) -/

/-- Exact functional model of `one_tx::known_node` (`one_tx.rs:1096-1101`). -/
def knownNode {α : Type} (known : List ((Nat × Nat) × α)) (pos : Nat × Nat) : Option α :=
  (known.find? (fun kv => decide (kv.1 = pos))).map Prod.snd

/-- Exact functional model of `one_tx::append_merged_nodes` (`one_tx.rs:1104-1114`). -/
def appendMergedNodes {α : Type} (known : List ((Nat × Nat) × α))
    (merged : List (Nat × Nat)) : Option (List α) :=
  merged.mapM (knownNode known)

theorem knownNode_of_tree {α : Type} (nodeVal : Nat × Nat → α)
    (ps : List (Nat × Nat)) (pos : Nat × Nat) (hmem : pos ∈ ps) :
    knownNode (ps.map (fun p => (p, nodeVal p))) pos = some (nodeVal pos) := by
  induction ps with
  | nil => cases hmem
  | cons hd tl ih =>
      unfold knownNode at ih ⊢
      simp only [List.map_cons, List.find?_cons]
      by_cases heq : hd = pos
      · subst heq; simp
      · simp only [decide_eq_false heq]
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact absurd rfl heq
        · exact ih htl

/-- **Exact Functional Correctness of `one_tx::pack_tree` Node Merging**:
When Batch 0 (`A`) and Batch 1 (`B`) supply nodes from the same committed Merkle tree `nodeVal`,
looking up every merged position of `M = A ∪ B` in `knownA ++ knownB` ALWAYS succeeds (`some`)
and produces the exact merged multiproof stream `(suppliedPositions D M).map nodeVal` — with
ZERO Merkle hashing. -/
theorem packTreeModel_eq_merged_nodes {α : Type} (D : Nat) (nodeVal : Nat × Nat → α)
    (M A B : List Nat)
    (hM : M.Pairwise (· < ·)) (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hU : ∀ q, q ∈ M ↔ q ∈ A ∨ q ∈ B) :
    appendMergedNodes
      ((suppliedPositions D A).map (fun p => (p, nodeVal p)) ++
       (suppliedPositions D B).map (fun p => (p, nodeVal p)))
      (suppliedPositions D M) =
      some ((suppliedPositions D M).map nodeVal) := by
  have hknown : ∀ p ∈ suppliedPositions D M,
      knownNode ((suppliedPositions D A).map (fun p => (p, nodeVal p)) ++
                 (suppliedPositions D B).map (fun p => (p, nodeVal p))) p =
        some (nodeVal p) := by
    intro p hp
    rw [← List.map_append]
    apply knownNode_of_tree
    rw [List.mem_append]
    exact suppliedPositions_merged_subset_union D M A B hM hA hB hU p hp
  unfold appendMergedNodes
  generalize suppliedPositions D M = L at hknown ⊢
  induction L with
  | nil => rfl
  | cons hd tl ih =>
      have hhd := hknown hd List.mem_cons_self
      have htl := ih (fun p hp => hknown p (List.mem_cons_of_mem _ hp))
      simp only [List.mapM_cons, List.map_cons, hhd, htl]
      rfl

#print axioms mem_suppliedPositions_iff
#print axioms suppliedPositions_merged_subset_union
#print axioms suppliedPositions_length_telescoping
#print axioms suppliedPositions_18_le_296
#print axioms suppliedPositions_18_folded_le_254
#print axioms packTreeModel_eq_merged_nodes

end CpLink
