import CausalPathReadback8

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

@[simp] theorem findSome_none9 {A B : Type} (xs : List A) :
    xs.findSome? (fun _ => (none : Option B)) = none := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [List.findSome?] using ih

/-- A symbolic list identity; no concrete tree is normalized. -/
theorem findSome_flatMap9 {A B C : Type} (xs : List A) (g : A → List B)
    (f : B → Option C) :
    (xs.flatMap g).findSome? f = xs.findSome? (fun a => (g a).findSome? f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.findSome?_append,ih,List.findSome?]
    cases (g a).findSome? f <;> rfl

theorem body_node_readback9 (x : Public) (H : Hash) (d : PModel.Input)
    (height l i : Nat) (hl : l < height) (hi : i < PModel.width height (l+1)) :
    nodeData8 (bodyEvents3 x H d height) .C1 (l+1) i =
      some (PModel.foldRow x H d (l+1) i) := by
  let f : SEvent → Option State := fun e => match e with
    | .buildNode _ t' l' i' _ _ _ _ v _ _ _ =>
        if Tree.C1 = t' ∧ l = l' ∧ i = i' then some v else none
    | _ => none
  change (bodyEvents3 x H d height).findSome? f = _
  have hn (j : Nat) :
      ((List.range (PModel.width height (j+1))).map
        (PModel.nodeEvent x H d height j (PModel.foldRow x H d j))).findSome? f =
        if l = j then some (PModel.foldRow x H d (j+1) i) else none := by
    by_cases he : l = j
    · subst j
      simpa [List.findSome?_map,Function.comp_def,f,PModel.nodeEvent,PModel.foldRow] using
        (findSome_pick8 (List.range (PModel.width height (l+1))) i
          (fun z => PModel.foldRow x H d (l+1) z) (List.mem_range.mpr hi))
    · simp [List.findSome?_map,Function.comp_def,f,PModel.nodeEvent,he]
  simp only [bodyEvents3,PModel.closed,List.findSome?_append]
  have hf : ((List.range (PModel.width height 0)).map
      (PModel.leafEvent x H d (PModel.foldRow x H d height 0))).findSome? f = none := by
    simp [List.findSome?_map,Function.comp_def,f,PModel.leafEvent]
  rw [hf]
  simp only [findSome_flatMap9,hn]
  have hh := findSome_pick8 (List.range height) l
    (fun j => PModel.foldRow x H d (j+1) i) (List.mem_range.mpr hl)
  rw [hh]
  rfl

theorem body_root_readback9 (x : Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    rootData8 (bodyEvents3 x H d height) .C1 = PModel.foldRow x H d height 0 := by
  simp [rootData8,bodyEvents3,PModel.closed,List.findSome?_append,
    List.findSome?_map,findSome_flatMap9,Function.comp_def,PModel.leafEvent,PModel.nodeEvent]

/-- The scanner's individual words and the corresponding folded positions. -/
theorem queryWord_bound9 (s : State) (u : Nat) (hu : u ∈ queryWords5 s) :
    u < 2^18 ∧ u/4 < 2^16 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  have h := Nat.mod_lt (Semantic.rank s / 2^(32*i)) (by omega : 0 < 2^18)
  constructor
  · exact h
  · omega

/-- The scanner never introduces a position outside its word inputs. -/
theorem scanWords_bound9 (ws qs : List Nat)
    (hw : ∀ u ∈ ws, u < 2^18) (hq : ∀ u ∈ qs, u < 2^18) :
    ∀ u ∈ (scanWords5 ws qs).1, u < 2^18 := by
  induction ws generalizing qs with
  | nil => exact hq
  | cons w ws ih =>
    simp only [scanWords5]
    split
    · exact hq
    · apply ih
      · intro u hu; exact hw u (List.mem_cons_of_mem _ hu)
      · intro u hu
        split at hu
        · exact hq u hu
        · rcases List.mem_append.mp hu with hu | hu
          · exact hq u hu
          · have he : u = w := List.mem_singleton.mp hu
            subst u
            exact hw w (List.mem_cons_self ..)

theorem scanPairs_bound9 (ps : List Pair5) (qs : List Nat) (s : State)
    (hq : ∀ u ∈ qs, u < 2^18) :
    ∀ u ∈ (scanPairs5 ps qs s).positions, u < 2^18 := by
  induction ps generalizing qs s with
  | nil =>
    simp only [scanPairs5]
    split <;> exact hq
  | cons p ps ih =>
    have hb := scanWords_bound9 (queryWords5 p.squeezed) qs
      (fun u hu => (queryWord_bound9 p.squeezed u hu).1) hq
    simp only [scanPairs5]
    split
    · exact hb
    · exact ih _ _ hb

theorem published_query_bound9 (q : QueryReceipt5) (u : Nat)
    (hu : u ∈ q.outcome.positions) : u < 2^18 ∧ u/4 < 2^16 := by
  have h := scanPairs_bound9 q.pairs [] q.absorbed (by simp) u hu
  exact ⟨h,by omega⟩

/-- Symbolic index division; applies at every tree level. -/
theorem path_position_bound9 (height l i : Nat) (hl : l ≤ height) (hi : i < 2^height) :
    i / 2^l < PModel.width height l := by
  have hp : 2^height = 2^(height-l)*2^l := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [PModel.width,Nat.div_lt_iff_lt_mul (by positivity)]
  rwa [← hp]

theorem sibling_bound9 (n w : Nat) (hn : n < 2*w) : siblingIndex8 n < 2*w := by
  unfold siblingIndex8
  split <;> omega

theorem path_sibling_bound9 (height l i : Nat) (hl : l < height) (hi : i < 2^height) :
    siblingIndex8 (i/2^l) < PModel.width height l := by
  have hb := path_position_bound9 height l i (by omega) hi
  have hw : PModel.width height l = 2*2^(height-l-1) := by
    unfold PModel.width
    have he : height-l = (height-l-1)+1 := by omega
    calc
      2^(height-l) = 2^((height-l-1)+1) := congrArg (fun n : Nat => 2^n) he
      _ = 2*2^(height-l-1) := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [hw] at hb ⊢
  exact sibling_bound9 _ _ hb

theorem body_level_readback9 (x : Public) (H : Hash) (d : PModel.Input)
    (height l i : Nat) (hl : l ≤ height) (hi : i < PModel.width height l) :
    nodeData8 (bodyEvents3 x H d height) .C1 l i = some (PModel.foldRow x H d l i) := by
  cases l with
  | zero =>
    simp only [nodeData8,body_leaf_readback8 x H d height i hi,Option.map_some]
    rfl
  | succ l => exact body_node_readback9 x H d height l i (by omega) hi

theorem rowSiblings_closed9 (row : Nat → PModel.Row) (n l i : Nat) :
    rowSiblings8 row n l i = (List.range n).map
      (fun j => row (l+j) (siblingIndex8 (i/2^j))) := by
  induction n generalizing l i with
  | zero => rfl
  | succ n ih =>
    simp [rowSiblings8,ih,List.range_succ_eq_map,List.map_map,Function.comp_def,
      Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm]

/-- All requested sibling lookups succeed at symbolic height. -/
theorem body_siblings_readback9 (x : Public) (H : Hash) (d : PModel.Input)
    (height i : Nat) (hi : i < 2^height) :
    (List.range height).map (fun l =>
      (nodeData8 (bodyEvents3 x H d height) .C1 l (siblingIndex8 (i/2^l))).getD zero) =
      rowSiblings8 (PModel.foldRow x H d) height 0 i := by
  rw [rowSiblings_closed9]
  apply List.map_congr_left
  intro l hl
  have hh := List.mem_range.mp hl
  rw [body_level_readback9 x H d height l _ (by omega)
    (path_sibling_bound9 height l i hh hi)]
  simp only [Option.getD_some,Nat.zero_add]

/-- Canonical C1 opening assembly, using the symbolic-height lemmas above.
Transport to the actual retained whole-call event list remains separate. -/
theorem body_opening_root9 (x : Public) (H : Hash) (d : PModel.Input)
    (i : Nat) (hi : i < 2^18) :
    recomputePath8 x H i (openingData8 (bodyEvents3 x H d 18) .C1 i).leaf.digest
      (openingData8 (bodyEvents3 x H d 18) .C1 i).siblings =
        rootData8 (bodyEvents3 x H d 18) .C1 := by
  have hl := body_leaf_readback8 x H d 18 i (by simpa [PModel.width] using hi)
  rw [openingData8_leaf _ _ _ _ hl]
  change recomputePath8 x H i (PModel.leafWord x H d i)
    ((List.range 18).map fun l =>
      (nodeData8 (bodyEvents3 x H d 18) .C1 l (siblingIndex8 (i/2^l))).getD zero) = _
  rw [body_siblings_readback9 x H d 18 i hi,body_root_readback9]
  exact recompute_root8 x H d 18 i hi

#print axioms path_sibling_bound9
#print axioms body_level_readback9
#print axioms rowSiblings_closed9
#print axioms body_siblings_readback9
#print axioms body_opening_root9
#print axioms scanWords_bound9
#print axioms scanPairs_bound9
#print axioms published_query_bound9
#print axioms path_position_bound9
#print axioms sibling_bound9
#print axioms body_node_readback9
#print axioms body_root_readback9
#print axioms queryWord_bound9
end PVSim.Causal
end
