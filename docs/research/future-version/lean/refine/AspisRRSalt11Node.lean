import AspisRRSalt11Code
import AspisRR205Fail
import AspisRR205Pre

/-! RR-SALT round 11, item 3 (part 1): the node addresses of a sampled tree at a parametric
tag, and the charge of `NodeHit` for them.

`nodeInputsPT τ a t T s` is round 201's `nodeInputsP` with the node address `nodeAddrT τ`. It is
the image of `nodeInputsP` under `swapHead τ` (replace the first byte by `τ`); every address of
`nodeInputsP` begins with `0x12`. Hence an event "some address of a list `vw` is a node address
at tag `τ`" is contained in the event "some address of the list `vw.map (0x12 :: tail)` is a node
address at tag `0x12`", a list of the same length, and `nodeHit_partial` (round 201) transports:
`nodeHit_partialT` is its statement at every tag, with the same hypotheses and the same term
`Q * 262143 / 2^256`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt11
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Replace the first byte. -/
def swapHead (τ : Fin 256) (y : Bytes) : Bytes := τ :: y.tail

/-- Node addresses under a partial sample, at tag `τ`. -/
def nodeInputsPT (τ : Fin 256) (a : Nat → Bytes) (t : Table Bytes State) :
    (tree : Round176.HashTree) → PartialTree.Samples a t tree → List Bytes
  | .leaf _, _ => []
  | .node l r, s => nodeInputsPT τ a t l s.1 ++ nodeInputsPT τ a t r s.2.1 ++
      [nodeAddrT τ (PartialTree.root a t l s.1) (PartialTree.root a t r s.2.1)]

theorem nodeInputsP_head (a : Nat → Bytes) (t : Table Bytes State) :
    ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a t tree) (y : Bytes),
      y ∈ nodeInputsP a t tree s → y.head? = some 0x12
  | .leaf _, _, y, h => by simp [nodeInputsP] at h
  | .node l r, s, y, h => by
    simp only [nodeInputsP, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact nodeInputsP_head a t l s.1 y h
    · exact nodeInputsP_head a t r s.2.1 y h
    · subst h; rfl

/-- The charge of `NodeHit` at every node tag: round 201's `nodeHit_partial`. -/
theorem nodeHit_partialT (τ : Fin 256) {L : Type} [Fintype L] [Nonempty L]
    (lv : L → Nat → State → State)
    (hl : ∀ p, Uni (fun q : L × State => lv q.1 p q.2))
    (a : Nat → Bytes) (inst : L → Table Bytes State) (tree : Round176.HashTree)
    (hinst : ∀ l, ∀ p ∈ tree.leaves, ∀ x : State, ((inst l) (a p)).getD x = lv l p x)
    (hi : internal tree = 262143) (vw : List Bytes) (Q : Nat) (cap : vw.length ≤ Q) :
    mean (fun l : L => mean (fun s : PartialTree.Samples a (inst l) tree =>
      if ∃ x ∈ vw, x ∈ nodeInputsPT τ a (inst l) tree s then (1 : ℚ) else 0)) ≤
      (Q : ℚ) * 262143 / (2 : ℚ)^256 := by
  let toFixed (x : Bytes) : Bytes :=
    [0x12] ++ (x.drop 1).take 32 ++ [0xFF] ++ (x.drop 1).drop 32
  have toFixed_node (l r : State) : toFixed (nodeAddrT τ l r) = Fixed.nodeAddress l r := by
    change [0x12] ++ (bytes l ++ bytes r).take 32 ++ [0xFF] ++
      (bytes l ++ bytes r).drop 32 = [0x12] ++ bytes l ++ [0xFF] ++ bytes r
    have ht : (bytes l ++ bytes r).take 32 = bytes l := by
      rw [List.take_append,bytes_length,Nat.sub_self,List.take_zero,List.append_nil,
        ← bytes_length l,List.take_length]
    have hd : (bytes l ++ bytes r).drop 32 = bytes r := by
      rw [← bytes_length l,List.drop_left' rfl]
    rw [ht,hd]
  have lift_mem (tab : Table Bytes State) :
      ∀ (tr : Round176.HashTree) (sm : PartialTree.Samples a tab tr) (y : Bytes),
        y ∈ nodeInputsPT τ a tab tr sm → toFixed y ∈ nodeInputsP a tab tr sm := by
    intro tr
    induction tr with
    | leaf i => intro sm y hy; simp [nodeInputsPT] at hy
    | node l r il ir =>
      intro sm y hy
      simp only [nodeInputsPT,List.mem_append,List.mem_singleton] at hy
      simp only [nodeInputsP,List.mem_append,List.mem_singleton]
      rcases hy with (hy | hy) | hy
      · exact Or.inl (Or.inl (il sm.1 y hy))
      · exact Or.inl (Or.inr (ir sm.2.1 y hy))
      · exact Or.inr (by rw [hy,toFixed_node])
  have base := nodeHit_partial lv hl a inst tree hinst hi (vw.map toFixed) Q
    (by simpa only [List.length_map] using cap)
  refine le_trans ?_ base
  apply AspisRR.LazyContext.mean_mono
  intro l
  apply AspisRR.LazyContext.mean_mono
  intro s
  by_cases h : ∃ x ∈ vw, x ∈ nodeInputsPT τ a (inst l) tree s
  · rw [if_pos h]
    obtain ⟨x,hx,hxm⟩ := h
    rw [if_pos]
    exact ⟨toFixed x,List.mem_map.mpr ⟨x,hx,rfl⟩,lift_mem (inst l) tree s x hxm⟩
  · rw [if_neg h]
    split <;> norm_num

/-! ### The sampled tree with nothing installed -/

/-- The empty installed table: every leaf and node cell of the tree is drawn fresh. -/
def emptyT : Table Bytes State := fun _ => none

theorem uni_unit : Uni (fun q : Unit × State => q.2) := by
  intro f
  exact (mean_prod (fun (_ : Unit) (x : State) => f x)).trans (mean_const _)

/-- `NodeHit` for a sampled tree with no installed cell, at every tag: a fixed list of at most `Q`
addresses contains a node address of the tree with mass at most `Q * 262143 / 2^256`. -/
theorem node_sample_mean (τ : Fin 256) (T : Round176.HashTree) (hi : internal T = 262143)
    (a : Nat → Bytes) (vw : List Bytes) (Q : Nat) (cap : vw.length ≤ Q) :
    mean (fun s : PartialTree.Samples a emptyT T =>
      if ∃ x ∈ vw, x ∈ nodeInputsPT τ a emptyT T s then (1 : ℚ) else 0) ≤
      (Q : ℚ) * 262143 / (2 : ℚ)^256 := by
  have h := nodeHit_partialT τ (L := Unit) (fun _ _ x => x) (fun _ => uni_unit) a (fun _ => emptyT) T
    (fun _ _ _ x => by simp [emptyT]) hi vw Q cap
  have e : (mean fun l : Unit => mean (fun s : PartialTree.Samples a emptyT T =>
      if ∃ x ∈ vw, x ∈ nodeInputsPT τ a emptyT T s then (1 : ℚ) else 0)) =
      mean (fun s : PartialTree.Samples a emptyT T =>
        if ∃ x ∈ vw, x ∈ nodeInputsPT τ a emptyT T s then (1 : ℚ) else 0) := mean_const _
  rw [e] at h
  exact h

theorem logT_length (τ : Fin 256) (a : Nat → Bytes) (t : Table Bytes State) :
    ∀ (T : Round176.HashTree) (s : PartialTree.Samples a t T), (logT τ a t T s).length = T.cells
  | .leaf _, _ => rfl
  | .node l r, s => by
    simp only [logT, List.length_append, List.length_singleton, Round176.HashTree.cells,
      logT_length τ a t l s.1, logT_length τ a t r s.2.1]

theorem cells_perfect (n i : Nat) : (Round176.HashTree.perfect n i).cells + 1 = 2 ^ (n + 1) := by
  induction n generalizing i with
  | zero => simp [Round176.HashTree.perfect, Round176.HashTree.cells]
  | succ n ih =>
    have a := ih (2 * i)
    have b := ih (2 * i + 1)
    simp only [Round176.HashTree.perfect, Round176.HashTree.cells]
    rw [pow_succ]
    omega

theorem TT3_cells : TT3.cells = 524287 := by
  have := cells_perfect 18 0
  unfold TT3
  norm_num at this ⊢
  omega

theorem TT3_internal : internal TT3 = 262143 := by
  have := internal_perfect 18 0
  unfold TT3
  norm_num at this ⊢
  omega

/-! ### The union bound along the sampled chain -/

/-- `lazyMean` is monotone when the inequality is required only at the views that occur. -/
theorem lazyMean_mono_eval {X : Type} (p : Program Bytes State X) (t : Table Bytes State)
    (F G : View Bytes State X → ℚ)
    (h : ∀ H, F (eval (complete t H) p) ≤ G (eval (complete t H) p)) :
    lazyMean p t F ≤ lazyMean p t G := by
  have e : lazyMean p t F = lazyMean p t (fun v => min (F v) (G v)) := by
    apply Round102.lazyMean_eval_congr
    intro H
    exact (min_eq_left (h H)).symm
  rw [e]
  apply FS.lazyMean_mono
  intro v
  exact min_le_right _ _

variable {Y Z : Type}

/-- The mass, along the sampled chain, of the first non-fresh stage whose failure is NOT a node
address of the tree in the cache before it (a leaf address in the cache, or an address twice in
the tree's own log). `vl` is the log of everything before the stage; the cache is its writes. -/
def OthK (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → List (Bytes × State) → ℚ
  | 0, _, _ => 0
  | k + 1, y, vl => lazyMean (mid y) (Round167.cacheWrites vl emptyT) (fun m =>
      mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
        let l := (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s)
        if PartialFresh emptyT (Round167.cacheWrites m.1 (Round167.cacheWrites vl emptyT)) l.1 then
          OthK τ T mid addr upd k (upd y m l) (vl ++ m.1 ++ l.1)
        else if ∃ x ∈ (vl ++ m.1).map Prod.fst, x ∈ nodeInputsPT τ (addr y m.2) emptyT T s
          then 0 else 1))

/-- The charge of node-address cache hits at the stage that follows `n` earlier entries. -/
def nbT (n : Nat) : ℚ := (n : ℚ) * 262143 / (2 : ℚ)^256

theorem nbT_nonneg (n : Nat) : 0 ≤ nbT n := by unfold nbT; positivity

theorem noParents_empty (τ : Fin 256) : ∀ l r, emptyT (nodeAddrT τ l r) = none := fun _ _ => rfl

theorem extends_empty (cur : Table Bytes State) : Round178.Extends emptyT cur := by
  intro i v h
  simp [emptyT] at h

theorem chain_node_bound (τ : Fin 256) (T : Round176.HashTree) (hi : internal T = 262143)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (μ : Nat)
    (hmid : ∀ y cur H, (eval (complete cur H) (mid y)).1.length ≤ μ) (k : Nat) :
    ∀ (y : Y) (vl : List (Bytes × State)) (q : Nat), vl.length ≤ q →
      sampHT τ T emptyT 1 mid addr upd k y (Round167.cacheWrites vl emptyT) (fun _ _ => 0) ≤
        (∑ j ∈ Finset.range k, nbT (q + μ + j * (μ + T.cells))) + OthK τ T mid addr upd k y vl := by
  induction k with
  | zero =>
    intro y vl q _
    simp [sampHT, OthK]
  | succ k ih =>
    intro y vl q hq
    simp only [sampHT, OthK]
    set δ : Nat := μ + T.cells with hδ
    set Sk : ℚ := ∑ j ∈ Finset.range k, nbT (q + δ + μ + j * δ) with hSk
    have Sk_nonneg : 0 ≤ Sk := Finset.sum_nonneg (fun j _ => nbT_nonneg _)
    set cur := Round167.cacheWrites vl emptyT with hcur
    have sumeq : (∑ j ∈ Finset.range (k + 1), nbT (q + μ + j * (μ + T.cells))) =
        Sk + nbT (q + μ) := by
      rw [Finset.sum_range_succ']
      simp only [hSk, hδ, zero_mul, add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring
    rw [sumeq]
    -- the integrand to compare with
    let O : View Bytes State Z → ℚ := fun m =>
      mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
        let l := (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s)
        if PartialFresh emptyT (Round167.cacheWrites m.1 cur) l.1 then
          OthK τ T mid addr upd k (upd y m l) (vl ++ m.1 ++ l.1)
        else if ∃ x ∈ (vl ++ m.1).map Prod.fst, x ∈ nodeInputsPT τ (addr y m.2) emptyT T s
          then 0 else 1)
    have step : lazyMean (mid y) cur (fun m =>
        let u := Round167.cacheWrites m.1 cur
        mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
          let l := (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s)
          if PartialFresh emptyT u l.1 then
            sampHT τ T emptyT 1 mid addr upd k (upd y m l) (Round167.cacheWrites l.1 u)
              (fun _ _ => 0)
          else 1)) ≤
        lazyMean (mid y) cur (fun m => nbT (q + μ) + (Sk + O m)) := by
      apply lazyMean_mono_eval
      intro H
      generalize hm : eval (complete cur H) (mid y) = m
      have hml : m.1.length ≤ μ := by rw [← hm]; exact hmid y cur H
      dsimp only
      have hnode := node_sample_mean τ T hi (addr y m.2) ((vl ++ m.1).map Prod.fst) (q + μ)
        (by simp only [List.length_map, List.length_append]; omega)
      calc _ ≤ mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
            (if ∃ x ∈ (vl ++ m.1).map Prod.fst, x ∈ nodeInputsPT τ (addr y m.2) emptyT T s
              then (1 : ℚ) else 0) +
            (Sk + (if PartialFresh emptyT (Round167.cacheWrites m.1 cur)
                (logT τ (addr y m.2) emptyT T s) then
              OthK τ T mid addr upd k (upd y m (logT τ (addr y m.2) emptyT T s,
                PartialTree.root (addr y m.2) emptyT T s)) (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s)
             else if ∃ x ∈ (vl ++ m.1).map Prod.fst, x ∈ nodeInputsPT τ (addr y m.2) emptyT T s
              then 0 else 1))) := by
            apply AspisRR.LazyContext.mean_mono
            intro s
            by_cases fr : PartialFresh emptyT (Round167.cacheWrites m.1 cur)
                (logT τ (addr y m.2) emptyT T s)
            · simp only [if_pos fr]
              have hlen : (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s).length ≤ q + δ := by
                simp only [List.length_append, logT_length, hδ]
                omega
              have := ih (upd y m (logT τ (addr y m.2) emptyT T s,
                PartialTree.root (addr y m.2) emptyT T s))
                (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s) (q + δ) hlen
              rw [Round205.cacheWrites_append, Round205.cacheWrites_append] at this
              have hnn : (0 : ℚ) ≤ (if ∃ x ∈ (vl ++ m.1).map Prod.fst,
                  x ∈ nodeInputsPT τ (addr y m.2) emptyT T s then (1 : ℚ) else 0) := by
                split <;> norm_num
              have e2 : (∑ j ∈ Finset.range k, nbT (q + δ + μ + j * (μ + T.cells))) = Sk := rfl
              rw [e2] at this
              rw [hcur]
              linarith
            · simp only [if_neg fr]
              by_cases nd : ∃ x ∈ (vl ++ m.1).map Prod.fst,
                  x ∈ nodeInputsPT τ (addr y m.2) emptyT T s
              · simp only [if_pos nd]; linarith
              · simp only [if_neg nd]; linarith
        _ = mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
              if ∃ x ∈ (vl ++ m.1).map Prod.fst, x ∈ nodeInputsPT τ (addr y m.2) emptyT T s
                then (1 : ℚ) else 0) + (Sk + O m) := by
            rw [mean_add, mean_add, mean_const]
        _ ≤ _ := by
            have hn : nbT (q + μ) = ((q + μ : Nat) : ℚ) * 262143 / (2 : ℚ)^256 := rfl
            linarith
    refine le_trans step ?_
    rw [FS.lazyMean_add, FS.lazyMean_const, FS.lazyMean_add, FS.lazyMean_const]
    linarith

/-- The lazy form: the mass that some stage of the chain is not fresh (value `1` on a non-fresh
stage), for the chain of the real tree law, is the sampled chain's, hence bounded. -/
theorem chain_node_bound_lazy (τ : Fin 256) (T : Round176.HashTree) (hi : internal T = 262143)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (μ : Nat)
    (hmid : ∀ y cur H, (eval (complete cur H) (mid y)).1.length ≤ μ) (k : Nat)
    (y : Y) (vl : List (Bytes × State)) (q : Nat) (hq : vl.length ≤ q) :
    lazyHT τ T emptyT 1 mid addr upd k y (Round167.cacheWrites vl emptyT) (fun _ _ => 0) ≤
      (∑ j ∈ Finset.range k, nbT (q + μ + j * (μ + T.cells))) + OthK τ T mid addr upd k y vl := by
  rw [chain_lawHT τ T emptyT 1 (noParents_empty τ) mid addr upd k y _ _ (extends_empty _)]
  exact chain_node_bound τ T hi mid addr upd μ hmid k y vl q hq

/-! ### The run is at most the fresh chain plus the non-fresh mass -/

theorem lazyGT_le_one (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State) (fin : Y → Table Bytes State → ℚ),
      (∀ y c, fin y c ≤ 1) → lazyGT τ T mid addr upd k y cur fin ≤ 1 := by
  induction k with
  | zero => intro y cur fin h; exact h y cur
  | succ k ih =>
    intro y cur fin h
    simp only [lazyGT]
    calc _ ≤ lazyMean (mid y) cur (fun _ => (1 : ℚ)) := by
          apply FS.lazyMean_mono
          intro m
          calc _ ≤ lazyMean (programT τ (addr y m.2) T) (Round167.cacheWrites m.1 cur)
                  (fun _ => (1 : ℚ)) := by
                apply FS.lazyMean_mono
                intro l
                exact ih _ _ fin h
            _ = 1 := FS.lazyMean_const _ _ _
      _ = 1 := FS.lazyMean_const _ _ _

/-- The chain without the freshness indicator is at most the fresh chain plus the mass of a
non-fresh stage (round 201's `lazyG_le_split` at every tag). -/
theorem lazyGT_le_split (τ : Fin 256) (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State) (fin : Y → Table Bytes State → ℚ),
      (∀ y c, fin y c ≤ 1) →
      lazyGT τ T mid addr upd k y cur fin ≤
        lazyHT τ T installed 0 mid addr upd k y cur fin +
        lazyHT τ T installed 1 mid addr upd k y cur (fun _ _ => 0) := by
  induction k with
  | zero =>
    intro y cur fin h
    simp only [lazyGT, lazyHT]
    have := h y cur
    linarith
  | succ k ih =>
    intro y cur fin h
    simp only [lazyGT, lazyHT]
    rw [← FS.lazyMean_add]
    apply FS.lazyMean_mono
    intro m
    rw [← FS.lazyMean_add]
    apply FS.lazyMean_mono
    intro l
    by_cases fr : PartialFresh installed (Round167.cacheWrites m.1 cur) l.1
    · simp only [if_pos fr]
      exact ih _ _ fin h
    · simp only [if_neg fr]
      have := lazyGT_le_one τ T mid addr upd k (upd y m l)
        (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur)) fin h
      linarith

/-! ### The code of one call of `genR3` -/

theorem midC_budget (D : R3Data) (m : Nat) (y : Yc) (cur : Table Bytes State) (H : Bytes → State) :
    (eval (complete cur H) (midC D m y)).1.length ≤ 1 := by
  unfold midC
  split
  · simp [eval]
  · simp [eval]

/-- `24 (q + 1) + 524288 * 276`, the sum of the node terms of the 24 stages. -/
theorem node_total_eq (q : Nat) :
    (∑ j ∈ Finset.range 24, nbT (q + 1 + j * (1 + 524287))) =
      ((24 * ((q : ℚ) + 1) + 524288 * 276) * 262143) / (2 : ℚ)^256 := by
  simp only [nbT, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-- The node-address charge for the 24 stages of a call whose cache holds `q` entries before the
call's first tree. -/
def nodeTotal (q : Nat) : ℚ := ((24 * ((q : ℚ) + 1) + 524288 * 276) * 262143) / (2 : ℚ)^256

theorem chain_sum_le (q k : Nat) (hk : k ≤ 24) :
    (∑ j ∈ Finset.range k, nbT (q + 1 + j * (1 + TT3.cells))) ≤ nodeTotal q := by
  rw [TT3_cells]
  unfold nodeTotal
  rw [← node_total_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j _ _
    exact nbT_nonneg _

/-- The node-address half of `NodeHit` for ONE call of `genR3`, for every history, tape, cache
log and tag: the mass that some tree stage of the call is non-fresh is at most `nodeTotal q`
(`q` the number of entries before the call's first tree: the prefix and the sampler's reads)
plus `OthK`, the mass of the first non-fresh stage whose failure is not a node address in the
cache (a leaf address in the cache, or an address twice in the stage's own log). -/
theorem R3_call_node (D : R3Data) (tape : RTape) (h : History)
    (vl : List (Bytes × State)) (q : Nat) (hq : vl.length ≤ q) :
    lazyHT D.tag TT3 emptyT 1 (midC D h.replies.length) (addrC D tape h h.replies.length) updC
        (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ (Round167.cacheWrites vl emptyT) (fun _ _ => 0) ≤
      nodeTotal q + OthK D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length)
        updC (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ vl := by
  refine le_trans (chain_node_bound_lazy D.tag TT3 TT3_internal _ _ updC 1
    (fun y cur H => midC_budget D _ y cur H) _ _ vl q hq) ?_
  have := chain_sum_le q (3 * nAttempts D tape h) (by have := nAttempts_le D tape h; omega)
  linarith

/-- The same after an arbitrary prefix program (the adversary's reads, the earlier honest
calls, and the sampler of this call), whose view has at most `Qp` entries on every complete
oracle: the call's non-fresh mass, averaged over the prefix, is at most `nodeTotal (|vl0| + Qp)`
plus the averaged `OthK`. -/
theorem R3_call_node_after {X : Type} (D : R3Data) (tape : RTape)
    (Pre : Program Bytes State X) (hh : View Bytes State X → History)
    (vl0 : List (Bytes × State)) (Qp : Nat)
    (hPre : ∀ H, (eval (complete (Round167.cacheWrites vl0 emptyT) H) Pre).1.length ≤ Qp) :
    lazyMean Pre (Round167.cacheWrites vl0 emptyT) (fun p =>
      lazyHT D.tag TT3 emptyT 1 (midC D (hh p).replies.length)
        (addrC D tape (hh p) (hh p).replies.length) updC (3 * nAttempts D tape (hh p))
        ⟨0, 0, 0, []⟩ (Round167.cacheWrites p.1 (Round167.cacheWrites vl0 emptyT)) (fun _ _ => 0)) ≤
      nodeTotal (vl0.length + Qp) + lazyMean Pre (Round167.cacheWrites vl0 emptyT) (fun p =>
        OthK D.tag TT3 (midC D (hh p).replies.length) (addrC D tape (hh p) (hh p).replies.length)
          updC (3 * nAttempts D tape (hh p)) ⟨0, 0, 0, []⟩ (vl0 ++ p.1)) := by
  have e : nodeTotal (vl0.length + Qp) =
      lazyMean Pre (Round167.cacheWrites vl0 emptyT) (fun _ => nodeTotal (vl0.length + Qp)) :=
    (FS.lazyMean_const _ _ _).symm
  rw [e, ← FS.lazyMean_add]
  apply lazyMean_mono_eval
  intro H
  generalize hp : eval (complete (Round167.cacheWrites vl0 emptyT) H) Pre = p
  have hpl : p.1.length ≤ Qp := by rw [← hp]; exact hPre H
  rw [← Round205.cacheWrites_append]
  exact R3_call_node D tape (hh p) (vl0 ++ p.1) (vl0.length + Qp)
    (by simp only [List.length_append]; omega)

/-- The run of one call is at most its fresh chain plus the non-fresh mass: any score of the
record at most `1`. The second term is the quantity bounded by `R3_call_node`. -/
theorem R3_call_split (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (F : View Bytes State (JointCall SRun) → ℚ) (hF : ∀ v, F v ≤ 1) (cur : Table Bytes State) :
    lazyMean (callCodeR3 D tape 0 x h) cur F ≤
      lazyHT D.tag TT3 emptyT 0 (midC D h.replies.length) (addrC D tape h h.replies.length) updC
        (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ cur
        (fun y' c => lazyMean (finC D tape x h y') c (fun s => F (y'.lg ++ s.1, s.2))) +
      lazyHT D.tag TT3 emptyT 1 (midC D h.replies.length) (addrC D tape h h.replies.length) updC
        (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ cur (fun _ _ => 0) := by
  rw [lazy_callCodeR3]
  apply lazyGT_le_split
  intro y' c
  calc _ ≤ lazyMean (finC D tape x h y') c (fun _ => (1 : ℚ)) := by
        apply FS.lazyMean_mono
        intro v
        exact hF _
    _ = 1 := FS.lazyMean_const _ _ _

#print axioms nodeHit_partialT
#print axioms node_sample_mean
#print axioms TT3_cells
#print axioms TT3_internal
#print axioms lazyMean_mono_eval
#print axioms chain_node_bound
#print axioms chain_node_bound_lazy
#print axioms lazyGT_le_split
#print axioms node_total_eq
#print axioms R3_call_split
#print axioms R3_call_node
#print axioms R3_call_node_after
end AspisRR.RoundSalt11
end
