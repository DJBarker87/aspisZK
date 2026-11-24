import AspisRRSalt10Fixed

/-! RR-SALT round 11, item 1 (tree part): the honest hash tree, its partial-sample law and the
lazy chain of rounds 200 and 201 with the node tag `τ` a PARAMETER.

`programT τ a tree` is round 176's `HashTree.program` with the node address
`nodeAddrT τ left right = [τ] ++ left ++ right` (round 9) in place of `Fixed.nodeAddress`; at
`τ = 0x12` it is the old program (`programT_default`). `logT τ` is round 178's `PartialTree.log`
with the same change; the sample type `PartialTree.Samples` and `PartialTree.root` do not mention
the tag and are reused. `product_lawT`, `tree_at_cacheT` are round 178's `product_law` and round
179's `tree_at_cache`; `lazyHT` / `sampHT` / `chain_lawHT` are round 201's `lazyH` / `sampH` /
`chain_lawH`. The proofs are those of the earlier rounds with the tag substituted; the only
hypothesis on the installed table is that it has no entry at a node address of tag `τ`. Nothing
restricts the programs, address functions, updates or scores. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt11
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.RoundSalt9
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The honest tree program with node tag `τ`. -/
def programT (τ : Fin 256) (leafAddress : Nat → Bytes) : Round176.HashTree → Program Bytes State State
  | .leaf i => .ask (leafAddress i) fun value => .done value
  | .node l r => bind (programT τ leafAddress l) fun left =>
      bind (programT τ leafAddress r) fun right =>
        .ask (nodeAddrT τ left right) fun value => .done value

theorem programT_default (leafAddress : Nat → Bytes) (tree : Round176.HashTree) :
    programT 0x12 leafAddress tree = Round176.HashTree.program leafAddress tree := by
  induction tree with
  | leaf i => rfl
  | node l r il ir =>
    simp only [programT, Round176.HashTree.program, il, ir, nodeAddrT_default]

/-- The log of a partial sample, with node tag `τ`. -/
def logT (τ : Fin 256) (a : Nat → Bytes) (t : Table Bytes State) :
    (tree : Round176.HashTree) → PartialTree.Samples a t tree → List (Bytes × State)
  | .leaf i, s => [(a i, PartialTree.answer (t (a i)) s)]
  | .node l r, s => logT τ a t l s.1 ++ logT τ a t r s.2.1 ++
      [(nodeAddrT τ (PartialTree.root a t l s.1) (PartialTree.root a t r s.2.1), s.2.2)]

theorem logT_default (a : Nat → Bytes) (t : Table Bytes State) (tree : Round176.HashTree)
    (s : PartialTree.Samples a t tree) :
    logT 0x12 a t tree s = PartialTree.log a t tree s := by
  induction tree with
  | leaf i => rfl
  | node l r il ir =>
    simp only [logT, PartialTree.log, il, ir, nodeAddrT_default]

theorem product_lawT (τ : Fin 256) (a : Nat → Bytes) (installed : Table Bytes State)
    (noParents : ∀ l r, installed (nodeAddrT τ l r) = none)
    (tree : Round176.HashTree) (score : View Bytes State State → ℚ) :
    partialMean installed (programT τ a tree) score =
      mean (fun s : PartialTree.Samples a installed tree =>
        score (logT τ a installed tree s, PartialTree.root a installed tree s)) := by
  induction tree generalizing score with
  | leaf i =>
    simp only [programT, partialMean, logT, PartialTree.root, PartialTree.Samples]
    convert PartialTree.cell_law (installed (a i)) (fun value => score ([(a i, value)], value)) using 1
    · cases installed (a i) <;> rfl
  | node l r il ir =>
    simp only [programT, partial_bind, il, ir, partialMean, noParents]
    change _ = mean (fun pair : PartialTree.Samples a installed l ×
        (PartialTree.Samples a installed r × State) =>
      score (logT τ a installed l pair.1 ++ logT τ a installed r pair.2.1 ++
        [(nodeAddrT τ (PartialTree.root a installed l pair.1) (PartialTree.root a installed r pair.2.1),
          pair.2.2)], pair.2.2))
    rw [mean_prod (fun (left : PartialTree.Samples a installed l)
        (rest : PartialTree.Samples a installed r × State) =>
      score (logT τ a installed l left ++ logT τ a installed r rest.1 ++
        [(nodeAddrT τ (PartialTree.root a installed l left) (PartialTree.root a installed r rest.1),
          rest.2)], rest.2))]
    apply mean_congr
    intro left
    rw [mean_prod (fun (right : PartialTree.Samples a installed r) (value : State) =>
      score (logT τ a installed l left ++ logT τ a installed r right ++
        [(nodeAddrT τ (PartialTree.root a installed l left) (PartialTree.root a installed r right),
          value)], value))]
    apply mean_congr
    intro right
    apply mean_congr
    intro value
    rw [List.append_assoc]

theorem tree_at_cacheT (τ : Fin 256) (a : Nat → Bytes) (tree : Round176.HashTree)
    (installed current : Table Bytes State) (extension : Round178.Extends installed current)
    (noParents : ∀ l r, installed (nodeAddrT τ l r) = none)
    (score : View Bytes State State → ℚ) :
    lazyMean (programT τ a tree) current (fun v =>
      if PartialFresh installed current v.1 then score v else 0) =
    mean (fun s : PartialTree.Samples a installed tree =>
      let v := (logT τ a installed tree s, PartialTree.root a installed tree s)
      if PartialFresh installed current v.1 then score v else 0) := by
  rw [partial_fresh_law _ installed current extension]
  exact product_lawT τ a installed noParents tree _

/-- Round 201's one-tree law with the value `bad` on the non-fresh branch, node tag `τ`. -/
theorem tree_at_cache_badT (τ : Fin 256) (a : Nat → Bytes) (tree : Round176.HashTree)
    (installed current : Table Bytes State) (bad : ℚ)
    (extension : Round178.Extends installed current)
    (noParents : ∀ l r, installed (nodeAddrT τ l r) = none)
    (score : View Bytes State State → ℚ) :
    lazyMean (programT τ a tree) current (fun v =>
      if PartialFresh installed current v.1 then score v else bad) =
    mean (fun s : PartialTree.Samples a installed tree =>
      let v := (logT τ a installed tree s, PartialTree.root a installed tree s)
      if PartialFresh installed current v.1 then score v else bad) := by
  have e1 : (fun v : View Bytes State State =>
      if PartialFresh installed current v.1 then score v else bad) =
      fun v => (if PartialFresh installed current v.1 then score v - bad else 0) + bad := by
    funext v
    by_cases fr : PartialFresh installed current v.1
    · simp only [if_pos fr]; ring
    · simp only [if_neg fr]; ring
  rw [e1, FS.lazyMean_add, FS.lazyMean_const,
    tree_at_cacheT τ a tree installed current extension noParents (fun v => score v - bad)]
  have hc : (mean fun _ : PartialTree.Samples a installed tree => bad) = bad := mean_const bad
  have h2 : ∀ g : PartialTree.Samples a installed tree → ℚ,
      mean g + bad = mean (fun s => g s + bad) := by
    intro g
    have := mean_add g (fun _ => bad)
    simp only [hc] at this
    exact this.symm
  rw [h2]
  apply mean_congr
  intro s
  by_cases fr : PartialFresh installed current (logT τ a installed tree s)
  · simp only [if_pos fr]; ring
  · simp only [if_neg fr]; ring

variable {Y Z : Type}

def lazyHT (τ : Fin 256) (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → Table Bytes State → (Y → Table Bytes State → ℚ) → ℚ
  | 0, y, cur, fin => fin y cur
  | k + 1, y, cur, fin =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      lazyMean (programT τ (addr y m.2) T) u (fun l =>
        if PartialFresh installed u l.1 then
          lazyHT τ T installed bad mid addr upd k (upd y m l) (Round167.cacheWrites l.1 u) fin
        else bad))

def sampHT (τ : Fin 256) (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → Table Bytes State → (Y → Table Bytes State → ℚ) → ℚ
  | 0, y, cur, fin => fin y cur
  | k + 1, y, cur, fin =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      mean (fun s : PartialTree.Samples (addr y m.2) installed T =>
        let l := (logT τ (addr y m.2) installed T s,
          PartialTree.root (addr y m.2) installed T s)
        if PartialFresh installed u l.1 then
          sampHT τ T installed bad mid addr upd k (upd y m l) (Round167.cacheWrites l.1 u) fin
        else bad))

theorem chain_lawHT (τ : Fin 256) (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (noParents : ∀ l r, installed (nodeAddrT τ l r) = none)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State) (fin : Y → Table Bytes State → ℚ),
      Round178.Extends installed cur →
      lazyHT τ T installed bad mid addr upd k y cur fin =
        sampHT τ T installed bad mid addr upd k y cur fin := by
  induction k with
  | zero => intro y cur fin _; rfl
  | succ k ih =>
    intro y cur fin ext
    simp only [lazyHT, sampHT]
    apply Round102.lazyMean_eval_congr
    intro H
    have extu := extends_reads installed cur _ ext (Round172.eval_read_log (mid y) cur H)
    have pw : (fun l : View Bytes State State =>
        if PartialFresh installed (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1 then
          lazyHT τ T installed bad mid addr upd k (upd y (eval (complete cur H) (mid y)) l)
            (Round167.cacheWrites l.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin
        else bad) =
      (fun l : View Bytes State State =>
        if PartialFresh installed (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1 then
          sampHT τ T installed bad mid addr upd k (upd y (eval (complete cur H) (mid y)) l)
            (Round167.cacheWrites l.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin
        else bad) := by
      funext l
      by_cases fr : PartialFresh installed
          (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1
      · simp only [if_pos fr]
        exact ih _ _ fin (extends_partial installed _ _ extu fr)
      · simp only [if_neg fr]
    rw [pw]
    exact tree_at_cache_badT τ (addr y (eval (complete cur H) (mid y)).2) T installed _ bad extu noParents
      (fun v => sampHT τ T installed bad mid addr upd k (upd y (eval (complete cur H) (mid y)) v)
        (Round167.cacheWrites v.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin)

#print axioms programT_default
#print axioms logT_default
#print axioms product_lawT
#print axioms tree_at_cacheT
#print axioms tree_at_cache_badT
#print axioms chain_lawHT
end AspisRR.RoundSalt11
end
