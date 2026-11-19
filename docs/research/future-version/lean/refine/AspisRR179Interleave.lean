import AspisRR178TerminalProduct

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round179
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open Round178 Round176.HashTree
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- A chronological, consistent public phase preserves installed cells. -/
theorem extends_reads {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (installed current : Table I A) (tr : List (I × A))
    (extension : Round178.Extends installed current) (valid : Round172.ReadLog current tr) :
    Round178.Extends installed (Round167.cacheWrites tr current) := by
  induction tr generalizing current with
  | nil => exact extension
  | cons entry rest ih =>
    apply ih (put current entry.1 entry.2) ?_ valid.2
    apply extends_put installed current extension
    intro value hit
    have atCurrent := extension entry.1 value hit
    rcases valid.1 with fresh | cached
    · rw [atCurrent] at fresh; cases fresh
    · exact Option.some.inj (cached.symm.trans atCurrent)

/-- The renewed tree branch also preserves every installed cell. -/
theorem extends_partial {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (installed current : Table I A) (tr : List (I × A))
    (extension : Round178.Extends installed current) (fresh : PartialFresh installed current tr) :
    Round178.Extends installed (Round167.cacheWrites tr current) := by
  induction tr generalizing current with
  | nil => exact extension
  | cons entry rest ih =>
    apply ih (put current entry.1 entry.2) ?_ fresh.2
    apply extends_put installed current extension
    intro value hit
    simpa only [hit] using fresh.1

/-- One tree can be replaced at its chronological position. Its current
cache includes every preceding public phase, rather than only earlier trees. -/
theorem tree_at_cache (a : Nat → Bytes) (tree : Round176.HashTree)
    (installed current : Table Bytes State) (extension : Round178.Extends installed current)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (score : View Bytes State State → ℚ) :
    lazyMean (program a tree) current (fun v =>
      if PartialFresh installed current v.1 then score v else 0) =
    mean (fun s : PartialTree.Samples a installed tree =>
      let v := (PartialTree.log a installed tree s,PartialTree.root a installed tree s)
      if PartialFresh installed current v.1 then score v else 0) := by
  rw [partial_fresh_law _ installed current extension]
  exact PartialTree.product_law a installed noParents tree _

/-- Two trees separated by an arbitrary oracle program. Both complete
public logs and their retained caches stay in their original positions.
The terminal program and score are arbitrary. No good mass is normalized. -/
theorem interleaved_tree_product {X O : Type}
    (a b : Nat → Bytes) (left right : Round176.HashTree)
    (installed current : Table Bytes State) (extension : Round178.Extends installed current)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (middle : State → Program Bytes State X)
    (post : State → X → State → Program Bytes State O)
    (score : View Bytes State State → View Bytes State X →
      View Bytes State State → View Bytes State O → ℚ) :
    lazyMean (program a left) current (fun l =>
      if PartialFresh installed current l.1 then
        let u := Round167.cacheWrites l.1 current
        lazyMean (middle l.2) u (fun m =>
          let v := Round167.cacheWrites m.1 u
          lazyMean (program b right) v (fun r =>
            if PartialFresh installed v r.1 then
              lazyMean (post l.2 m.2 r.2) (Round167.cacheWrites r.1 v) (score l m r)
            else 0))
      else 0) =
    mean (fun s : PartialTree.Samples a installed left =>
      let l := (PartialTree.log a installed left s,PartialTree.root a installed left s)
      if PartialFresh installed current l.1 then
        let u := Round167.cacheWrites l.1 current
        lazyMean (middle l.2) u (fun m =>
          let v := Round167.cacheWrites m.1 u
          mean (fun t : PartialTree.Samples b installed right =>
            let r := (PartialTree.log b installed right t,PartialTree.root b installed right t)
            if PartialFresh installed v r.1 then
              lazyMean (post l.2 m.2 r.2) (Round167.cacheWrites r.1 v) (score l m r)
            else 0))
      else 0) := by
  rw [tree_at_cache a left installed current extension noParents]
  apply mean_congr
  intro s
  dsimp only
  split
  next fresh =>
    apply Round102.lazyMean_eval_congr
    intro H
    apply tree_at_cache b right installed _ ?_ noParents
    apply extends_reads
    · exact extends_partial installed current _ extension fresh
    · exact Round172.eval_read_log _ _ H
  next => rfl

/-- A sampler before the first tree may likewise keep its complete cache.
This is an identity for every oracle program used for that sampler. -/
theorem prefix_interleaved_tree_product {Y X O : Type}
    (pre : Program Bytes State Y)
    (a b : Y → Nat → Bytes) (left right : Round176.HashTree)
    (installed current : Table Bytes State) (extension : Round178.Extends installed current)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (middle : Y → State → Program Bytes State X)
    (post : Y → State → X → State → Program Bytes State O)
    (score : View Bytes State Y → View Bytes State State → View Bytes State X →
      View Bytes State State → View Bytes State O → ℚ) :
    lazyMean pre current (fun p =>
      let c := Round167.cacheWrites p.1 current
      lazyMean (program (a p.2) left) c (fun l =>
        if PartialFresh installed c l.1 then
          let u := Round167.cacheWrites l.1 c
          lazyMean (middle p.2 l.2) u (fun m =>
            let v := Round167.cacheWrites m.1 u
            lazyMean (program (b p.2) right) v (fun r =>
              if PartialFresh installed v r.1 then
                lazyMean (post p.2 l.2 m.2 r.2) (Round167.cacheWrites r.1 v) (score p l m r)
              else 0))
        else 0)) =
    lazyMean pre current (fun p =>
      let c := Round167.cacheWrites p.1 current
      mean (fun s : PartialTree.Samples (a p.2) installed left =>
        let l := (PartialTree.log (a p.2) installed left s,PartialTree.root (a p.2) installed left s)
        if PartialFresh installed c l.1 then
          let u := Round167.cacheWrites l.1 c
          lazyMean (middle p.2 l.2) u (fun m =>
            let v := Round167.cacheWrites m.1 u
            mean (fun t : PartialTree.Samples (b p.2) installed right =>
              let r := (PartialTree.log (b p.2) installed right t,PartialTree.root (b p.2) installed right t)
              if PartialFresh installed v r.1 then
                lazyMean (post p.2 l.2 m.2 r.2) (Round167.cacheWrites r.1 v) (score p l m r)
              else 0))
        else 0)) := by
  apply Round102.lazyMean_eval_congr
  intro H
  apply interleaved_tree_product _ _ _ _ installed _ ?_ noParents
  exact extends_reads installed current _ extension (Round172.eval_read_log pre current H)

#print axioms extends_reads
#print axioms extends_partial
#print axioms tree_at_cache
#print axioms interleaved_tree_product
#print axioms prefix_interleaved_tree_product
end AspisRR.Round179
end
