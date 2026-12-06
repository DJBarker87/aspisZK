import AspisRR179Phases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round179
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23
open Round178 Round176.HashTree
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean perfect program Round174.stagedTable Round178.fixedLeaf

/-- Semantic phase 0, opening hits, then sampler 1, in that order. -/
def middlePhase (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (root : State) : Program Bytes State Unit :=
  bind (Round173.semanticPhase Round155.fixedPublic root) fun _ =>
    bind (openings (fixedLeaf salt 0)) fun _ =>
      bind (Round168.Fixed.sample (Round168.expand (Round168.decodeCoins coins)) 1 0)
        fun _ => .done ()

/-- Semantic phase 1 and opening hits precede the arbitrary public suffix. -/
def tailPhase {O : Type} (salt : Fin Round168.Fixed.N → State)
    (post : Reply → Reply → Program Bytes State O) (left right : State) : Program Bytes State O :=
  bind (Round173.semanticPhase Round155.fixedPublic right) fun _ =>
    bind (openings (fixedLeaf salt 1)) fun _ =>
      post (some (Round155.proofInput Round155.fixedPublic left))
        (some (Round155.proofInput Round155.fixedPublic right))

/-- Score all five chronological blocks, including the original suffix view.
Only the two honest tree blocks have a partial-fresh indicator. -/
def chronologicalMean {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (score : View Bytes State Public → View Bytes State State → View Bytes State Unit →
      View Bytes State State → View Bytes State O → ℚ) : ℚ :=
  let t := Round174.stagedTable coins salt labels
  lazyMean (Round168.Fixed.sample (Round168.expand (Round168.decodeCoins coins)) 0 0) t (fun p =>
    let c := Round167.cacheWrites p.1 t
    lazyMean (program (fixedLeaf salt 0) (perfect 18 0)) c (fun l =>
      if PartialFresh t c l.1 then
        let u := Round167.cacheWrites l.1 c
        lazyMean (middlePhase coins salt l.2) u (fun m =>
          let v := Round167.cacheWrites m.1 u
          lazyMean (program (fixedLeaf salt 1) (perfect 18 0)) v (fun r =>
            if PartialFresh t v r.1 then
              lazyMean (tailPhase salt post l.2 r.2) (Round167.cacheWrites r.1 v) (score p l m r)
            else 0))
      else 0))

/-- Independent tree coordinates are drawn in place; the middle public
program still runs with the complete first-tree and sampler caches. -/
def productMean {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (score : View Bytes State Public → View Bytes State State → View Bytes State Unit →
      View Bytes State State → View Bytes State O → ℚ) : ℚ :=
  let t := Round174.stagedTable coins salt labels
  lazyMean (Round168.Fixed.sample (Round168.expand (Round168.decodeCoins coins)) 0 0) t (fun p =>
    let c := Round167.cacheWrites p.1 t
    mean (fun s : PartialTree.Samples (fixedLeaf salt 0) t (perfect 18 0) =>
      let l := (PartialTree.log (fixedLeaf salt 0) t (perfect 18 0) s,
        PartialTree.root (fixedLeaf salt 0) t (perfect 18 0) s)
      if PartialFresh t c l.1 then
        let u := Round167.cacheWrites l.1 c
        lazyMean (middlePhase coins salt l.2) u (fun m =>
          let v := Round167.cacheWrites m.1 u
          mean (fun s : PartialTree.Samples (fixedLeaf salt 1) t (perfect 18 0) =>
            let r := (PartialTree.log (fixedLeaf salt 1) t (perfect 18 0) s,
              PartialTree.root (fixedLeaf salt 1) t (perfect 18 0) s)
            if PartialFresh t v r.1 then
              lazyMean (tailPhase salt post l.2 r.2) (Round167.cacheWrites r.1 v) (score p l m r)
            else 0))
      else 0))

/-- Exact sequential product transport, retaining the two tree indicators
and every public-phase cache. This is not yet a blind reference law. -/
theorem staged_interleaved_product {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (score : View Bytes State Public → View Bytes State State → View Bytes State Unit →
      View Bytes State State → View Bytes State O → ℚ) :
    chronologicalMean coins salt labels post score = productMean coins salt labels post score := by
  exact prefix_interleaved_tree_product
    (Round168.Fixed.sample (Round168.expand (Round168.decodeCoins coins)) 0 0)
    (fun _ => fixedLeaf salt 0) (fun _ => fixedLeaf salt 1) (perfect 18 0) (perfect 18 0)
    (Round174.stagedTable coins salt labels) (Round174.stagedTable coins salt labels)
    (fun _ _ hit => hit) (Round178.staged_no_parents coins salt labels)
    (fun _ => middlePhase coins salt)
    (fun _ left _ right => tailPhase salt post left right) score

#print axioms staged_interleaved_product
end AspisRR.Round179
end
