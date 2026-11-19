import AspisRR178Census

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round178
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
section Terminal
attribute [local irreducible] mean Round176.HashTree.perfect Round176.HashTree.program
  Round168.campaign Round168.Fixed.campaign Round174.stagedTable
  Round163Core.indexedLog Round163Core.indexedValue pairTreeLog Round168.Fixed.saltAt
  Round177.callLeafAddress fixedLeaf
open Round176.HashTree

/-- The freshness indicator of the fixed-address product law is entailed
by the original END clean branch, after injective-salt pre-sampling. -/
theorem fixed_pair_clean (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : let K := complete (Round174.stagedTable coins salt labels) H
      ¬ Round56.Collision iv Round168.Fixed.Q (run K (Round168.campaign coins f D))) :
    let t := Round174.stagedTable coins salt labels
    let p := bind (program (fixedLeaf salt 0) (perfect 18 0)) fun left =>
      bind (program (fixedLeaf salt 1) (perfect 18 0)) fun right => .done (left,right)
    PartialFresh t t (eval (complete t H) p).1 := by
  intro t p
  rw [staged_pair_eval coins salt labels good H]
  exact staged_pair_partial_fresh coins salt labels f D iv H clean

/-- Complete two-tree terminal-continuation law. The continuation is arbitrary,
and the full honest cache, complete log and both published roots are retained.
This does not reorder the campaign's intervening public/background phases. -/
theorem fixed_pair_terminal_product {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : State × State → Program Bytes State O)
    (score : View Bytes State (State × State) → View Bytes State O → ℚ) :
    let t := Round174.stagedTable coins salt labels
    let tree := perfect 18 0
    let p := bind (program (fixedLeaf salt 0) tree) fun left =>
      bind (program (fixedLeaf salt 1) tree) fun right => .done (left,right)
    lazyMean p t (fun r => if PartialFresh t t r.1 then
      lazyMean (post r.2) (Round167.cacheWrites r.1 t) (score r) else 0) =
      mean (fun s : PartialTree.Samples (fixedLeaf salt 0) t tree ×
          PartialTree.Samples (fixedLeaf salt 1) t tree =>
        let r := (PartialTree.log (fixedLeaf salt 0) t tree s.1 ++
          PartialTree.log (fixedLeaf salt 1) t tree s.2,
          (PartialTree.root (fixedLeaf salt 0) t tree s.1,PartialTree.root (fixedLeaf salt 1) t tree s.2))
        if PartialFresh t t r.1 then
          lazyMean (post r.2) (Round167.cacheWrites r.1 t) (score r) else 0) :=
  fixed_pair_product coins salt labels (fun r =>
    lazyMean (post r.2) (Round167.cacheWrites r.1 (Round174.stagedTable coins salt labels)) (score r))

end Terminal
namespace RootFactor
open Round176.HashTree

abbrev Body (a : Nat → Bytes) (t : Table Bytes State) (n i : Nat) :=
  PartialTree.Samples a t (perfect n (2*i)) × PartialTree.Samples a t (perfect n (2*i+1))

def assemble (a : Nat → Bytes) (t : Table Bytes State) (n i : Nat)
    (body : Body a t n i) (root : State) : PartialTree.Samples a t (perfect (n+1) i) :=
  (body.1,(body.2,root))

def splitEquiv (a b : Nat → Bytes) (t : Table Bytes State) (n i : Nat) :
    ((State × State) × (Body a t n i × Body b t n i)) ≃
      (PartialTree.Samples a t (perfect (n+1) i) × PartialTree.Samples b t (perfect (n+1) i)) where
  toFun x := (assemble a t n i x.2.1 x.1.1,assemble b t n i x.2.2 x.1.2)
  invFun s := ((s.1.2.2,s.2.2.2),((s.1.1,s.1.2.1),(s.2.1,s.2.2.1)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Public roots are independent coordinates before the good indicator is
applied. The observable retains that indicator, so this is unnormalized. -/
theorem roots_first (a b : Nat → Bytes) (t : Table Bytes State) (n i : Nat)
    (score : PartialTree.Samples a t (perfect (n+1) i) ×
      PartialTree.Samples b t (perfect (n+1) i) → ℚ) :
    mean score = mean (fun roots : State × State =>
      mean (fun body : Body a t n i × Body b t n i =>
        score (assemble a t n i body.1 roots.1,assemble b t n i body.2 roots.2))) := by
  rw [← mean_equiv (splitEquiv a b t n i) score]
  trans mean (fun x : (State × State) × (Body a t n i × Body b t n i) =>
    score (assemble a t n i x.2.1 x.1.1,assemble b t n i x.2.2 x.1.2))
  · apply mean_congr
    intro x
    rfl
  · exact mean_prod (fun (roots : State × State) (body : Body a t n i × Body b t n i) =>
      score (assemble a t n i body.1 roots.1,assemble b t n i body.2 roots.2))
end RootFactor

#print axioms fixed_pair_clean
#print axioms fixed_pair_terminal_product
#print axioms RootFactor.roots_first
end AspisRR.Round178
end
