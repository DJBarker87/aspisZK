import AspisRR128TreeControl

set_option autoImplicit false
noncomputable section
namespace AspisV8R19.MemoizedProgramLaw
open OracleResampling AspisV8PairedCommitment
variable {I A O V : Type}

/-- Finite averaging commutes with the memoised interpreter, including hits. -/
theorem lazyMean_mean [Fintype A] [Fintype V] [DecidableEq I]
    (p : Program I A O) (t : Table I A) (f : V → View I A O → ℚ) :
    lazyMean p t (fun r => mean (fun v => f v r)) =
      mean (fun v => lazyMean p t (f v)) := by
  induction p generalizing t f with
  | done o => rfl
  | ask i next ih =>
      cases ht : t i with
      | some a =>
          simpa only [lazyMean,ht] using
            ih a t (fun v r => f v ((i,a)::r.1,r.2))
      | none =>
          simp only [lazyMean,ht]
          calc
            _ = mean (fun a => mean (fun v => lazyMean (next a) (put t i a)
                (fun r => f v ((i,a)::r.1,r.2)))) :=
              mean_congr (fun a => ih a (put t i a) (fun v r => f v ((i,a)::r.1,r.2)))
            _ = _ := mean_comm _

/-- The hidden value is the ACTUAL answer of the first honest read. Its full
cache entry is retained in the continuation tables. The joint test may inspect
that answer mathematically; the public test inspects only the outcome O. -/
theorem sampled_hidden_transport [Fintype A] [Nonempty A] [DecidableEq I]
    (leaf : I) (t : Table I A) (first : t leaf = none)
    (D : A → A → I → I → (A ≃ A) → Prop) (p : A → Program I A O)
    (control : ∀ v w, ControlOblivious (D v w) (p v) (p w))
    (coverage : ∀ v w, FreshCoverage (D v w) (p v) (p w)
      (put t leaf v) (put t leaf w)) (f : O → A → ℚ) :
    lazyMean (.ask leaf p) t
      (fun r => match r.1 with | [] => 0 | (_,v)::_ => f r.2 v) =
    lazyMean (.ask leaf p) t (fun r => mean (f r.2)) := by
  simp only [lazyMean,first]
  calc
    _ = mean (fun v => mean (fun w =>
        lazyMean (p v) (put t leaf v) (fun r => f r.2 w))) :=
      HiddenHistoryTransport D p (fun v => put t leaf v) control coverage f
    _ = _ := mean_congr (fun v =>
      (lazyMean_mean (p v) (put t leaf v) (fun w r => f r.2 w)).symm)

#print axioms lazyMean_mean
#print axioms sampled_hidden_transport
end AspisV8R19.MemoizedProgramLaw

namespace AspisRR.Round128
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- Substitute only the selected honest leaf occurrence in the historical
label array. All other supplied historical labels remain unchanged. -/
def replaceLeaf (old : Nat → State) (position : Nat) (v : State) : Nat → State :=
  Function.update old position v

/-- Honest leaf-label instance at the source height and source leaf frame.
FreshCoverage is a named, retained full-cache precondition, not an inferred
consequence of SourceLeaf or source heights. It covers the two coupled runs,
all later cache hits, exact executed D-reads and baseline retention. -/
theorem honest_leaf_transport (kind : Tree) (own : Leaf)
    (_source : Round84.SourceLeaf kind own) (old : Nat → State)
    (t : Table Bytes State) (first : t own.address = none)
    (coverage : ∀ v w, FreshCoverage NodeSubstitution
      (nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)
      (nodes (Round89.treeHeight kind) (replaceLeaf old own.position w) 0)
      (put t own.address v) (put t own.address w))
    (f : State → State → ℚ) :
    lazyMean (.ask own.address (fun v =>
      nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)) t
      (fun r => match r.1 with | [] => 0 | (_,v)::_ => f r.2 v) =
    lazyMean (.ask own.address (fun v =>
      nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)) t
      (fun r => mean (f r.2)) := by
  convert sampled_hidden_transport own.address t first (fun _ _ => NodeSubstitution)
    (fun v => nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)
    (fun v w => source_height_control kind _ _ 0) coverage f using 1
  congr 1
  funext r
  rcases r with ⟨log,o⟩
  cases log with
  | nil => rfl
  | cons a rest => cases a; rfl

/-- Actual owning address has the retained round84 leaf framing. -/
theorem owning_frame (x : Public) (kind : Tree) (own : Leaf)
    (source : Round84.SourceLeaf kind own) : Round84.Frame x .leaf own.address :=
  .leaf kind own source

#print axioms honest_leaf_transport
#print axioms owning_frame
end AspisRR.Round128
