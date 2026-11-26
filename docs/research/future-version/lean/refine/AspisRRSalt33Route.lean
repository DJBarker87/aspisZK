import AspisRRSalt11TreeT
import AspisRR163Completed

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt33
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt9 AspisRR.Round163Core

/-- The tagged node address determines its tag. -/
theorem node_tag_injective (t u : Fin 256) (l r l' r' : State)
    (eq : nodeAddrT t l r = nodeAddrT u l' r') : t = u := by
  have h := congrArg List.head? eq
  change some t = some u at h
  exact Option.some.inj h

/-- A non-default tagged node cannot be the node read by the existing indexed tree. -/
theorem node_nondefault (t : Fin 256) (l r l' r' : State) (h : t ≠ 0x12) :
    nodeAddrT t l r ≠ Fixed.nodeAddress l' r' := by
  intro eq
  have lengths := congrArg List.length eq
  simp only [nodeAddrT,Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length] at lengths
  omega

/-- Even one level of the existing tree has a different oracle log at a non-default tag. -/
theorem indexed_one_level_ne (σ : Leaf → Nat → State) (base : Leaf)
    (t : Fin 256) (ht : t ≠ 0x12) :
    (indexedProgram σ base 1 0) ≠
      RoundSalt11.programT t (indexedAddress σ base) (Round176.HashTree.perfect 1 0) := by
  intro eq
  have logs := congrArg (fun p => (eval (fun _ => (0 : State)) p).1) eq
  simp only [indexedProgram, RoundSalt11.programT, Round176.HashTree.perfect,
    eval_bind, eval, List.nil_append, List.cons_append] at logs
  have nodes := congrArg (fun xs => xs[2]?) logs
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at nodes
  exact node_nondefault t 0 0 0 0 ht nodes.1.symm

/-- The existing completed indexed run marks C1, independently of its inputs. -/
theorem indexed_marker_family (σ : Leaf → Nat → State) (base : Leaf)
    (K : Bytes → State) (n : Nat) :
    ((indexedRun σ) base K n).eventAt (Round89.cellCount n) =
      some (.treeBuilt base.instanceId .C1 n
        ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).event
        ((indexedValue σ) base K n 0)) := indexed_marker σ base K n

#print axioms node_tag_injective
#print axioms node_nondefault
#print axioms indexed_one_level_ne
#print axioms indexed_marker_family
end AspisRR.RoundSalt33
end
