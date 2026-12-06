import AspisPrivacyCertificate63_69fo
import AspisPrivacyCertificate63_69fm
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode preludeCode honestCode3 PModel.offset

/-- Exact three native suffix counts on every stopped semantic branch.
ADDED accepted/stopped facts describe the actual local branch only. -/
theorem native_stopped_counts69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (ready : Ready) (why : Semantic.Stop)
    (accepted_added : (preludeRun26 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st)).2.outcome = .Accepted ready)
    (stopped_added : (semanticRun26 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) ready).2.outcome = .stopped why) :
    afterCounts69 H s k st = (PModel.offset 18 (18+1)+7,0,0) := by
  let b := backbone21 s
  let d := attemptData7 b.data k st
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := paddingAt14m H b (padding21 s) d
  let bs := attemptInput27 H s k st
  have prefix_added := prefix_accepted_count69 H d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum r ready accepted_added
  change (afterPrefixResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r).1.length =
    (PModel.offset 18 (18+1)+1) + semanticCount69 (semanticRun26 H bs d ready).2.outcome at prefix_added
  rw [stopped_added] at prefix_added
  simp only [semanticCount69] at prefix_added
  have tails_added := stopped_tail_counts69 H bs d ready why accepted_added stopped_added
  have factor_added := honest_prefix_factor36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum
  let p := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum)
  let a := fun p : List (Bytes × State) × AspisRR.Repaired.JointCall PVSim.Round23.Provenance.SRun =>
    eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad b.encodeC2 b.maskSum p)
  let o := fun p : List (Bytes × State) × AspisRR.Repaired.JointCall PVSim.Round23.Provenance.SRun =>
    eval H (afterPrefix6 b.arith5 d s.publicInput s.helper pad b.encodeC2 b.maskSum (p.1 ++ (a p).1,(a p).2))
  let f := fun p : List (Bytes × State) × AspisRR.Repaired.JointCall PVSim.Round23.Provenance.SRun =>
    ((a p).1.length,(o p).1.length)
  have tail1_added : (a p).1 = [] := tails_added.1
  have tail2_added : (o p).1 = [] := tails_added.2
  have actual_tail_counts_added : f p = (0,0) := by
    change ((a p).1.length,(o p).1.length) = _
    rw [tail1_added,tail2_added]
    rfl
  have transported_added := (congrArg f factor_added).symm.trans actual_tail_counts_added
  have left_tail_added := congrArg Prod.fst transported_added
  have right_tail_added := congrArg Prod.snd transported_added
  change (afterArithmeticResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 r).1.length = 0 at left_tail_added
  change (afterOpeningResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r).1.length = 0 at right_tail_added
  change ((afterPrefixResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r).1.length,
    (afterArithmeticResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 r).1.length,
    (afterOpeningResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r).1.length) = _
  rw [left_tail_added,right_tail_added]
  apply Prod.ext
  · change _ = PModel.offset 18 (18+1)+7
    omega
  · rfl

#print axioms native_stopped_counts69
end PTOP.AspisPrivacyCertificate62
