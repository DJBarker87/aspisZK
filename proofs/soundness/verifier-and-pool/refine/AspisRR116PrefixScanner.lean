import AspisRR116Inclusion
import AspisRR116CachedScanner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round116
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Actual prior inventory computed solely from completed-call data. -/
def prefixOpened (f : Round105.Prefix) (s : Round105.Selection) : Finset (Fin 262144) :=
  Round70.pullback s.kind.val
    (((f.past.flatMap fun v => Round58.visibleLeaves v.1 v.2.1 v.2.2).filter
      (fun l => l.instanceId = s.owner.2.1)).toFinset.image Leaf.position)

theorem prefixOpened_cut (f : Round72.QueryCut) (s : Round105.Selection) :
    prefixOpened (Round105.prefixOfCut f) s = Round73.opened f (s.owner.2.1,s.kind.val) := by
  simp only [prefixOpened,Round105.prefixOfCut,Round73.opened,Round69.openedPositions,
    List.take_length,List.flatMap_map,Round57.invocationData]

/-- Every selected eligible prefix has a framed non-advance absorb already
cached. No not-squeeze premise, source refinement, or independence is assumed. -/
theorem selected_prefix_kernel {O : Type} (iv : State) (Q : Nat)
    (f : Round105.Prefix) (s : Round105.Selection)
    (eligible : Round110.Eligible' f s)
    (t : Table Bytes State) (cached : ∀ av ∈ f.log, t av.1 = some av.2)
    (p : Program Bytes State O) :
    lazyMean p t (fun r => if EarliestEligible f s ∧ Round115.OriginGate f.origin ∧
      Round102.ChainScannerEvent iv Q f.log t (Round113.selectedAbsorb f s)
        (Round102.RawScannerInside (prefixOpened f s)) r then (1 : ℚ) else 0) ≤
      (if EarliestEligible f s ∧ Round115.OriginGate f.origin then (1 : ℚ) else 0) *
        ((prefixOpened f s).card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) := by
  by_cases gate : EarliestEligible f s ∧ Round115.OriginGate f.origin
  · have same : ∀ r : View Bytes State O, (EarliestEligible f s ∧ Round115.OriginGate f.origin ∧
        Round102.ChainScannerEvent iv Q f.log t (Round113.selectedAbsorb f s)
          (Round102.RawScannerInside (prefixOpened f s)) r) ↔
        Round102.ChainScannerEvent iv Q f.log t (Round113.selectedAbsorb f s)
          (Round102.RawScannerInside (prefixOpened f s)) r := by
      intro r; exact ⟨fun h => h.2.2,fun h => ⟨gate.1,gate.2,h⟩⟩
    simp only [same,if_pos gate,one_mul]
    obtain ⟨x,k,states,frame,na,start,steps,address⟩ := Round113.selectedAbsorb_spec f s eligible
    exact CachedScanner.cached_absorb_coverage iv Q x _ k frame na f.log t cached
      ⟨states 0,cached _ start⟩ p (prefixOpened f s)
  · have never : ∀ r : View Bytes State O, ¬ (EarliestEligible f s ∧ Round115.OriginGate f.origin ∧
        Round102.ChainScannerEvent iv Q f.log t (Round113.selectedAbsorb f s)
          (Round102.RawScannerInside (prefixOpened f s)) r) := fun r h => gate ⟨h.1,h.2.1⟩
    simp only [if_neg gate,zero_mul,zero_div,if_neg (never _)]
    exact le_of_eq (FS.lazyMean_const p t 0)

/-- Exact stopped-index observer. At j it computes the prefix selection,
then evaluates the unchanged full scanner event on the real suffix log. -/
def scanAt {O : Type} (iv : State) (Q : Nat) : Nat → Trace SRun O →
    List (Bytes × State) → Round96.Past → Program Bytes State Bool
  | _, .done _, _, _ => .done false
  | 0, T@(.ask origin a _), log, past =>
      let f : Round105.Prefix := ⟨origin,a,log,past⟩
      match Round110.selector f with
      | none => .done false
      | some s => bind (Round104.materialize T) (fun z => .done (decide
          (EarliestEligible f s ∧ Round115.OriginGate origin ∧
           Round102.ChainScannerEvent iv Q log (Round113.prefixTable log)
             (Round113.selectedAbsorb f s) (Round102.RawScannerInside (prefixOpened f s))
             (z.1,()))))
  | j+1, .ask _ a next, log, past =>
      .ask a (fun v => scanAt iv Q j (next v) (log ++ [(a,v)]) past)
  | j, .visit x h call next, log, past =>
      scanAt iv Q j next log (past ++ [(x,h,call)])

/-- Prefix weight: the sharp inventory kernel is retained under the prefix
mass, with no post-query conditioning and no independent-union hypothesis. -/
def weight (f : Round105.Prefix) : ℚ :=
  match Round110.selector f with
  | none => 0
  | some s => if EarliestEligible f s ∧ Round115.OriginGate f.origin then
      ((prefixOpened f s).card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) else 0

def weightAt {O : Type} (j : Nat) (T : Trace SRun O)
    (log : List (Bytes × State)) (past : Round96.Past) : Program Bytes State ℚ :=
  bind (Round105.prefixProgram j T log past)
    (fun f => .done (match f with | none => 0 | some f => weight f))

#print axioms prefixOpened_cut
#print axioms selected_prefix_kernel
end AspisRR.Round116
end
