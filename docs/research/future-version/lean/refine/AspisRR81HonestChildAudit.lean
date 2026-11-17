import AspisRR80DescentAudit
import AspisRR77ActualCalls

/-! Honest-child audit on the actual invoke constructor. Call locality does
not turn an ordinary opening into an instance-owning structured save. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round81
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

/-- No save, query-frame, or completion marker is fabricated. -/
def openingRun (l : Leaf) : SRun := ⟨[],[.ordinary (.opening l)],none⟩

def openingCode (l : Leaf) :
    Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .ask l.address fun answer =>
    .done (Round47.replay x h (openingRun { l with label := answer }))

/-- All four retained honest-code clauses permit an ordinary opening without
any structured save. Quantifies over every history, including cache hits. -/
theorem opening_honest (l : Leaf) : Round77.HonestCodeWellFormed4 (openingCode l) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    constructor
    · intro before after t q v p c o eq
      have mem : SEvent.commit t q v p c o ∈
          (eval (complete h.table H) (openingCode l seed x h)).2.privateRun.events := by
        rw [eq]; simp
      simp [openingCode,eval,Round47.replay,openingRun] at mem
    · refine ⟨?_,?_,?_⟩
      · intro t q saved
        simp [Round49.Saved,openingCode,eval,Round47.replay,openingRun] at saved
      · intro j id t level index le re a b v p c o hit
        cases j <;> simp [openingCode,eval,Round47.replay,openingRun,SRun.eventAt] at hit
      · intro done id t n rootEvent root hit
        cases done <;> simp [openingCode,eval,Round47.replay,openingRun,SRun.eventAt] at hit
  · intro seed x h H
    dsimp only
    intro root mem
    simp [openingCode,eval,Round47.drawn,Round47.eraseCall,Round47.replay,
      PVSim.Round23.drawn,drawData,receivedRoots,openingRun,SRun.erase,SEvent.erase] at mem
  · intro seed x h H q
    simp [openingCode,eval,Round47.replay,openingRun]
  · intro seed x h H i s v hit
    cases i with
    | zero =>
      have eq : Fixed.challengeInput s = l.address :=
        (congrArg Prod.fst (Option.some.inj hit)).symm
      exact False.elim (leaf_rejects_challenge l ⟨s,eq.symm⟩)
    | succ i => simp [openingCode,eval] at hit

/-- The simulator read is inside invoke and the completed call is genuine,
but its roots and structured-save inventory are both empty. This refutes the
local promotion from honest origin to an owning instance, not ReusedAccept. -/
theorem honest_read_without_owner (H : Bytes → State) (x : Public) (l : Leaf) :
    let T := invoke (openingCode l ()) x Provenance.empty.history
      (fun _ _ => Trace.done ())
    let z := VisitTrace.run H T
    z.1 = [(l.address,H l.address)] ∧ z.2.2.1 = [.simulator] ∧
    ∃ v, z.2.2.2 = [v] ∧
      (Round47.drawn v.publicInput v.history v.call).roots = [] ∧
      (∀ t q, ¬ Round49.Saved v.call.privateRun t q) ∧
      (∀ root, ¬ Round54.BuiltRoot v.call.privateRun root) := by
  intro T z
  let v : Invocation SRun := ⟨x,Provenance.empty.history,
    Round47.replay x Provenance.empty.history (openingRun { l with label := H l.address }),[]⟩
  refine ⟨rfl,rfl,v,rfl,?_,?_,?_⟩
  · rfl
  · intro t q
    simp [v,Round47.replay,openingRun,Round49.Saved]
  · rintro root ⟨done,id,t,height,rootEvent,hit⟩
    cases done <;> simp [v,Round47.replay,openingRun,SRun.eventAt] at hit

#print axioms opening_honest
#print axioms honest_read_without_owner
end AspisRR.Round81
end
