import extract6.Transfer
import extract6.Withdrawal
import extract6.AnyScan
import extract6.Views

noncomputable section
namespace V2Model.Extract6
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2Model.B3 V2.Campaign V2.Cost3
open V2Model.B3Replay V2Model.B3Replay.Joint3Wired
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def logAt : Fin 2 → Exchange.Trace
  | ⟨0,_⟩ => Extract6.Transfer.log
  | ⟨1,_⟩ => Extract6.Withdrawal.log

def rootAt : Fin 2 → Digest
  | ⟨0,_⟩ => tRoot1
  | ⟨1,_⟩ => wRoot1

def entry (z : Exchange.Trace) (i : Fin 2) :=
  let a := offers i
  let hv := (Payment.validated _ _).mpr ⟨(replay_accepts_both i).1,rfl⟩
  (run z a scan).map (entryOf a hv)

def result (z : Exchange.Trace) (i : Fin 2) : Prop :=
  acceptsB3 2517 tr (offers i) ∧
  slice (offers i).proof 16 32 = octets (rootAt i) ∧
  validPaths (indexByteTraceM z).val (offers i) (rootAt i) ∧
  entry z i = some (proverEntry i) ∧ Spend (proverEntry i).pub (proverEntry i).wit

theorem authenticated (i : Fin 2) (z : Exchange.Trace) (h : agrees (logAt i) z (offers i)) :
    result z i := by
  refine ⟨replay_accepts_both i,?_,?_⟩
  · fin_cases i
    · exact tRoot1_slice
    · exact wRoot1_slice
  fin_cases i
  · obtain ⟨paths,hit⟩ := extend _ _ _ _ _ tVerified h
    refine ⟨paths,?_,B3Replay.Transfer.spend⟩
    change entry z 0 = _
    rw [entry,hit,Option.map_some]
    exact congrArg (fun w => some (SpendEntryB3.mk B3Replay.Transfer.pub w)) B3Replay.Transfer.recovered
  · obtain ⟨paths,hit⟩ := extend _ _ _ _ _ wVerified h
    refine ⟨paths,?_,B3Replay.Withdrawal.spend⟩
    change entry z 1 = _
    rw [entry,hit,Option.map_some]
    exact congrArg (fun w => some (SpendEntryB3.mk B3Replay.Withdrawal.pub w)) B3Replay.Withdrawal.recovered

theorem payments (i : Fin 2) : result (logAt i) i := by
  apply authenticated
  exact fun _ hr => ⟨hr,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

/-- The same single indexed log can supply both offers. This is the fixed
batch used by Hist.batch, including the original scan order. -/
theorem onBatch (z : Exchange.Trace) (i : Fin 2)
    (h : agrees (logAt i) z (offers i)) (code : encoded z (offers i)) :
    (Pin3.runBatch z offers).val i = replayRows (Q := 2517) ⟨z,[]⟩ (offers i) ∧
    ((Pin3.runBatch z offers).val i).map
      (entryOf (offers i) ((Payment.validated _ _).mpr ⟨(replay_accepts_both i).1,rfl⟩)) =
        some (proverEntry i) ∧ Spend (proverEntry i).pub (proverEntry i).wit := by
  have fixed : (Pin3.runBatch z offers).val i = replayRows (Q := 2517) ⟨z,[]⟩ (offers i) := by
    rw [empty_commits,Pin3.runBatch,V2.Cost.CostM.bind_val,V2.Cost.CostM.tabM_val]
    rfl
  have sameRows : replayRows (Q := 2517) ⟨z,[]⟩ (offers i) = run z (offers i) scan := by
    fin_cases i
    · have checked := extendCheck _ _ _ _ _ tVerified h
      exact (batch_eq _ _ _ _ checked code).trans (check_sound _ _ _ _ checked).2.symm
    · have checked := extendCheck _ _ _ _ _ wVerified h
      exact (batch_eq _ _ _ _ checked code).trans (check_sound _ _ _ _ checked).2.symm
  refine ⟨fixed,?_⟩
  rw [fixed,sameRows]
  exact (authenticated i z h).2.2.2

#print axioms onBatch
#print axioms authenticated
#print axioms payments
end V2Model.Extract6
