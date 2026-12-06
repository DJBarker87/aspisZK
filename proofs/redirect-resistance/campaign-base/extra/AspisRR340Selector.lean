import AspisRR339Closure
import AspisRR339Item29
import AspisRR116CachedScanner
import AspisRR117Sum

/-! A node-parametric stopped selector. Its only input is the strict prefix.
The owner is an index in data-only completed calls; Invocation.after is absent.
FIXTURE SCOPE: the concrete lane uses the fixed EMPTY transcript input. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round340
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round320 AspisRR.Round325
attribute [local instance] Classical.propDecidable

structure Selection where
  block : Fin 8
  kind : Fin 3
  root : State
  owner : Nat
  id : CommitmentId
  tree : Tree
  absorb : Bytes

def dataInvocation (v : Public × History × JointCall SRun) : Invocation SRun :=
  ⟨v.1,v.2.1,v.2.2,[]⟩

def inventory (f : Round105.Prefix) (s : Selection) : Finset (Fin 262144) :=
  match f.past[s.owner]? with
  | none => ∅
  | some v => Round70.pullback s.kind.val (Round328.openingInventory (dataInvocation v) s.id)

/-- Only logged producers are tested; states beyond the selected block are unused. -/
def OpeningChain (f : Round105.Prefix) (s : Selection) : Prop :=
  ∃ (x : Public) (states : Nat → State), Round84.Frame x .opening s.absorb ∧
    (s.absorb,states 0) ∈ f.log ∧
    (∀ j, j < s.block.val → (Fixed.advanceInput (states j),states (j+1)) ∈ f.log) ∧
    f.address = Fixed.challengeInput (states s.block.val)

def Eligible (node : NodeAddress) (f : Round105.Prefix) (s : Selection) : Prop :=
  (∀ value, (f.address,value) ∉ f.log) ∧
  Round103.decodeRootAt f.log f.address s.block.val s.kind.val = some s.root ∧
  (∃ v, f.past[s.owner]? = some v ∧
    s.root ∈ (Round321.drawn node v.1 v.2.1 v.2.2).roots ∧
    Semantics.Instance (dataInvocation v) s.id s.tree s.root) ∧
  OpeningChain f s ∧ (inventory f s).card ≤ 264

def selector (node : NodeAddress) (f : Round105.Prefix) : Option Selection :=
  if h : ∃ s, Eligible node f s then some (Classical.choose h) else none

theorem selector_spec (node : NodeAddress) (f : Round105.Prefix) (s : Selection)
    (selected : selector node f = some s) : Eligible node f s := by
  unfold selector at selected
  split at selected
  · rename_i h
    rw [← Option.some.inj selected]
    exact Classical.choose_spec h
  · contradiction

theorem selector_exists (node : NodeAddress) (f : Round105.Prefix)
    (h : ∃ s, Eligible node f s) : ∃ s, selector node f = some s ∧ Eligible node f s :=
  ⟨Classical.choose h,by simp only [selector,dif_pos h],Classical.choose_spec h⟩

def selectProgram {O : Type} (node : NodeAddress) (j : Nat) (T : Trace SRun O) :
    Program Bytes State (Option Selection) :=
  bind (Round105.prefixProgram j T [] []) (fun f => .done (f.bind (selector node)))

theorem selectProgram_eval {O : Type} (node : NodeAddress) (H : Bytes → State)
    (T : Trace SRun O) (j : Nat) :
    (eval H (selectProgram node j T)).2 =
      (((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut).bind (selector node) := by
  simp only [selectProgram,eval_bind,eval]
  rw [show (eval H (Round105.prefixProgram j T [] [])).2 =
    ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut from
      Round105.prefixProgram_eval H T j [] []]

/-- The actual lazy continuation kernel; no entropy or conditional-law premise. -/
theorem selected_prefix_kernel {O : Type} (node : NodeAddress) (iv : State) (Q : Nat)
    (f : Round105.Prefix) (s : Selection) (eligible : Eligible node f s)
    (t : Table Bytes State) (cached : ∀ av ∈ f.log, t av.1 = some av.2)
    (p : Program Bytes State O) :
    lazyMean p t (fun r => if Round116.CachedScanner.ChainScannerEvent iv Q f.log t s.absorb
      (Round102.RawScannerInside (inventory f s)) r then (1:ℚ) else 0) ≤
        (Nat.choose 264 22 : ℚ) / Nat.choose 262144 22 := by
  obtain ⟨x,states,frame,start,_,_⟩ := eligible.2.2.2.1
  refine le_trans (Round116.CachedScanner.cached_absorb_coverage iv Q x s.absorb .opening
    frame (by intro h; cases h) f.log t cached ⟨states 0,cached _ start⟩ p (inventory f s)) ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose 22 eligible.2.2.2.2

#print axioms selector_spec
#print axioms selector_exists
#print axioms selectProgram_eval
#print axioms selected_prefix_kernel
end AspisRR.Round340
end
