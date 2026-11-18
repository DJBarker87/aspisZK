import AspisRR104TracePrefixLaw

/-! Prefix data and a total root/owner selector. No current answer,
Invocation.after suffix, residual program or terminal proof is an input.
The selector below does not yet test freshness of *all* coordinates of a
chain, and its nonempty output is not a campaign coverage theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round105
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Data available strictly before the current answer. -/
structure Prefix where
  origin : VisitTrace.Origin
  address : Bytes
  log : List (Bytes × State)
  past : Round96.Past

/-- Strip both the current answer and every invocation's future suffix. -/
def prefixOfCut (f : Round72.QueryCut) : Prefix :=
  ⟨f.origin,f.address,f.beforeLog,f.beforeCalls.map Round57.invocationData⟩

/-- This interpreter actually stops before query i, counting cache hits too.
Visits append only completed-call data, without evaluating their suffix. -/
def prefixProgram {O : Type} : Nat → Trace SRun O →
    List (Bytes × State) → Round96.Past → Program Bytes State (Option Prefix)
  | _, .done _, _, _ => .done none
  | 0, .ask origin a _, log, past => .done (some ⟨origin,a,log,past⟩)
  | i+1, .ask _ a next, log, past =>
      .ask a (fun v => prefixProgram i (next v) (log ++ [(a,v)]) past)
  | i, .visit x h call next, log, past =>
      prefixProgram i next log (past ++ [(x,h,call)])

/-- Exact agreement with the original chronological cut at deterministic i.
The proof evaluates no query after i and never inspects the answer at i. -/
theorem prefixProgram_eval {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (i : Nat) (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    (eval H (prefixProgram i T log (calls.map Round57.invocationData))).2 =
      ((Round72.cuts H T log calls)[i]?).map prefixOfCut := by
  induction T generalizing i log calls with
  | done o => simp only [prefixProgram,eval,Round72.cuts,List.getElem?_nil,Option.map_none]
  | ask origin a next ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih (H a) i (log ++ [(a,H a)]) calls
  | visit x h call next ih =>
      have nextEq := ih i log (calls ++ [⟨x,h,call,(run H next).1⟩])
      rw [List.map_append] at nextEq
      exact nextEq

/-- Only data, with no eligibility or coverage proof field. -/
structure Selection where
  block : Fin 8
  kind : Fin 3
  root : State
  owner : Round96.Selection

/-- Prefix root/owner eligibility. Current-input freshness is explicit.
All-eight-coordinate freshness and chain uniqueness are still separate work. -/
def Eligible (f : Prefix) (s : Selection) : Prop :=
  (∀ value, (f.address,value) ∉ f.log) ∧
  Round103.decodeRootAt f.log f.address s.block.val s.kind.val = some s.root ∧
  Round96.selectOwner f.past s.root = some s.owner

def selector (f : Prefix) : Option Selection :=
  if h : ∃ s, Eligible f s then some (Classical.choose h) else none

theorem selector_spec (f : Prefix) (s : Selection)
    (selected : selector f = some s) : Eligible f s := by
  unfold selector at selected
  split at selected
  · rename_i existsSelection
    have eq := Option.some.inj selected
    rw [← eq]
    exact Classical.choose_spec existsSelection
  · contradiction

theorem selector_exists (f : Prefix) (eligible : ∃ s, Eligible f s) :
    ∃ s, selector f = some s ∧ Eligible f s := by
  exact ⟨Classical.choose eligible,by simp only [selector,dif_pos eligible],
    Classical.choose_spec eligible⟩

/-- Keep the block/kind branch explicit instead of choosing among branches.
This is useful for auditing exactly what the earliest-cut witness supplies. -/
def selectorFor (f : Prefix) (block : Fin 8) (kind : Nat) :
    Option (State × Round96.Selection) :=
  if ∀ value, (f.address,value) ∉ f.log then do
    let root ← Round103.decodeRootAt f.log f.address block.val kind
    let owner ← Round96.selectOwner f.past root
    pure (root,owner)
  else none

theorem selectorFor_of_eligible (f : Prefix) (s : Selection) (h : Eligible f s) :
    selectorFor f s.block s.kind.val = some (s.root,s.owner) := by
  rw [selectorFor,if_pos h.1]
  change (Round103.decodeRootAt f.log f.address s.block.val s.kind.val).bind _ = _
  rw [h.2.1]
  change (Round96.selectOwner f.past s.root).bind _ = _
  rw [h.2.2]
  rfl

/-- A deterministic-index selection program. No completed run is supplied
as a value to the selector; the only reads executed are before i. -/
def selectProgram {O : Type} (i : Nat) (T : Trace SRun O) :
    Program Bytes State (Option Selection) :=
  bind (prefixProgram i T [] []) (fun f => .done (f.bind selector))

theorem selectProgram_eval {O : Type} (H : Bytes → State) (T : Trace SRun O) (i : Nat) :
    (eval H (selectProgram i T)).2 =
      (((Round72.cuts H T [] [])[i]?).map prefixOfCut).bind selector := by
  simp only [selectProgram,eval_bind,eval]
  rw [show (eval H (prefixProgram i T [] [])).2 =
    ((Round72.cuts H T [] [])[i]?).map prefixOfCut from prefixProgram_eval H T i [] []]

#print axioms prefixProgram_eval
#print axioms selector_spec
#print axioms selector_exists
#print axioms selectorFor_of_eligible
#print axioms selectProgram_eval
end AspisRR.Round105
end
