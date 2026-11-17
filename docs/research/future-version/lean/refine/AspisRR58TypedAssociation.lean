import AspisRR58HistoricalInformation

/-! Typed association retains the historical Tree annotation separately from
the authenticated byte tag. Their disagreement is an explicit semantic event,
not an assumed impossibility or an alias/collision probability charge. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round58
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57
open AspisR1 OraclePortCompactDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable

/-- A private historical save, at an actual owning commit, retaining kind.
No public visibility, hash validity or first-definer assertion is hidden here. -/
def HistoricalSave (es : List Cell) (cut : Nat) (t : Tree) (l : Leaf) : Prop :=
  ∃ m x h c j fallback pole commit origin,
    m < cut ∧ es[m]? = some (.call x h c) ∧
    c.privateRun.eventAt j = some (.commit t l fallback pole commit origin)

/-- The typed part of the exact public union. The full information union is
kept separately: an unassociated observer leaf is never silently dropped. -/
def historicalInformation (es : List Cell) (cut : Nat) (id : CommitmentId)
    (t : Tree) (root : State) : Finset Leaf :=
  (information es cut id root).filter (HistoricalSave es cut t)

theorem historical_exact (es : List Cell) (cut : Nat) (id : CommitmentId)
    (t : Tree) (root : State) (l : Leaf) :
    l ∈ historicalInformation es cut id t root ↔
      l ∈ information es cut id root ∧ HistoricalSave es cut t l := by
  simp only [historicalInformation,Finset.mem_filter]

/-- An authenticated commit's visibility is EXACTLY membership of the full
public union; the historical kind is supplied by its actual typed event. -/
theorem commit_information (es : List Cell) (cut m : Nat) (x : Public)
    (h : History) (c : JointCall SRun) (id : CommitmentId) (t : Tree) (root : State)
    (j : Nat) (l : Leaf) (fallback : State) (pole commit : Bool)
    (origin : State × List Bytes) (prior : m < cut)
    (atCall : es[m]? = some (.call x h c))
    (atEvent : c.privateRun.eventAt j = some (.commit t l fallback pole commit origin)) :
    (l ∈ historicalInformation es cut id t root ↔ l ∈ information es cut id root) := by
  rw [historical_exact]
  exact and_iff_left ⟨m,x,h,c,j,fallback,pole,commit,origin,prior,atCall,atEvent⟩

/-- Full observer inventory is split, without imposing a new code contract.
Unassociated leaves remain explicit; later obligations may not assume them away. -/
def Unassociated (es : List Cell) (cut : Nat) (id : CommitmentId) (root : State) : Prop :=
  ∃ l ∈ information es cut id root, ∀ t, ¬ HistoricalSave es cut t l

theorem information_association (es : List Cell) (cut : Nat) (id : CommitmentId)
    (root : State) (l : Leaf) (mem : l ∈ information es cut id root) :
    (∃ t, l ∈ historicalInformation es cut id t root) ∨ Unassociated es cut id root := by
  by_cases saved : ∃ t, HistoricalSave es cut t l
  · obtain ⟨t,hit⟩ := saved
    exact Or.inl ⟨t,(historical_exact es cut id t root l).mpr ⟨mem,hit⟩⟩
  · exact Or.inr ⟨l,mem,fun t hit => saved ⟨t,hit⟩⟩

def slotTree (kind : Nat) : Tree := if kind = 0 then .C1 else if kind = 1 then .C2 else .folded

def treeTag : Tree → Fin 256
  | .C1 => tag 0 | .C2 => tag 1 | .folded => tag 2

theorem slot_tag (kind : Nat) (bound : kind < 3) : treeTag (slotTree kind) = tag kind := by
  interval_cases kind <;> rfl

/-- Byte-level equality does authenticate the literal tag field. It does NOT
identify the historical instance or structured Tree annotation. -/
theorem address_tag (l : Leaf) (tag : Fin 256) (payload salt : Bytes)
    (same : l.address = BinMerkle32Leaf.leafInput tag payload salt) : l.tag = tag := by
  have header := congrArg (fun a : Bytes => a[1]?) same
  simpa [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput] using header

/-- Actual typed historical/accepted-kind difference at this cut. This event
has a real owning commit and authenticated tag; no root-only inference. -/
def KindDifference (es : List Cell) (cut : Nat) (id : CommitmentId)
    (t : Tree) (root : State) (kind : Nat) : Prop :=
  t ≠ slotTree kind ∧ ∃ l, l.instanceId = id ∧ l.root = root ∧
    l.tag = tag kind ∧ HistoricalSave es cut t l

/-- A correctly associated kind has its byte tag; otherwise the exact typed
historical difference is exposed in the semantic event. No new hypothesis. -/
theorem kind_association (es : List Cell) (cut : Nat) (id : CommitmentId)
    (t : Tree) (root : State) (kind : Nat) (bound : kind < 3) (l : Leaf)
    (instanceEq : l.instanceId = id) (rootEq : l.root = root)
    (tagEq : l.tag = tag kind) (saved : HistoricalSave es cut t l) :
    (t = slotTree kind ∧ l.tag = treeTag t) ∨ KindDifference es cut id t root kind := by
  by_cases eq : t = slotTree kind
  · exact Or.inl ⟨eq,by rw [eq,slot_tag kind bound]; exact tagEq⟩
  · exact Or.inr ⟨eq,l,instanceEq,rootEq,tagEq,saved⟩

/-- Complete build leaves inherit their exact historical kind and instance;
being in a valid private build still does not establish public membership. -/
theorem build_information (es : List Cell) (cut m : Nat) (x : Public)
    (h : History) (c : JointCall SRun) (id : CommitmentId) (t : Tree) (root : State)
    {height : Nat} (b : Round50.TreeBuild height) (i : Nat)
    (prior : m < cut) (atCall : es[m]? = some (.call x h c))
    (valid : b.valid x h c.privateRun id t root i) :
    (∀ j l, (j,l) ∈ b.leaves → l.instanceId = id ∧ l.root = root ∧
      HistoricalSave es cut t l ∧
      (l ∈ historicalInformation es cut id t root ↔ l ∈ information es cut id root)) ∧
    (∀ q ∈ b.nodes m id t i, q.call = m ∧ q.instanceId = id ∧ q.tree = t) := by
  constructor
  · intro j l member
    obtain ⟨hi,hr,fallback,pole,commit,origin,event,_⟩ :=
      Round50.covered_leaf_receipt x h c.privateRun id t root b i j l valid member
    exact ⟨hi,hr,⟨m,x,h,c,j,fallback,pole,commit,origin,prior,atCall,event⟩,
      commit_information es cut m x h c id t root j l fallback pole commit origin prior atCall event⟩
  · intro q member
    exact Round55.nodes_metadata b m id t i q member

#print axioms historical_exact
#print axioms commit_information
#print axioms information_association
#print axioms slot_tag
#print axioms address_tag
#print axioms kind_association
#print axioms build_information
end AspisRR.Round58
end
