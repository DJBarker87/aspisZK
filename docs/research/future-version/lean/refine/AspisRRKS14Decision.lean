import AspisRRKS14Model
import AspisRRKS2Campaign

/-! Parameterized decision and shared-oracle campaign; no campaign bound is claimed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS14
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OracleDecisionMultiTree AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisRR.RoundKS2 AspisR33 AspisFuture.StageD
open AspisR1.OraclePortStoredDecisionDraftC4
open AspisR1.OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

abbrev Node := (Fin 2 → State) → Bytes

def inPlace (node : Node) (n : Nat) (root : State) (live : Live) (nodes : Bytes) :
    Program Bytes State Bool :=
  if wellFormedB n (live.map Prod.fst) ∧ nodes.length % 32 = 0 then
    bind (levels node 18 live nodes) fun out => .done (match out with
      | some ([(i,d)],remaining) => decide (i = 0 ∧ d = root ∧ remaining = [])
      | _ => false)
  else .done false

def tail (node : Node) (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live) :
    Program Bytes State Bool :=
  let is := live.map Prod.fst
  if wellFormedB n is then
    let count := nodeCount 18 is
    let nodes := slice p.wire start (32*cap)
    if count ≤ cap ∧ nodes.length = 32*cap ∧
        nodes.drop (32*count) = List.replicate (32*(cap-count)) 0 then
      inPlace node n (committedRoot p kind) live (nodes.take (32*count))
    else .done false
  else .done false

def merged (node : Node) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    Program Bytes State Bool :=
  bind (hashLeaves p q kind (sortedAll q kind) []) fun out =>
    match out with
    | none => .done false
    | some live => tail node 22 (mergedCapacity kind) (mergedStart kind) p kind live

def mergedAll (node : Node) (p : Parsed) (q : Fin 22 → Fin 262144) : Program Bytes State Bool :=
  OraclePortShortCircuit.short ([0,1,2].map (merged node p q))

theorem inPlace_old (n : Nat) (root : State) (live : Live) (nodes : Bytes) :
    inPlace oldNode n root live nodes = verifyInPlaceB n root live nodes := by
  simp only [inPlace, verifyInPlaceB, levels_old]
  rfl

theorem tail_old (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live) :
    tail oldNode n cap start p kind live = tailB n cap start p kind live := by
  simp only [tail, tailB, inPlace_old]

theorem merged_old (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    merged oldNode p q kind = verifyMerged p q kind := by
  simp only [merged, verifyMerged, slotB, tail_old]
  rfl

theorem mergedAll_old (p : Parsed) (q : Fin 22 → Fin 262144) :
    mergedAll oldNode p q = verifyMergedAll p q := by
  simp only [mergedAll, verifyMergedAll, mergedPrograms, List.map_cons, List.map_nil, merged_old]

def decision (node : Node) : OraclePortStoredExperimentC4.Decision := fun stored tr _ =>
  if OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 then
    match parseReachedS stored tr, queries (take33 tr) with
    | some p, some q =>
        bind (mergedAll node p q) fun ok => .done (ok && arithmeticSR33 p q tr)
    | _, _ => .done false
  else .done false

theorem decision_old : decision oldNode = dV_aspisR33 := by
  funext stored tr m
  simp only [decision, dV_aspisR33, mergedAll_old]
  rfl

def campaign (node : Node) (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) : ℚ :=
  campaignWin D (decision node) A k

theorem campaign_old (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) :
    campaign oldNode D A k = campaignWin D dV_aspisR33 A k := by
  simp only [campaign, decision_old]

def separatedNode : Node := fun c => AspisRR.RoundKS9.nodeC 0xFF (c 0) (c 1)

#print axioms decision_old
#print axioms campaign_old
#print axioms inPlace_old
#print axioms tail_old
#print axioms merged_old
#print axioms mergedAll_old
end AspisRR.RoundKS14
end
