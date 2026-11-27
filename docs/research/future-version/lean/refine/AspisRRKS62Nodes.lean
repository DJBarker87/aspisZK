import AspisRRKS61Cut

/-! Node-address-parametric recorded tables for cut recovery. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS62
open AspisR1 AspisR1.BinMerkle32Path AspisV8R19.DuplexFrames

/-- Decode an address by selecting its preimage, when one exists. -/
def parseNode (node : Children → Bytes) (input : Bytes) : Option Children :=
  if h : ∃ c, node c = input then some (Classical.choose h) else none

theorem parseNode_sound (node : Children → Bytes) (input : Bytes) (c : Children)
    (h : parseNode node input = some c) : node c = input := by
  unfold parseNode at h
  split at h
  next hex =>
    have eq : Classical.choose hex = c := Option.some.inj h
    rw [← eq]
    exact Classical.choose_spec hex
  next => contradiction

theorem parseNode_node (node : Children → Bytes) (inj : Function.Injective node)
    (c : Children) : parseNode node (node c) = some c := by
  unfold parseNode
  split
  next hex =>
    congr 1
    exact inj (Classical.choose_spec hex)
  next h => exact False.elim (h ⟨c, rfl⟩)

def nodes (node : Children → Bytes) (log : BinMerkleRecordedLog.Log) : BinMerkleTable.Nodes :=
  log.filterMap (fun entry => (parseNode node entry.1).map (fun c => (c, entry.2)))

theorem mem_nodes {node : Children → Bytes} {log : BinMerkleRecordedLog.Log}
    {c : Children} {d : Digest} :
    (c,d) ∈ nodes node log ↔ ∃ input, (input,d) ∈ log ∧ parseNode node input = some c := by
  simp only [nodes, List.mem_filterMap]
  constructor
  · rintro ⟨⟨input, output⟩, hin, h⟩
    cases hp : parseNode node input with
    | none => simp [hp] at h
    | some cs =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨input, hin, hp⟩
  · rintro ⟨input, hin, hp⟩
    exact ⟨(input,d), hin, by simp [hp]⟩

theorem node_present (node : Children → Bytes) (inj : Function.Injective node)
    {log : BinMerkleRecordedLog.Log} {c : Children} {d : Digest}
    (h : (node c,d) ∈ log) :
    ∃ cs, BinMerkleTable.lookup (nodes node log) d = some cs := by
  apply BinMerkleTable.lookup_exists
  exact mem_nodes.mpr ⟨node c, h, parseNode_node node inj c⟩

theorem parseNode_old (input : Bytes) :
    parseNode nodeInput input = BinMerkleNodeCodec.parse input := by
  cases h : BinMerkleNodeCodec.parse input with
  | none =>
    cases hp : parseNode nodeInput input with
    | none => rfl
    | some c =>
      have hc := parseNode_sound nodeInput input c hp
      have hn := BinMerkleNodeCodec.parse_nodeInput c
      rw [hc, h] at hn
      cases hn
  | some c =>
    have hc := BinMerkleNodeCodec.parse_sound h
    rw [← hc, parseNode_node nodeInput BinMerkle32Path.nodeInput_injective]

theorem nodes_old (log : BinMerkleRecordedLog.Log) :
    nodes nodeInput log = BinMerkleRecordedLog.nodes log := by
  unfold nodes BinMerkleRecordedLog.nodes
  simp only [parseNode_old]

theorem nodeC_present {log : BinMerkleRecordedLog.Log} {c : Children} {d : Digest}
    (h : (AspisRR.RoundKS23.node c,d) ∈ log) :
    ∃ cs, BinMerkleTable.lookup (nodes AspisRR.RoundKS23.node log) d = some cs :=
  node_present _ AspisRR.RoundKS23.node_injective h

#print axioms parseNode_sound
#print axioms parseNode_node
#print axioms mem_nodes
#print axioms node_present
#print axioms parseNode_old
#print axioms nodes_old
#print axioms nodeC_present
end AspisRR.RoundKS62
end
