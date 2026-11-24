import AspisRRKS23Auth
import BinMerkleRecordedLog

/-! Address-parameterised path operations and recorded-node selection. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS59
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog

abbrev Node := Children → List BinMerkle32Path.Byte

def fold (node : Node) (hash : List BinMerkle32Path.Byte → Digest) :
    {slots : List (Fin 2)} → Path slots → Digest → Digest
  | _, .nil, current => current
  | slot :: _, .cons siblings tail, current =>
      fold node hash tail (hash (node (fillChild slot siblings current)))

def trace (node : Node) (hash : List BinMerkle32Path.Byte → Digest) :
    {slots : List (Fin 2)} → Path slots → Digest → List (List BinMerkle32Path.Byte)
  | _, .nil, _ => []
  | slot :: _, .cons siblings tail, current =>
      let input := node (fillChild slot siblings current)
      input :: trace node hash tail (hash input)

theorem fold_old (hash : List BinMerkle32Path.Byte → Digest) {slots : List (Fin 2)}
    (path : Path slots) (current : Digest) :
    fold nodeInput hash path current = foldPath hash path current := by
  induction path generalizing current with
  | nil => rfl
  | cons siblings tail ih => simp only [fold, foldPath, ih]

theorem trace_old (hash : List BinMerkle32Path.Byte → Digest) {slots : List (Fin 2)}
    (path : Path slots) (current : Digest) :
    trace nodeInput hash path current = inputTrace hash path current := by
  induction path generalizing current with
  | nil => rfl
  | cons siblings tail ih => simp only [trace, inputTrace, ih]

theorem fold_nodeC (hash : List BinMerkle32Path.Byte → Digest) {slots : List (Fin 2)}
    (path : Path slots) (current : Digest) :
    fold AspisRR.RoundKS23.node hash path current = AspisRR.RoundKS23.fold path current hash := by
  induction path generalizing current with
  | nil => rfl
  | cons siblings tail ih => simp only [fold, AspisRR.RoundKS23.fold, ih]

theorem trace_nodeC (hash : List BinMerkle32Path.Byte → Digest) {slots : List (Fin 2)}
    (path : Path slots) (current : Digest) :
    trace AspisRR.RoundKS23.node hash path current = AspisRR.RoundKS23.trace path current hash := by
  induction path generalizing current with
  | nil => rfl
  | cons siblings tail ih => simp only [trace, AspisRR.RoundKS23.trace, ih]

def nodes (parse : List BinMerkle32Path.Byte → Option Children) (log : Log) : BinMerkleTable.Nodes :=
  log.filterMap fun entry => (parse entry.1).map fun children => (children, entry.2)

theorem nodes_old (log : Log) : nodes BinMerkleNodeCodec.parse log = BinMerkleRecordedLog.nodes log := rfl

theorem mem_nodes {parse : List BinMerkle32Path.Byte → Option Children} {log : Log}
    {children : Children} {digest : Digest} :
    (children, digest) ∈ nodes parse log ↔
      ∃ input, (input, digest) ∈ log ∧ parse input = some children := by
  simp only [nodes, List.mem_filterMap]
  constructor
  · rintro ⟨⟨input, output⟩, hin, hparse⟩
    cases hp : parse input with
    | none => simp [hp] at hparse
    | some cs =>
        simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hparse
        rcases hparse with ⟨rfl, rfl⟩
        exact ⟨input, hin, hp⟩
  · rintro ⟨input, hin, hp⟩
    exact ⟨(input, digest), hin, by simp [hp]⟩

/-- A canonical partial inverse for an injective node address. -/
def decode (node : Node) (input : List BinMerkle32Path.Byte) : Option Children :=
  if h : ∃ children, node children = input then some (Classical.choose h) else none

theorem decode_node (node : Node) (inj : Function.Injective node) (children : Children) :
    decode node (node children) = some children := by
  classical
  unfold decode
  split
  · rename_i h
    exact congrArg some (inj (Classical.choose_spec h))
  · rename_i h
    exact False.elim (h ⟨children, rfl⟩)

theorem decode_sound (node : Node) (input : List BinMerkle32Path.Byte) (children : Children)
    (h : decode node input = some children) : node children = input := by
  classical
  unfold decode at h
  split at h
  · rename_i existsNode
    have eq : Classical.choose existsNode = children := Option.some.inj h
    rw [← eq]
    exact Classical.choose_spec existsNode
  · contradiction

theorem node_recorded (node : Node) (inj : Function.Injective node)
    (log : Log) (children : Children) (digest : Digest)
    (h : (node children, digest) ∈ log) :
    (children, digest) ∈ nodes (decode node) log := by
  exact mem_nodes.mpr ⟨node children, h, decode_node node inj children⟩

#print axioms decode_node
#print axioms decode_sound
#print axioms node_recorded
#print axioms fold_old
#print axioms trace_old
#print axioms fold_nodeC
#print axioms trace_nodeC
#print axioms nodes_old
#print axioms mem_nodes
end AspisRR.RoundKS59
end
