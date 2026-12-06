import AspisRR325Observable

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round325.Semantics
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortBatchDraft OraclePortCompactDraft
open OraclePortSelectedDraft OraclePortStoredDecisionDraftC4 OraclePortAllSelectedRecoveryC6
open AspisRR.Round320
attribute [local instance] Classical.propDecidable
abbrev Observation := Round56.Observation
abbrev oracle := Round56.oracle
abbrev queries := Round56.queries
abbrev view := Round56.view

def Candidate (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Observation)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) : Prop :=
  AspisOneTx.parseSummed z.2.1.1.forgery.stored = some p ∧ queries D z = some q ∧
  kind < 3 ∧ z.2.2.2[k]? = some v ∧
  committedRoot p kind ∈ (Round321.drawn node v.publicInput v.history v.call).roots

/-- A selected actual instance has an explicit completed-build marker.
This predicate does not assert well-formedness of the build. -/
def Instance (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (root : State) : Prop :=
  ∃ done height rootEvent,
    v.call.privateRun.eventAt done = some (.treeBuilt id t height rootEvent root)

/-- Exact source opening at a completed call, linked to BOTH fixed observers.
The private completion trace's save alone does not satisfy this predicate. -/
def Visible (node : NodeAddress) (v : Invocation SRun) (l : Leaf) : Prop :=
  .opening l ∈ v.call.privateRun.erase.events ∧
  l.address ∈ Round321.opened v.publicInput v.history v.call ∧
  l.saved ∈ Round321.trace node v.publicInput v.history v.call

/-- Historical public information at an explicit completed-call cut. Calls
are enumerated in their actual order; repeated instances contribute a union.
Position, root, address AND label are retained, rather than just a root match. -/
def Available (node : NodeAddress) (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (root : State) (position : Nat) (address : Bytes)
    (label : State) : Prop :=
  ∃ k v l, k < cut ∧ calls[k]? = some v ∧ Visible node v l ∧
    l.instanceId = id ∧ l.root = root ∧ l.position = position ∧
    l.address = address ∧ l.label = label

/-- All 22 requirements, retaining duplicates, on one instance and one cut. -/
def Covered (node : NodeAddress) (calls : List (Invocation SRun)) (id : CommitmentId) (root : State)
    (requirements : Fin 22 → Nat × Bytes × State) : Prop :=
  ∀ pos, Available node calls calls.length id root (requirements pos).1
    (requirements pos).2.1 (requirements pos).2.2

/-- The cut is the end of the actual honest-call history, before the terminal
verifier. Selecting earlier adaptive candidates/cuts is obligation 8. -/
def OwnedAt (node : NodeAddress) (z : Observation) (p : OraclePortCompactDraft.Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (id : CommitmentId) : Prop :=
  Covered node z.2.2.2 id (committedRoot p kind) (fun pos =>
    (index q kind pos.val, leaf p kind pos.val, oracle z (leaf p kind pos.val)))

/-- Absolute read offset of a structured event within its actual call.
Ghosts and two-event commits use their erasure widths, not event indices. -/
def readOffset (node : NodeAddress) (v : Invocation SRun) (event : Nat) : Nat :=
  v.history.log.length +
    ((v.call.privateRun.events.take event).flatMap SEvent.erase |>.flatMap
      (Round320.eventReads node v.publicInput)).length

/-- Actual owning leaf read. Its answer is recovered with the memoized
interpreter, and is also required at the corresponding global log position.
The equality is part of the EVENT, not a new transport hypothesis. -/
def LeafRead (node : NodeAddress) (z : Observation) (v : Invocation SRun) (event : Nat)
    (t : Tree) (l : Leaf) : Prop :=
  ∃ fallback pole commit origin,
    v.call.privateRun.eventAt event = some (.commit t l fallback pole commit origin) ∧
    Round321.receivedAt node v.publicInput v.history v.call.privateRun event l.address fallback = l.label ∧
    z.1[readOffset node v event]? = some (l.address,l.label)

/-- A semantic cross-INSTANCE alias, including a cache hit by the later owner.
An ordinary definer or a second read of the same instance does not suffice. -/
def ReuseAt (node : NodeAddress) (z : Observation) (id : CommitmentId) (address : Bytes) : Prop :=
  ∃ (k : Nat), ∃ v event t l, z.2.2.2[k]? = some v ∧ LeafRead node z v event t l ∧
    l.instanceId ≠ id ∧ l.address = address ∧
    ∀ i, i < readOffset node v event → ∀ av, z.1[i]? = some av → av.1 ≠ address

/-- An actual prior adversarial first definition of a salted leaf address,
strictly before its historical owning read. Cached owner reads remain covered.
Node/ordinary reads are never reclassified as salted leaves by this event. -/
def OutsideAt (node : NodeAddress) (z : Observation) (v : Invocation SRun) (id : CommitmentId)
    (t : Tree) (address : Bytes) : Prop :=
  ∃ event l i answer, LeafRead node z v event t l ∧ l.instanceId = id ∧
    l.address = address ∧ i < readOffset node v event ∧
    z.1[i]? = some (address,answer) ∧ z.2.2.1[i]? = some .adversary ∧
    ∀ j, j < i → ∀ av, z.1[j]? = some av → av.1 ≠ address

/-- Recovery means an actual 32-byte label window supplied in the final
stored proof. The window offset is explicit and bounded by the stored bytes.
No private hash read is treated as adversarial label visibility. -/
def SuppliedLabel (stored : Bytes) (label : State) : Prop :=
  ∃ offset, offset + 32 ≤ stored.length ∧ (stored.drop offset).take 32 = bytes label

/-- An actual historical SHA leaf label, supplied in the forgery, absent from
all visible same-instance labels at the terminal pre-verifier history cut.
This event deliberately keeps recovery separate from metadata/alignment gaps.
The statistical recovery law and a tighter inventory are obligations 3/12. -/
def MissingAt (node : NodeAddress) (z : Observation) (v : Invocation SRun) (id : CommitmentId)
    (t : Tree) (root : State) : Prop :=
  ∃ event l, LeafRead node z v event t l ∧ l.instanceId = id ∧ l.root = root ∧
    SuppliedLabel z.2.1.1.forgery.stored l.label ∧
    ¬ ∃ k w m, k < z.2.2.2.length ∧ z.2.2.2[k]? = some w ∧ Visible node w m ∧
      m.instanceId = id ∧ m.label = l.label

/-- All semantic arms bind their candidate, parsed proof, decoded randomness,
instance, historical kind and completed call INTERNALLY, on this observation. -/
def Semantic (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Observation)
    (body : OraclePortCompactDraft.Parsed → (Fin 22 → Fin 262144) → Nat →
      Invocation SRun → CommitmentId → Tree → Prop) : Prop :=
  ∃ p q kind k v id t, Candidate node D z p q kind k v ∧
    Instance v id t (committedRoot p kind) ∧ body p q kind v id t

def Owned (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic node D z (fun p q kind _ id _ => OwnedAt node z p q kind id)
def Reuse (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic node D z (fun p _ kind _ id _ =>
    ∃ pos, pos < 22 ∧ ReuseAt node z id (leaf p kind pos))
def Outside (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic node D z (fun p _ kind v id t =>
    ∃ pos, pos < 22 ∧ OutsideAt node z v id t (leaf p kind pos))
def MissingLabelSHA (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic node D z (fun p _ kind v id t => MissingAt node z v id t (committedRoot p kind))
def Collision (iv : State) (Q : Nat) (z : Observation) : Prop :=
  BinCombinedMerkleCollision.Coll iv Q (view z)


def KnownLabel (node : NodeAddress) (calls : List (Invocation SRun))
    (id : CommitmentId) (label : State) : Prop :=
  ∃ k v l, k < calls.length ∧ calls[k]? = some v ∧ Visible node v l ∧
    l.instanceId = id ∧ l.label = label

def terminal (D : LiteralByteProtocol.Decoder) (d : Decision) (z : Observation) :=
  eval (oracle z) (AspisRR.experiment D d (.done z.2.1.1))

def PreimageAt (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (z : Observation) (p : Parsed) (kind : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) : Prop :=
  z.2.1.2 = true ∧ (terminal D d z).2.2 = true ∧
  ∃ pos event l, pos < 22 ∧ LeafRead node z v event t l ∧
    l.instanceId = id ∧ l.root = committedRoot p kind ∧
    l.address = leaf p kind pos ∧ (leaf p kind pos,l.label) ∈ (terminal D d z).1 ∧
    ¬ KnownLabel node z.2.2.2 l.instanceId l.label

def TerminalArm (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (z : Observation) : Prop :=
  Semantic node D z (fun p _ kind v id t => PreimageAt node D d z p kind v id t)

def OutsideAt2 (node : NodeAddress) (z : Observation) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (address : Bytes) : Prop :=
  ∃ event l i answer, LeafRead node z v event t l ∧ l.instanceId = id ∧
    l.address = address ∧ i < readOffset node v event ∧ z.1[i]? = some (address,answer) ∧
    (z.2.2.1[i]? = some .adversary ∨ z.2.2.1[i]? = some .sampler) ∧
    ∀ j, j < i → ∀ av, z.1[j]? = some av → av.1 ≠ address

def Outside2 (node : NodeAddress) (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic node D z (fun p _ kind v id t =>
    ∃ pos, pos < 22 ∧ OutsideAt2 node z v id t (leaf p kind pos))

/-- Every observer-sensitive part of the retained terminal classification is an instance. -/
theorem events_old (D : LiteralByteProtocol.Decoder) (z : Observation) :
    (Owned Fixed.nodeAddress D z ↔ Round56.Owned D z) ∧
    (Reuse Fixed.nodeAddress D z ↔ Round56.Reuse D z) ∧
    (Outside2 Fixed.nodeAddress D z ↔ Round80.Outside2 D z) ∧
    (MissingLabelSHA Fixed.nodeAddress D z ↔ Round56.MissingLabelSHA D z) ∧
    (TerminalArm Fixed.nodeAddress D AspisR33.dV_aspisR33 z ↔ Round164.TerminalArm D z) := by
  have offsets (v : Invocation SRun) (i : Nat) :
      readOffset Fixed.nodeAddress v i = Round56.readOffset v i := by
    have he : Round320.eventReads Fixed.nodeAddress v.publicInput =
        PVSim.Round23.eventReads v.publicInput := funext (Round320.eventReads_old v.publicInput)
    simp only [readOffset, Round56.readOffset, he]
  simp only [Owned, Reuse, Outside2, MissingLabelSHA, TerminalArm, Semantic, Candidate,
    Instance, OwnedAt, Covered, Available, Visible, ReuseAt, OutsideAt2, LeafRead,
    MissingAt, PreimageAt, KnownLabel, terminal,
    Round56.Owned, Round56.Reuse, Round80.Outside2, Round56.MissingLabelSHA,
    Round164.TerminalArm, Round56.Semantic, Round56.Candidate, Round56.Instance,
    Round56.OwnedAt, Round56.Covered, Round56.Available, Round56.Visible,
    Round56.ReuseAt, Round80.OutsideAt2, Round56.LeafRead, Round56.MissingAt,
    Round64.PreimageAt, Round64.UnseenPreimage, Round59.KnownLabel, Round64.terminal,
    Round321.drawn_old, Round321.opened_old, Round321.trace_old,
    Round321.receivedAt_old, offsets, SuppliedLabel, Round56.SuppliedLabel]
  exact ⟨trivial,trivial,trivial,trivial,trivial⟩

#print axioms events_old
end AspisRR.Round325.Semantics
end
