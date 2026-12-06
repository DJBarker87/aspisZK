import AspisRR55AcceptedAlignment

/-! Five analysis events on ONE fixed execution. This is model instrumentation,
not source attachment, a partition, or a probability law. In particular a save
in the private build is NOT, by itself, public availability of its label. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round56
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4 OraclePortBatchDraft
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRR.Round50
open OraclePortAllSelectedRecoveryC6 AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- Only execution DATA. No witness, law, ownership, or security field. -/
abbrev Observation := List (Bytes × State) × (Outcome × Bool) ×
  List VisitTrace.Origin × List (Invocation SRun)

def view (z : Observation) : AspisRR.Run := (z.1,z.2.1)
def oracle (z : Observation) : Bytes → State := OracleProgramReplay.oracleOf z.1

def queries (D : LiteralByteProtocol.Decoder) (z : Observation) :=
  let f := z.2.1.1.forgery
  OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
    (AspisR33.transcriptR33 (AspisR33.pr D) f.stored (oracle z) f.statement f.proof 40)))

/-- The SAME parsed proof, actual decoded challenge vector, and reused-root
candidate as RootSplit.ReusedAccept. Call index is the invocation-list index;
no claim that it is an occurrence-ledger coordinate is made. -/
def Candidate (D : LiteralByteProtocol.Decoder) (z : Observation)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) : Prop :=
  AspisOneTx.parseSummed z.2.1.1.forgery.stored = some p ∧ queries D z = some q ∧
  kind < 3 ∧ z.2.2.2[k]? = some v ∧
  committedRoot p kind ∈ (Round47.drawn v.publicInput v.history v.call).roots

/-- A selected actual instance has an explicit completed-build marker.
This predicate does not assert well-formedness of the build. -/
def Instance (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (root : State) : Prop :=
  ∃ done height rootEvent,
    v.call.privateRun.eventAt done = some (.treeBuilt id t height rootEvent root)

/-- Exact source opening at a completed call, linked to BOTH fixed observers.
The private completion trace's save alone does not satisfy this predicate. -/
def Visible (v : Invocation SRun) (l : Leaf) : Prop :=
  .opening l ∈ v.call.privateRun.erase.events ∧
  l.address ∈ Round47.opened v.publicInput v.history v.call ∧
  l.saved ∈ Round47.trace v.publicInput v.history v.call

/-- Historical public information at an explicit completed-call cut. Calls
are enumerated in their actual order; repeated instances contribute a union.
Position, root, address AND label are retained, rather than just a root match. -/
def Available (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (root : State) (position : Nat) (address : Bytes)
    (label : State) : Prop :=
  ∃ k v l, k < cut ∧ calls[k]? = some v ∧ Visible v l ∧
    l.instanceId = id ∧ l.root = root ∧ l.position = position ∧
    l.address = address ∧ l.label = label

/-- All 22 requirements, retaining duplicates, on one instance and one cut. -/
def Covered (calls : List (Invocation SRun)) (id : CommitmentId) (root : State)
    (requirements : Fin 22 → Nat × Bytes × State) : Prop :=
  ∀ pos, Available calls calls.length id root (requirements pos).1
    (requirements pos).2.1 (requirements pos).2.2

/-- The cut is the end of the actual honest-call history, before the terminal
verifier. Selecting earlier adaptive candidates/cuts is obligation 8. -/
def OwnedAt (z : Observation) (p : OraclePortCompactDraft.Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (id : CommitmentId) : Prop :=
  Covered z.2.2.2 id (committedRoot p kind) (fun pos =>
    (index q kind pos.val, leaf p kind pos.val, oracle z (leaf p kind pos.val)))

/-- Absolute read offset of a structured event within its actual call.
Ghosts and two-event commits use their erasure widths, not event indices. -/
def readOffset (v : Invocation SRun) (event : Nat) : Nat :=
  v.history.log.length +
    ((v.call.privateRun.events.take event).flatMap SEvent.erase |>.flatMap
      (eventReads v.publicInput)).length

/-- Actual owning leaf read. Its answer is recovered with the memoized
interpreter, and is also required at the corresponding global log position.
The equality is part of the EVENT, not a new transport hypothesis. -/
def LeafRead (z : Observation) (v : Invocation SRun) (event : Nat)
    (t : Tree) (l : Leaf) : Prop :=
  ∃ fallback pole commit origin,
    v.call.privateRun.eventAt event = some (.commit t l fallback pole commit origin) ∧
    Round50.receivedAt v.publicInput v.history v.call.privateRun event l.address fallback = l.label ∧
    z.1[readOffset v event]? = some (l.address,l.label)

/-- A semantic cross-INSTANCE alias, including a cache hit by the later owner.
An ordinary definer or a second read of the same instance does not suffice. -/
def ReuseAt (z : Observation) (id : CommitmentId) (address : Bytes) : Prop :=
  ∃ (k : Nat), ∃ v event t l, z.2.2.2[k]? = some v ∧ LeafRead z v event t l ∧
    l.instanceId ≠ id ∧ l.address = address ∧
    ∀ i, i < readOffset v event → ∀ av, z.1[i]? = some av → av.1 ≠ address

/-- An actual prior adversarial first definition of a salted leaf address,
strictly before its historical owning read. Cached owner reads remain covered.
Node/ordinary reads are never reclassified as salted leaves by this event. -/
def OutsideAt (z : Observation) (v : Invocation SRun) (id : CommitmentId)
    (t : Tree) (address : Bytes) : Prop :=
  ∃ event l i answer, LeafRead z v event t l ∧ l.instanceId = id ∧
    l.address = address ∧ i < readOffset v event ∧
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
def MissingAt (z : Observation) (v : Invocation SRun) (id : CommitmentId)
    (t : Tree) (root : State) : Prop :=
  ∃ event l, LeafRead z v event t l ∧ l.instanceId = id ∧ l.root = root ∧
    SuppliedLabel z.2.1.1.forgery.stored l.label ∧
    ¬ ∃ k w m, k < z.2.2.2.length ∧ z.2.2.2[k]? = some w ∧ Visible w m ∧
      m.instanceId = id ∧ m.label = l.label

/-- All semantic arms bind their candidate, parsed proof, decoded randomness,
instance, historical kind and completed call INTERNALLY, on this observation. -/
def Semantic (D : LiteralByteProtocol.Decoder) (z : Observation)
    (body : OraclePortCompactDraft.Parsed → (Fin 22 → Fin 262144) → Nat →
      Invocation SRun → CommitmentId → Tree → Prop) : Prop :=
  ∃ p q kind k v id t, Candidate D z p q kind k v ∧
    Instance v id t (committedRoot p kind) ∧ body p q kind v id t

def Owned (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic D z (fun p q kind _ id _ => OwnedAt z p q kind id)
def Reuse (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic D z (fun p _ kind _ id _ =>
    ∃ pos, pos < 22 ∧ ReuseAt z id (leaf p kind pos))
def Outside (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic D z (fun p _ kind v id t =>
    ∃ pos, pos < 22 ∧ OutsideAt z v id t (leaf p kind pos))
def MissingLabelSHA (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic D z (fun p _ kind v id t => MissingAt z v id t (committedRoot p kind))
def Collision (iv : State) (Q : Nat) (z : Observation) : Prop :=
  BinCombinedMerkleCollision.Coll iv Q (view z)

/-- This equality fixes collision to the existing event, with no conjunct,
conditioning, relabelling or replacement collision experiment. -/
theorem collision_actual (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (H : Bytes → State) :
    Collision iv Q (VisitTrace.run H T) ↔
      BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) := by
  have eq := run_projection H T
  change (view (VisitTrace.run H T)) = _ at eq
  rw [Collision,eq]

/-- No free parsed proof or challenge witness: the fixed decoders force both.
Multiple legitimate reused candidates/instances remain existential events. -/
theorem candidate_unique (D : LiteralByteProtocol.Decoder) (z : Observation)
    (p p' : OraclePortCompactDraft.Parsed) (q q' : Fin 22 → Fin 262144)
    (kind k kind' k' : Nat) (v v' : Invocation SRun)
    (a : Candidate D z p q kind k v) (b : Candidate D z p' q' kind' k' v') :
    p = p' ∧ q = q' :=
  ⟨Option.some.inj (a.1.symm.trans b.1),
    Option.some.inj (a.2.1.symm.trans b.2.1)⟩

/-- A semantic arm on an accepting new actual execution uses precisely a
RootSplit reused-root witness. No provider, budget or honest-code premise. -/
theorem semantic_reused (D : LiteralByteProtocol.Decoder)
    (T : Trace SRun (Outcome × Bool)) (H : Bytes → State) (coins : HonestIdeal.Coins)
    (body : OraclePortCompactDraft.Parsed → (Fin 22 → Fin 262144) → Nat →
      Invocation SRun → CommitmentId → Tree → Prop)
    (accept : (eval H (VisitTrace.erase T)).2.2 = true)
    (new : NewStatement (eval H (VisitTrace.erase T)))
    (event : Semantic D (VisitTrace.run H T) body) :
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins := by
  obtain ⟨p,q,kind,k,v,id,t,candidate,_,_⟩ := event
  have output := congrArg Prod.snd (run_projection H T)
  refine ⟨accept,new,p,?_,kind,candidate.2.2.1,?_⟩
  · rw [← output]; exact candidate.1
  · change committedRoot p kind ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T))
    rw [Round37.produced_at]
    exact List.mem_flatMap.mpr ⟨v,List.mem_of_getElem? candidate.2.2.2.1,candidate.2.2.2.2⟩

/-- Well-defined on the same experiment observation, even when private coins,
histories or cache paths differ outside this observation. All five use the
same outcome/log/call data; no event accepts an auxiliary witness argument. -/
theorem events_ext (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (z z' : Observation) (same : z = z') :
    (Owned D z ↔ Owned D z') ∧ (Reuse D z ↔ Reuse D z') ∧
    (Outside D z ↔ Outside D z') ∧ (MissingLabelSHA D z ↔ MissingLabelSHA D z') ∧
    (Collision iv Q z ↔ Collision iv Q z') := by
  subst z'; exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem events_replay (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (H : Bytes → State) :
    let z := VisitTrace.run H T
    (Owned D (VisitTrace.run (oracle z) T) ↔ Owned D z) ∧
    (Reuse D (VisitTrace.run (oracle z) T) ↔ Reuse D z) ∧
    (Outside D (VisitTrace.run (oracle z) T) ↔ Outside D z) ∧
    (MissingLabelSHA D (VisitTrace.run (oracle z) T) ↔ MissingLabelSHA D z) ∧
    (Collision iv Q (VisitTrace.run (oracle z) T) ↔ Collision iv Q z) := by
  exact events_ext D iv Q _ _ (Round37.replay_run T H)

#print axioms events_replay
#print axioms collision_actual
#print axioms candidate_unique
#print axioms semantic_reused
#print axioms events_ext
end AspisRR.Round56
end
