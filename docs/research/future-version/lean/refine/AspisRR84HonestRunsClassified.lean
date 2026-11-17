import AspisRR84SourceWidths

/-! The authorized conjunction. All predicates constrain the same evaluated
call, including cache hits and rejected calls. Client conformance is open. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round84
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

/-- The chain stores framed messages, not raw source payloads. -/
def SourcePayloads (payload : Nat → Bytes) : Prop :=
  (∀ row tag n, semanticShape row = some (tag,n) →
    ∃ raw : Bytes, raw.length = n ∧ payload row =
      [tag] ++ RawTranscriptFrameBytes.lengthBytes n ++ raw) ∧
  (∀ row n, openingWidth row = some n →
    ∃ raw : Bytes, raw.length = n ∧ payload row =
      RawTranscriptFrameBytes.lengthBytes n ++ raw)

/-- Read-position witnesses use RECEIVED predecessor values in this log.
No oracle-output prefix restriction or collision exclusion is assumed. -/
def OwnTranscript (x : Public) (call : JointCall SRun) (log : List (Bytes × State))
    (i : Nat) (a : Bytes) (v : State) : Prop :=
  ∃ c1 payload n, SourcePayloads payload ∧
    (∃ done id height rootEvent, call.privateRun.eventAt done =
      some (.treeBuilt id .C1 height rootEvent c1)) ∧
    (Round77.ChainAt x log c1 payload n i v ∨
      ∃ j s, Round77.ChallengePhase n ∧ j < i ∧
        Round77.ChainAt x log c1 payload n j s ∧ a = Fixed.challengeInput s)

/-- A source-kind relation. R1 is a structured commit, R2 an indexed build
node; H4 supplies their complete valid tree. Private derivation contents are
an overapproximation: byte tags/widths are fixed, cryptographic provenance
and actual Rust execution attachment remain source conformance. -/
def ReadOfKind (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State)
    (kind : Kind) : Prop :=
  Frame x kind a ∧ match kind with
  | .leaf => ∃ t l, SourceLeaf t l ∧ a = l.address ∧ v = l.label ∧
      Round49.Saved call.privateRun t l
  | .node => ∃ j id t level index le re left right answer pole commit origin,
      call.privateRun.eventAt j = some
        (.buildNode id t level index le re left right answer pole commit origin) ∧
      a = Fixed.nodeAddress left right ∧
      receivedAt x h call.privateRun j a answer = v
  | .initial | .reseed | .semantic | .opening | .squeeze | .advance =>
      OwnTranscript x call log i a v
  | .tagged | .publicDigest | .binding => True

def HonestReadsClassified {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  Round82.EveryReadExactlyOne code ReadOfKind

def HonestRunsClassified {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  Round77.HonestCodeWellFormed4 code ∧ HonestReadsClassified code

/-- Nothing is lost from the retained structural premise. -/
theorem retained_h4 {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (good : HonestRunsClassified code) : Round77.HonestCodeWellFormed4 code := good.1

/-- Existence already gives uniqueness by source frame separation, including
private/transcript pairs. This does not impose uniqueness of same-kind reads. -/
theorem read_kind_unique (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k j : Kind)
    (hk : ReadOfKind x h call log i a v k) (hj : ReadOfKind x h call log i a v j) :
    k = j := signatures_separate k j a (frame_signature hk.1) (frame_signature hj.1)

/-- Stronger than first-read routing: EVERY source-width leaf-address read
is an own structured save, even if it received a cached answer. No claim of
identity with the queried target's instance follows from byte equality. -/
theorem leaf_read_saved {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (good : HonestReadsClassified code) (seed : Seed) (x : Public) (h : History)
    (H : Bytes → State) (i : Nat) (t : Tree) (target : Leaf) (v : State)
    (width : SourceLeaf t target)
    (read : (eval (complete h.table H) (code seed x h)).1[i]? =
      some (target.address,v)) :
    ∃ ownTree ownLeaf, SourceLeaf ownTree ownLeaf ∧ target.address = ownLeaf.address ∧
      v = ownLeaf.label ∧
      Round49.Saved (eval (complete h.table H) (code seed x h)).2.privateRun ownTree ownLeaf := by
  obtain ⟨kind,classified,_⟩ := good seed x h H i target.address v read
  have eq := signatures_separate kind .leaf target.address
    (frame_signature classified.1) (frame_signature (Frame.leaf (x := x) t target width))
  subst kind
  exact classified.2

/-- The first-read bridge to the actual returned call's complete structured
tree, including its instance, statement, history, received labels and marker.
The target width is the brief's source-leaf domain, not a five-byte generic
leaf frame. The stronger preceding theorem makes the firstness premise moot. -/
theorem first_leaf_own_tree {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (good : HonestRunsClassified code) (seed : Seed) (x : Public) (h : History)
    (H : Bytes → State) (i : Nat) (t : Tree) (target : Leaf) (v : State)
    (width : SourceLeaf t target)
    (read : (eval (complete h.table H) (code seed x h)).1[i]? =
      some (target.address,v))
    (_first : ∀ q ∈ (eval (complete h.table H) (code seed x h)).1.take i,
      q.1 ≠ target.address) :
    let r := (eval (complete h.table H) (code seed x h)).2.privateRun
    ∃ (ownTree : Tree) (ownLeaf : Leaf) (n : Nat) (b : TreeBuild n) (done : Nat),
      SourceLeaf ownTree ownLeaf ∧ target.address = ownLeaf.address ∧ v = ownLeaf.label ∧
      Round49.Saved r ownTree ownLeaf ∧ b.root = ownLeaf.root ∧
      b.valid x h r ownLeaf.instanceId ownTree ownLeaf.root 0 ∧ b.event < done ∧
      r.eventAt done = some (.treeBuilt ownLeaf.instanceId ownTree n b.event ownLeaf.root) ∧
      ∃ j, (j,ownLeaf) ∈ b.leaves := by
  obtain ⟨u,l,source,addr,label,saved⟩ := leaf_read_saved code good.2 seed x h H i t target v width read
  obtain ⟨n,b,done,root,valid,prior,marker,mem⟩ :=
    saved_build x h _ (good.1.1.1.1 seed x h H).2 u l saved
  exact ⟨u,l,n,b,done,source,addr,label,saved,root,valid,prior,marker,mem⟩

/-- Round81's exact code, instantiated at any source-shaped leaf, remains
H4 but fails the new read clause. No acceptance or adversarial claim. -/
theorem opening_violator (x : Public) (t : Tree) (l : Leaf) (width : SourceLeaf t l) :
    Round77.HonestCodeWellFormed4 (Round81.openingCode l) ∧
      ¬ HonestRunsClassified (Round81.openingCode l) := by
  refine ⟨Round81.opening_honest l,?_⟩
  intro good
  obtain ⟨u,q,_,_,_,saved⟩ := leaf_read_saved (Round81.openingCode l) good.2 () x
    Provenance.empty.history (fun _ => l.label) 0 t l l.label width rfl
  simp [Round81.openingCode,eval,Round47.replay,Round81.openingRun,Round49.Saved] at saved

/-- A real nonempty read: the fixed mask-expansion tag, seed32 and counter8.
There is no fake tree marker. This guards satisfiability for every x/history. -/
def satisfierAddress : Bytes := privateTag 4 ++ List.replicate 40 0

def satisfierCode : Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .ask satisfierAddress fun _ => .done (Round47.replay x h ⟨[],[],none⟩)

theorem nonempty_satisfier : HonestRunsClassified satisfierCode := by
  constructor
  · constructor
    · refine ⟨⟨?_,?_⟩,?_⟩
      · intro seed x h H
        simpa [satisfierCode,Round49.emptyCode,eval] using Round54.honest_satisfier.1 seed x h H
      · intro seed x h H
        simpa [satisfierCode,Round49.emptyCode,eval] using Round54.honest_satisfier.2 seed x h H
      · intro seed x h H
        simpa [satisfierCode,Round49.emptyCode,eval] using Round68.honest_satisfier.2 seed x h H
    · intro seed x h H i s v hit
      cases i with
      | zero =>
        have len := congrArg List.length (congrArg Prod.fst (Option.some.inj hit))
        simp [satisfierCode,eval,satisfierAddress,privateTag,Fixed.challengeInput,bytes_length] at len
      | succ i => simp [satisfierCode,eval] at hit
  · intro seed x h H i a v
    dsimp only
    intro hit
    cases i with
    | zero =>
      have eq := Option.some.inj hit
      have addr : satisfierAddress = a := congrArg Prod.fst eq
      subst a
      refine ⟨.tagged,⟨Frame.tagged 4 (List.replicate 40 0) (by rfl),True.intro⟩,?_⟩
      intro k hk
      exact read_kind_unique x h _ _ 0 satisfierAddress v k .tagged hk
        ⟨Frame.tagged 4 (List.replicate 40 0) (by rfl),True.intro⟩
    | succ i => simp [satisfierCode,eval] at hit

theorem satisfier_nonempty (H : Bytes → State) (x : Public) (h : History) :
    (eval H (satisfierCode () x h)).1.length = 1 := rfl

#print axioms retained_h4
#print axioms read_kind_unique
#print axioms leaf_read_saved
#print axioms first_leaf_own_tree
#print axioms opening_violator
#print axioms nonempty_satisfier
#print axioms satisfier_nonempty
end AspisRR.Round84
end
