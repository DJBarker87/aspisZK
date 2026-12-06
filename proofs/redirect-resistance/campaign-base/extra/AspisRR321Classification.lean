import AspisRR321Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round321
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.ReadScope AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round320
attribute [local instance] Classical.propDecidable

open AspisRR.Round50 AspisRR.VisitTrace

open AspisRR.Round84
open Round89 (cellCount)

inductive Frame (node : NodeAddress) (x : Public) : Kind → Bytes → Prop
  | leaf (t : Tree) (l : Leaf) (width : SourceLeaf t l) : Frame node x .leaf l.address
  | node (a b : State) : Frame node x .node (node a b)
  | initial (root : State) (pub : SourcePublic x) :
      Frame node x .initial (Fixed.semanticStartAddress x root)
  | reseed (s : State) : Frame node x .reseed (RawTranscriptFrameBytes.reseed x.tag s)
  | semantic (s : State) (row n : Nat) (tag : Fin 256) (payload : Bytes)
      (shape : semanticShape row = some (tag,n)) (width : payload.length = n) :
      Frame node x .semantic (Fixed.semanticAbsorbAddress s row tag payload)
  | opening (s : State) (row n : Nat) (payload : Bytes)
      (shape : openingWidth row = some n) (width : payload.length = n) :
      Frame node x .opening (Fixed.openingAbsorbAddress s row payload)
  | squeeze (s : State) : Frame node x .squeeze (Fixed.challengeInput s)
  | advance (s : State) : Frame node x .advance (Fixed.advanceInput s)
  | tagged (tag : Fin 8) (tail : Bytes)
      (width : (privateTag tag).length + tail.length = privateTotal tag) :
      Frame node x .tagged (privateTag tag ++ tail)
  | publicDigest (pub : SourcePublic x) : Frame node x .publicDigest x.pubBytes
  | binding (variant : Fin 256) (digest nonce : State) (pub : SourcePublic x) :
      Frame node x .binding (Fixed.precommitAddress x variant digest nonce)


theorem frame_old (x : Public) (k : Kind) (a : Bytes) :
    Frame Fixed.nodeAddress x k a ↔ Round84.Frame x k a := by
  constructor
  · intro h
    cases h with
    | leaf t l width => exact .leaf t l width
    | node a b => exact .node a b
    | initial root pub => exact .initial root pub
    | reseed s => exact .reseed s
    | semantic s row n tag payload shape width => exact .semantic s row n tag payload shape width
    | opening s row n payload shape width => exact .opening s row n payload shape width
    | squeeze s => exact .squeeze s
    | advance s => exact .advance s
    | tagged tag tail width => exact .tagged tag tail width
    | publicDigest pub => exact .publicDigest pub
    | binding variant digest nonce pub => exact .binding variant digest nonce pub
  · intro h
    cases h with
    | leaf t l width => exact .leaf t l width
    | node a b => exact .node a b
    | initial root pub => exact .initial root pub
    | reseed s => exact .reseed s
    | semantic s row n tag payload shape width => exact .semantic s row n tag payload shape width
    | opening s row n payload shape width => exact .opening s row n payload shape width
    | squeeze s => exact .squeeze s
    | advance s => exact .advance s
    | tagged tag tail width => exact .tagged tag tail width
    | publicDigest pub => exact .publicDigest pub
    | binding variant digest nonce pub => exact .binding variant digest nonce pub

/-- Only the node signature varies; all non-node source signatures are retained. -/
def frameSignature (k : Kind) (a : Bytes) : Prop :=
  if k = .node then Round84.octet a 0 = 18 ∧ a.length = 66 else Round84.Signature k a

theorem frame_signature_at (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (x : Public) {k : Kind} {a : Bytes} (h : Frame node x k a) : frameSignature k a := by
  cases h with
  | leaf t l width => exact Round84.frame_signature (Round84.Frame.leaf (x := x) t l width)
  | node a b => exact ⟨head a b,width a b⟩
  | initial root pub => exact Round84.frame_signature (Round84.Frame.initial (x := x) root pub)
  | reseed s => exact Round84.frame_signature (Round84.Frame.reseed (x := x) s)
  | semantic s row n tag payload shape width => exact Round84.frame_signature (Round84.Frame.semantic (x := x) s row n tag payload shape width)
  | opening s row n payload shape width => exact Round84.frame_signature (Round84.Frame.opening (x := x) s row n payload shape width)
  | squeeze s => exact Round84.frame_signature (Round84.Frame.squeeze (x := x) s)
  | advance s => exact Round84.frame_signature (Round84.Frame.advance (x := x) s)
  | tagged tag tail width => exact Round84.frame_signature (Round84.Frame.tagged (x := x) tag tail width)
  | publicDigest pub => exact Round84.frame_signature (Round84.Frame.publicDigest (x := x) pub)
  | binding variant digest nonce pub => exact Round84.frame_signature (Round84.Frame.binding (x := x) variant digest nonce pub)

theorem frame_signatures_separate (k j : Kind) (a : Bytes)
    (hk : frameSignature k a) (hj : frameSignature j a) : k = j := by
  by_cases nk : k = .node
  · subst k
    by_cases nj : j = .node
    · exact nj.symm
    · have sn : Round84.octet a 0 = 18 ∧ a.length = 66 := hk
      have sj : Round84.Signature j a := by simpa only [frameSignature, if_neg nj] using hj
      cases j <;> simp only [Round84.Signature] at sj <;> first | rfl | omega
  · by_cases nj : j = .node
    · subst j
      have sn : Round84.octet a 0 = 18 ∧ a.length = 66 := hj
      have sk : Round84.Signature k a := by simpa only [frameSignature, if_neg nk] using hk
      cases k <;> simp only [Round84.Signature] at sk <;> first | rfl | omega
    · apply Round84.signatures_separate k j a
      · simpa only [frameSignature, if_neg nk] using hk
      · simpa only [frameSignature, if_neg nj] using hj

/-- Shape-only helper; its concrete premises are proved for item29Node. -/
theorem frame_kind_unique (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (x : Public) (k j : Kind) (a : Bytes)
    (hk : Frame node x k a) (hj : Frame node x j a) : k = j :=
  frame_signatures_separate k j a (frame_signature_at node width head x hk)
    (frame_signature_at node width head x hj)

theorem item29_head (l r : State) : Round84.octet (item29Node l r) 0 = 18 := by
  simp [Round84.octet, item29Node, RoundKS9.nodeC]

def ReadOfKindCore (node : NodeAddress) (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State)
    (kind : Kind) : Prop :=
  Frame node x kind a ∧ match kind with
  | .leaf => ∃ t l, SourceLeaf t l ∧ a = l.address ∧ v = l.label ∧
      Round49.Saved call.privateRun t l
  | .node => ∃ j id t level index le re left right answer pole commit origin,
      call.privateRun.eventAt j = some
        (.buildNode id t level index le re left right answer pole commit origin) ∧
      a = node left right ∧
      receivedAt node x h call.privateRun j a answer = v
  | .initial | .reseed | .semantic | .opening | .squeeze | .advance =>
      OwnTranscript x call log i a v
  | .tagged | .publicDigest | .binding => True


def ReadOfKind (node : NodeAddress) (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind) : Prop :=
  ReadOfKindCore node x h call log i a v k ∧ Round89.SourceHeights call.privateRun

def HonestReadsClassified {Seed : Type} (node : NodeAddress)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  Round82.EveryReadExactlyOne code (ReadOfKind node)

theorem readOfKind_old (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind) :
    ReadOfKind Fixed.nodeAddress x h call log i a v k ↔
      Round89.ReadOfKind x h call log i a v k := by
  simp only [ReadOfKind, ReadOfKindCore, Round89.ReadOfKind, Round84.ReadOfKind, frame_old]
  cases k <;> simp only [receivedAt_old]

theorem honestReadsClassified_old {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) :
    HonestReadsClassified Fixed.nodeAddress code ↔ Round89.HonestReadsClassified code := by
  simp only [HonestReadsClassified, Round89.HonestReadsClassified,
    Round82.EveryReadExactlyOne, readOfKind_old]

theorem read_kind_unique (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k j : Kind)
    (hk : ReadOfKind node x h call log i a v k)
    (hj : ReadOfKind node x h call log i a v j) : k = j :=
  frame_kind_unique node width head x k j a hk.1.1 hj.1.1

#print axioms frame_old
#print axioms frame_signature_at
#print axioms frame_signatures_separate
#print axioms frame_kind_unique
#print axioms item29_head
#print axioms readOfKind_old
#print axioms honestReadsClassified_old
#print axioms read_kind_unique
end AspisRR.Round321
end
