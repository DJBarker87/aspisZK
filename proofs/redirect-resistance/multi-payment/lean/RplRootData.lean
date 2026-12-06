import RplB2cFinal

/-! Copied definitions `ProviderRootCall` and `ProviderRootData` from
`archive/aspis/rr-lean-20261116` at commit `0da875f69fb`
(`lean/refine/AspisRRBlitzAll5Root.lean:307-314,333-347`), together with
`ProviderFrontierResidual` (`AspisRRBlitzB2cW2Descent.lean:90-93`) and
`ProviderOpenedPositionsResidual` (`AspisRRBlitzB2cW2Bridge.lean:57-59`).
Proves the 8 unconditional conjuncts and the repaired 9-conjunct statement
`ProviderRootDataClean` (with `NoEarlierBelowRootPatch` for conjunct 4) for
`ManySpend.Rpl.provider` from `completed_provider_five` and `aux_consistent`. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.Root
open HonestCall HonestCall.Rev2
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open ManySpend.Rpl.B2c

/-- Copied identically from `archive/aspis/rr-lean-20261116` (`0da875f69fb`),
`lean/refine/AspisRRBlitzAll5Root.lean:307-314`. -/
structure ProviderRootCall where
  root : State
  left : PartialTree State 17
  right : PartialTree State 17
  auxiliary : List (Bytes × State)
  ownPaths : List (Opening Bytes State 17)
  opened : Finset Nat
  oracle : Bytes → State

/-- Copied identically from `archive/aspis/rr-lean-20261116` (`0da875f69fb`),
`lean/refine/AspisRRBlitzB2cW2Descent.lean:90-93`. -/
def ProviderFrontierResidual {n : Nat} (l r : PartialTree State n)
    (laneLog : List (Bytes × State)) (targets : List State) : Prop :=
  l.Recorded node laneLog ∧ r.Recorded node laneLog ∧
    ∀ d ∈ l.frontier ++ r.frontier, d ∈ targets

/-- Copied identically from `archive/aspis/rr-lean-20261116` (`0da875f69fb`),
`lean/refine/AspisRRBlitzB2cW2Bridge.lean:57-59`. -/
def ProviderOpenedPositionsResidual (root : State) (l r : PartialTree State 17)
    (opened : Finset Nat) : Prop :=
  ∀ i ∈ Opening.positions (.branch root l r), i ∈ opened

section SoundnessInterface
variable {Draw : Type}
    (support : List Draw)
    (shownRoot : Draw → (Bytes → State) → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (rawLog : (Bytes → State) → Draw → List (Bytes × State))
    (tgt : Draw → List State)

/-- Copied identically from `archive/aspis/rr-lean-20261116` (`0da875f69fb`),
`lean/refine/AspisRRBlitzAll5Root.lean:333-347`, with the soundness-lane
campaign/journal symbols (`support`, `shownRoot`, `rootShape`, `rawLog`, `tgt`)
abstracted as section parameters. -/
def ProviderRootData
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall) : Prop :=
  ∀ d ∈ support, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
    shownRoot d H owner addr →
    rootShape addr →
    let rc := call d H owner addr
    addr = node rc.left.root rc.right.root ∧
    Opening.ProviderReadsOwnPaths node rc.oracle rc.ownPaths (rc.auxiliary.map Prod.fst) ∧
    (∀ av ∈ rc.auxiliary, av.2 = rc.oracle av.1) ∧
    (∀ p ∈ rc.ownPaths, ∀ a ∈ p.reads node rc.oracle, (a, rc.oracle a) ∈ rawLog H d) ∧
    ProviderFrontierResidual rc.left rc.right rc.auxiliary (tgt d) ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.left ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.right ∧
    ProviderOpenedPositionsResidual rc.root rc.left rc.right rc.opened ∧
    rc.opened.card ≤ 22

/-- Explicit cleanness hypothesis for conjunct 4: no earlier patch in `patches`
sits at any below-root address read along `rc.ownPaths`. -/
def NoEarlierBelowRootPatch (patches : List (Bytes × State × Nat)) (rc : ProviderRootCall) : Prop :=
  ∀ p ∈ rc.ownPaths, ∀ a ∈ p.reads node rc.oracle, findPatch patches a = none

/-- Repaired `ProviderRootData` with conjunct 4 restricted to calls satisfying
`NoEarlierBelowRootPatch (patches d H owner addr) rc`. -/
def ProviderRootDataClean
    (patches : Draw → (Bytes → State) → Nat → Bytes → List (Bytes × State × Nat))
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall) : Prop :=
  ∀ d ∈ support, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
    shownRoot d H owner addr →
    rootShape addr →
    let rc := call d H owner addr
    addr = node rc.left.root rc.right.root ∧
    Opening.ProviderReadsOwnPaths node rc.oracle rc.ownPaths (rc.auxiliary.map Prod.fst) ∧
    (∀ av ∈ rc.auxiliary, av.2 = rc.oracle av.1) ∧
    (NoEarlierBelowRootPatch (patches d H owner addr) rc →
      ∀ p ∈ rc.ownPaths, ∀ a ∈ p.reads node rc.oracle, (a, rc.oracle a) ∈ rawLog H d) ∧
    ProviderFrontierResidual rc.left rc.right rc.auxiliary (tgt d) ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.left ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.right ∧
    ProviderOpenedPositionsResidual rc.root rc.left rc.right rc.opened ∧
    rc.opened.card ≤ 22

end SoundnessInterface

def childOf {A D : Type} {n : Nat} : Opening A D (n + 1) → Opening A D n
  | .left child _ => child
  | .right _ child => child

theorem reads_tail_eq_childOf {n : Nat} (H : Bytes → State) (p : Opening Bytes State (n + 1)) :
    (p.reads node H).tail = (childOf p).reads node H := by
  cases p <;> rfl

section RplBridge
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

def rplRootCall
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (H : Bytes → State) (s : OracleState Bytes State) (t : Fin 3) : ProviderRootCall :=
  let K := HonestCall.Rev2.effective s.patches H
  let before := finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr
  let after := (execute K (treeTasks pub) before).1
  { root := labels after t 18 0
    left := subtree after pub t 0
    right := subtree after pub t 1
    auxiliary := aux K before pub t
    ownPaths := (publishedOwn (replacePublication after pub) t).map childOf
    opened := opened pub t
    oracle := K }

theorem rpl_provider_root_data_eight
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)))
    (H : Bytes → State) (s : OracleState Bytes State) (t : Fin 3)
    (targets : List State)
    (hTgt : ∀ x ∈ fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape, x ∈ targets) :
    let K := HonestCall.Rev2.effective s.patches H
    let before := finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr
    let after := (execute K (treeTasks pub) before).1
    let rc := rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint tape j pub H s t
    (rootPatch after t).1 = node rc.left.root rc.right.root ∧
    Opening.ProviderReadsOwnPaths node rc.oracle rc.ownPaths (rc.auxiliary.map Prod.fst) ∧
    (∀ av ∈ rc.auxiliary, av.2 = rc.oracle av.1) ∧
    ProviderFrontierResidual rc.left rc.right rc.auxiliary targets ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.left ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.right ∧
    ProviderOpenedPositionsResidual rc.root rc.left rc.right rc.opened ∧
    rc.opened.card ≤ 22 := by
  dsimp only
  have five := completed_provider_five pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h (HonestCall.Rev2.effective s.patches H) t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst five.2.2.2.2.1
  · intro a ha
    obtain ⟨av, hav, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p, hp, hmem⟩ := five.1 av hav
    refine ⟨childOf p, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    rwa [← reads_tail_eq_childOf]
  · exact aux_consistent (HonestCall.Rev2.effective s.patches H) _ pub t
  · exact ⟨five.2.2.1.1, five.2.2.1.2.1, fun x hx => hTgt x (five.2.2.2.1 x hx)⟩
  · exact five.2.2.1.2.2.1
  · exact five.2.2.1.2.2.2
  · exact five.2.1.2.1
  · exact five.2.1.2.2

theorem rpl_provider_root_data_clean
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)))
    (H : Bytes → State) (s : OracleState Bytes State) (t : Fin 3)
    (targets : List State)
    (hTgt : ∀ x ∈ fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape, x ∈ targets)
    (rawLog : List (Bytes × State))
    (rawLogEmbed : ∀ a,
      (∃ p ∈ (rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint tape j pub H s t).ownPaths,
        a ∈ p.reads node (HonestCall.Rev2.effective s.patches H)) →
      findPatch s.patches a = none → (a, H a) ∈ rawLog) :
    let K := HonestCall.Rev2.effective s.patches H
    let before := finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr
    let after := (execute K (treeTasks pub) before).1
    let rc := rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint tape j pub H s t
    (rootPatch after t).1 = node rc.left.root rc.right.root ∧
    Opening.ProviderReadsOwnPaths node rc.oracle rc.ownPaths (rc.auxiliary.map Prod.fst) ∧
    (∀ av ∈ rc.auxiliary, av.2 = rc.oracle av.1) ∧
    (NoEarlierBelowRootPatch s.patches rc →
      ∀ p ∈ rc.ownPaths, ∀ a ∈ p.reads node rc.oracle, (a, rc.oracle a) ∈ rawLog) ∧
    ProviderFrontierResidual rc.left rc.right rc.auxiliary targets ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.left ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.right ∧
    ProviderOpenedPositionsResidual rc.root rc.left rc.right rc.opened ∧
    rc.opened.card ≤ 22 := by
  have eight := rpl_provider_root_data_eight pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h H s t targets hTgt
  refine ⟨eight.1, eight.2.1, eight.2.2.1, ?_, eight.2.2.2.1, eight.2.2.2.2.1, eight.2.2.2.2.2.1, eight.2.2.2.2.2.2.1, eight.2.2.2.2.2.2.2⟩
  intro hclean p hp a ha
  have hnone := hclean p hp a ha
  have hEq : HonestCall.Rev2.effective s.patches H a = H a := by
    rw [HonestCall.Rev2.effective, hnone]
  change (a, HonestCall.Rev2.effective s.patches H a) ∈ rawLog
  rw [hEq]
  exact rawLogEmbed a ⟨p, hp, ha⟩ hnone

end RplBridge

#print axioms ManySpend.Rpl.Root.reads_tail_eq_childOf
#print axioms ManySpend.Rpl.Root.rpl_provider_root_data_eight
#print axioms ManySpend.Rpl.Root.rpl_provider_root_data_clean
end ManySpend.Rpl.Root
