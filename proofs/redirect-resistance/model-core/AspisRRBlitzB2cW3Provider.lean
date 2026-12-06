import AspisRRBlitzB2cW3Height
import AspisRRBlitzB2cW2Final

/-! Provider-only obligations. Every parameter is data from one provider call;
none mentions a verifier, a canonical cut, acceptance, or a Case-R event. -/
set_option autoImplicit false
namespace AspisRR.BlitzB2cW3
open AspisRR.BlitzB2cW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Only the provider's own opened paths, excluding their patched top reads. -/
def ProviderBelowReads (H : Bytes → State)
    (own : List (BlitzB2cW2.Opening Bytes State 18)) (aux : List (Bytes × State)) : Prop :=
  ∀ av ∈ aux, ∃ p ∈ own, av.1 ∈ (p.reads node H).tail

/-- The position list is the provider's actual opened set, not an arbitrary
superset of the partial tree. -/
def ProviderPositions (root : State) (l r : BlitzB2cW2.PartialTree State 17)
    (own : List (BlitzB2cW2.Opening Bytes State 18)) (opened : Finset Nat) : Prop :=
  (own.map BlitzB2cW2.Opening.position).toFinset = opened ∧
  (∀ j ∈ BlitzB2cW2.Opening.positions (.branch root l r), j ∈ opened) ∧
  opened.card ≤ 22

/-- All parent and leaf receipts below this root are in the provider log. -/
def ProviderConstruction (l r : BlitzB2cW2.PartialTree State 17)
    (aux : List (Bytes × State)) : Prop :=
  l.Recorded node aux ∧ r.Recorded node aux ∧
  PartialTree.LeafRecorded SaltedLeaf aux l ∧ PartialTree.LeafRecorded SaltedLeaf aux r

/-- The fixed draw's target list covers the sealed frontier, separately from
read ownership. It must be the same target list charged in TargetHit. -/
def ProviderFrontier (l r : BlitzB2cW2.PartialTree State 17) (targets : List State) : Prop :=
  ∀ d ∈ l.frontier ++ r.frontier, d ∈ targets

/-- One of the actual three root patch pairs, with its own paths. The address
uses the last two children; the root answer need not be a plain oracle answer. -/
def ProviderClosingPoint (H : Bytes → State) (patch : Bytes × State) (root : State)
    (l r : BlitzB2cW2.PartialTree State 17)
    (own : List (BlitzB2cW2.Opening Bytes State 18)) : Prop :=
  patch = (node l.root r.root, root) ∧
  ∀ p ∈ own, p.address node H = patch.1

/-- Below-root paths in the exact older interface; no oracle at the top is
needed to remove it. -/
def belowRoot (p : BlitzB2cW2.Opening Bytes State 18) : BlitzB2cW2.Opening Bytes State 17 :=
  match p with
  | .left child _ => child
  | .right _ child => child

theorem belowRoot_reads (H : Bytes → State) (p : BlitzB2cW2.Opening Bytes State 18) :
    (belowRoot p).reads node H = (p.reads node H).tail := by cases p <;> rfl

/-- Direct adapter to the second-wave provider-owned read premise. -/
theorem provider_reads_adapter (H : Bytes → State)
    (own : List (BlitzB2cW2.Opening Bytes State 18)) (aux : List (Bytes × State))
    (reads : ProviderBelowReads H own aux) :
    BlitzB2cW2.Opening.ProviderReadsOwnPaths node H (own.map belowRoot) (aux.map Prod.fst) := by
  intro a ha
  obtain ⟨av, hav, rfl⟩ := List.mem_map.mp ha
  obtain ⟨p, hp, read⟩ := reads av hav
  exact ⟨belowRoot p, List.mem_map.mpr ⟨p, hp, rfl⟩, (belowRoot_reads H p).symm ▸ read⟩

/-- Direct adapter to the exact old frontier obligation. -/
theorem provider_frontier_adapter (l r : BlitzB2cW2.PartialTree State 17)
    (aux : List (Bytes × State)) (targets : List State)
    (construction : ProviderConstruction l r aux) (frontier : ProviderFrontier l r targets) :
    ProviderFrontierResidual l r aux targets := ⟨construction.1, construction.2.1, frontier⟩

#check @belowRoot_reads
#print axioms belowRoot_reads
#check @provider_reads_adapter
#print axioms provider_reads_adapter
#check @provider_frontier_adapter
#print axioms provider_frontier_adapter
#print ProviderBelowReads
#print ProviderPositions
#print ProviderConstruction
#print ProviderFrontier
#print ProviderClosingPoint
end AspisRR.BlitzB2cW3
