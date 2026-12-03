import RplRoot3Defs
import RplRoot3LeafFresh
import RplRoot3NodeFresh
import RplRoot3EarlierBound

/-! Definitions for adaptive-campaign `B4` (`EarlierBelowRootPatchBoundD`) without `hSlotFresh`:
- `CallSlotSystem D`: per-call slot addresses, siblings, sides, tree-node identities (`slotId`),
  and prior campaign reads/patches (`priorReads`, `earlierPatches`).
- `SlotStale`: event that some child address needed at some level was already read or patched
  before the call, or two distinct slots (`slotId` distinct) of the call share an address.
- `SlotStale_iff`: explicit equivalence between the height-indexed `StaleUpTo 16` definition
  and the unindexed disjunction.
- `B4Prime calls Nr P`: single closed-form adaptive B4 bound replacing `B4Formula3`. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.B4
open HonestCall HonestCall.Rev2
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.Rpl.Root3
open ManySpend.SimFresh

/-- Number of opened paths across the 3 Merkle trees per call: `3 * 22 = 66`. -/
def pathsPerCall : Nat := 3 * 22

/-- Number of internal node levels below the root per path: `17`. -/
def levelsPerCall : Nat := 17

/-- Number of internal child levels (`1 .. 16`) per path: `16`. -/
def childLevelsPerCall : Nat := 16

theorem paths_mul_levels : pathsPerCall * levelsPerCall = internalNodesPerCall := rfl

/-- Per-call slot system as a function of the oracle table `table : ↥D → State`
(for a fixed call ordinal and fixed non-oracle seeds `(real, sim)`).
- `slotId table p h` identifies the Merkle tree node `(tree, level, pos)` so that two paths
  sharing a common tree ancestor have the same `slotId` and are not counted as a collision.
- `childAddr table p h` is the child address queried at path `p`, level `h` (`h = 0` is the leaf).
- `sib table p h` and `side table p h` give the sibling state and left/right orientation.
- `priorReads table` and `earlierPatches table` are the campaign's prior oracle reads and
  earlier installed patch addresses before this call. -/
structure CallSlotSystem (D : Finset Bytes) where
  priorReads : (↥D → State) → List Bytes
  earlierPatches : (↥D → State) → List Bytes
  slotId : (↥D → State) → Fin pathsPerCall → Fin levelsPerCall → Nat
  childAddr : (↥D → State) → Fin pathsPerCall → Fin levelsPerCall → Bytes
  sib : (↥D → State) → Fin pathsPerCall → Fin levelsPerCall → State
  side : (↥D → State) → Fin pathsPerCall → Fin levelsPerCall → Bool

/-- Combined list of all addresses read or patched before the call. -/
def CallSlotSystem.priorSeen {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) : List Bytes :=
  S.priorReads table ++ S.earlierPatches table

/-- Oracle lookup on `table : ↥D → State`, returning `defaultState` outside `D`. -/
def tableLookup {D : Finset Bytes} (defaultState : State) (table : ↥D → State) (a : Bytes) : State :=
  if h : a ∈ D then table ⟨a, h⟩ else defaultState

/-- Internal node address computed at slot `(p, h)` from `childAddr table p h`, `sib`, and `side`. -/
def CallSlotSystem.nodeAddrAt {D : Finset Bytes} (S : CallSlotSystem D)
    (defaultState : State) (table : ↥D → State)
    (p : Fin pathsPerCall) (h : Fin levelsPerCall) : Bytes :=
  let w := tableLookup defaultState table (S.childAddr table p h)
  if S.side table p h
  then AspisRR.BlitzB2cW2.node w (S.sib table p h)
  else AspisRR.BlitzB2cW2.node (S.sib table p h) w

/-- Some child address at level `k` was already read or patched before the call. -/
def LevelPriorHit {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) (k : Nat) : Prop :=
  ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
    h.val = k ∧ S.childAddr table p h ∈ S.priorSeen table

/-- Some child address at level `k` collides with a distinct slot (`slotId` distinct)
at level `≤ k`. -/
def LevelSelfColl {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) (k : Nat) : Prop :=
  ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
    h.val = k ∧
    ∃ (p' : Fin pathsPerCall) (h' : Fin levelsPerCall),
      h'.val ≤ k ∧
      S.slotId table p h ≠ S.slotId table p' h' ∧
      S.childAddr table p h = S.childAddr table p' h'

/-- Level `k` is stale: either a prior-read/patch hit or a self-collision with level `≤ k`. -/
def LevelStale {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) (k : Nat) : Prop :=
  LevelPriorHit S table k ∨ LevelSelfColl S table k

/-- Staleness at some level `j ≤ k`. -/
def StaleUpTo {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) (k : Nat) : Prop :=
  ∃ j : Nat, j ≤ k ∧ LevelStale S table j

/-- Freshness of all child addresses at levels `0 .. k`. -/
def FreshUpTo {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) (k : Nat) : Prop :=
  ¬ StaleUpTo S table k

/-- `SlotStale` for a call: some child address needed at some level (`0 .. 16`) was already
read or patched before the call, or two distinct slots of the call share an address. -/
def SlotStale {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) : Prop :=
  StaleUpTo S table childLevelsPerCall

theorem SlotStale_iff {D : Finset Bytes} (S : CallSlotSystem D) (table : ↥D → State) :
    SlotStale S table ↔
      (∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
        S.childAddr table p h ∈ S.priorReads table ++ S.earlierPatches table) ∨
      (∃ (p₁ : Fin pathsPerCall) (h₁ : Fin levelsPerCall)
         (p₂ : Fin pathsPerCall) (h₂ : Fin levelsPerCall),
        S.slotId table p₁ h₁ ≠ S.slotId table p₂ h₂ ∧
        S.childAddr table p₁ h₁ = S.childAddr table p₂ h₂) := by
  constructor
  · intro ⟨j, _, hj⟩
    rcases hj with ⟨p, h, _, hmem⟩ | ⟨p, h, _, p', h', _, hne, heq⟩
    · exact Or.inl ⟨p, h, hmem⟩
    · exact Or.inr ⟨p, h, p', h', hne, heq⟩
  · intro h
    rcases h with ⟨p, h, hmem⟩ | ⟨p₁, h₁, p₂, h₂, hne, heq⟩
    · refine ⟨h.val, Nat.le_of_lt_succ h.isLt, Or.inl ⟨p, h, rfl, hmem⟩⟩
    · by_cases hle : h₂.val ≤ h₁.val
      · refine ⟨h₁.val, Nat.le_of_lt_succ h₁.isLt,
          Or.inr ⟨p₁, h₁, rfl, p₂, h₂, hle, hne, heq⟩⟩
      · refine ⟨h₂.val, Nat.le_of_lt_succ h₂.isLt,
          Or.inr ⟨p₂, h₂, rfl, p₁, h₁, by omega, hne.symm, heq.symm⟩⟩

theorem not_slotStale_implies_freshUpTo {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) (h : Fin levelsPerCall) (hn : ¬ SlotStale S table) :
    FreshUpTo S table h.val := by
  intro ⟨j, hjk, hj⟩
  exact hn ⟨j, le_trans hjk (Nat.le_of_lt_succ h.isLt), hj⟩

/-- Adaptive `B4'` bound as ONE formula in `(calls, Nr, P)`:
- `(Nr + calls * P) * epsPProved`: leaf addresses hitting prior reads or earlier patches;
- `1122 * (Nr + calls * P + 1122) / 2^256`: leaf self-collision (`≤ 66 * 1122 / 2^256`) plus
  height-induction internal child staleness across `16 * 66 = 1056` slots;
- `1122 * (calls * P) / 2^256`: off-`SlotStale` internal node hit on earlier patches. -/
def B4Prime (calls Nr P : Nat) : ℚ :=
  (calls : ℚ) *
    (((Nr + calls * P : ℚ) * epsPProved +
      (internalNodesPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) +
     (internalNodesPerCall : ℚ) * ((calls * P : ℚ) / (2 : ℚ)^256))

theorem B4Prime_eq (calls Nr P : Nat) :
    B4Prime calls Nr P =
      (calls : ℚ) *
        (((Nr + calls * P : ℚ) * (1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256) +
          1122 * ((Nr + calls * P + 1122 : ℚ) / (2 : ℚ)^256)) +
         1122 * ((calls * P : ℚ) / (2 : ℚ)^256)) := by
  unfold B4Prime internalNodesPerCall
  rw [epsPProved_eq]
  norm_num

end ManySpend.Rpl.B4
