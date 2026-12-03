import RplRootData

/-! Copied definitions from `archive/aspis/blitz-integrate2-20261202` at commit
`2c30ae73ca7` (`lean/refine/AspisRRBlitzAll7Root.lean`):
- `ProviderRootDataClean` (`:308-326`)
- `EarlierBelowRootPatchHit` (`:332-339`)
- `EarlierBelowRootPatchBound` (`:342-345`)
- `ProviderCallInventory` (`:352-362`)
together with `checked` and `pullback` from `archive/aspis/rr-lean-20261116`
(`docs/research/future-version/lean/refine/AspisRR70CarrierTransport.lean:14-18`).
Soundness-lane campaign/journal symbols (`withOracle`, `oracleOf`, `support`,
`mass`, `shownBy`, `rootShape`, `patchesBeforeCall`, `rawLog`, `tgt`) are
abstracted as section parameters, matching `RplRootData.lean`. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.Root2
open HonestCall HonestCall.Rev2
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open ManySpend.Rpl.B2c ManySpend.Rpl.Root

/-- Copied identically from `archive/aspis/rr-lean-20261116`
(`docs/research/future-version/lean/refine/AspisRR70CarrierTransport.lean:14-15`). -/
def checked (kind : Nat) (u : Fin (2^18)) : Nat :=
  if kind = 2 then u.val / 4 else u.val

/-- Copied identically from `archive/aspis/rr-lean-20261116`
(`docs/research/future-version/lean/refine/AspisRR70CarrierTransport.lean:17-18`,
with `262144 = 2^18`). -/
def pullback (kind : Nat) (opened : Finset Nat) : Finset (Fin (2^18)) :=
  Finset.univ.filter fun u => checked kind u ∈ opened

section SoundnessRoot2
variable {Draw : Type}
    (withOracle : Draw → (Bytes → State) → Draw)
    (oracleOf : Draw → (Bytes → State))
    (support : List Draw)
    (mass : (Draw → Prop) → ℚ)
    (shownBy : Draw → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : Draw → Nat → List (Bytes × State × Nat))
    (rawLog : (Bytes → State) → Draw → List (Bytes × State))
    (tgt : Draw → List State)

/-- Copied identically from `archive/aspis/blitz-integrate2-20261202` at `2c30ae73ca7`,
`lean/refine/AspisRRBlitzAll7Root.lean:308-326`. -/
def ProviderRootDataClean
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall) : Prop :=
  ∀ d ∈ support, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
    let dH := withOracle d H
    shownBy dH owner addr →
    rootShape addr →
    let rc := call dH H owner addr
    addr = node rc.left.root rc.right.root ∧
    Opening.ProviderReadsOwnPaths node rc.oracle rc.ownPaths (rc.auxiliary.map Prod.fst) ∧
    (∀ av ∈ rc.auxiliary, av.2 = rc.oracle av.1) ∧
    (NoEarlierBelowRootPatch (patchesBeforeCall dH owner) rc →
      ∀ p ∈ rc.ownPaths, ∀ a ∈ p.reads node rc.oracle,
        (a, rc.oracle a) ∈ rawLog H d) ∧
    Root.ProviderFrontierResidual rc.left rc.right rc.auxiliary (tgt d) ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.left ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.right ∧
    Root.ProviderOpenedPositionsResidual rc.root rc.left rc.right rc.opened ∧
    rc.opened.card ≤ 22

/-- Copied identically from `archive/aspis/blitz-integrate2-20261202` at `2c30ae73ca7`,
`lean/refine/AspisRRBlitzAll7Root.lean:332-339`. -/
def EarlierBelowRootPatchHit
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (d : Draw) : Prop :=
  ∃ owner addr,
    shownBy d owner addr ∧
    rootShape addr ∧
    ¬ NoEarlierBelowRootPatch (patchesBeforeCall d owner) (call d (oracleOf d) owner addr)

/-- Copied identically from `archive/aspis/blitz-integrate2-20261202` at `2c30ae73ca7`,
`lean/refine/AspisRRBlitzAll7Root.lean:342-345`. -/
def EarlierBelowRootPatchBound
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (B4 : ℚ) : Prop :=
  mass (fun d => EarlierBelowRootPatchHit oracleOf shownBy rootShape patchesBeforeCall call d) ≤ B4

/-- Copied identically from `archive/aspis/blitz-integrate2-20261202` at `2c30ae73ca7`,
`lean/refine/AspisRRBlitzAll7Root.lean:352-362`. -/
def ProviderCallInventory
    (n : Nat)
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw → Fin n → Fin 3 → Finset (Fin (2^18))) : Prop :=
  ∀ d ∈ support, ∀ (owner : Fin n) (k : Fin 3),
    (invOf d owner k).card ≤ 264 ∧
    ∀ (H : Bytes → State) (addr : Bytes),
      let dH := withOracle d H
      shownBy dH owner.val addr →
      rootShape addr →
      pullback k.val (call dH H owner.val addr).opened ⊆ invOf d owner k

end SoundnessRoot2

#print axioms checked
#print axioms pullback
end ManySpend.Rpl.Root2
