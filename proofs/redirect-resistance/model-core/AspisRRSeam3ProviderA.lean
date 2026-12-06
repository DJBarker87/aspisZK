import RplB4Defs
import RplB4StaleBound
import RplB4Final
import AspisRRSeam3Generic
import AspisRRSeam2Call

/-! Real-provider (`ManySpend.Rpl.provider`) analysis for the adaptive B4 theorem
(`ManySpend.Rpl.B4.earlier_below_root_patch_boundD_adaptive_lawInd`, `RplB4Final.lean:396`):
Part A — injectivity helpers, formal counterexamples, finite pre-campaign carrier
`allNodeAddrs`, leaf coordinate map `rplLeafCoord`, and pure raw-oracle Merkle evaluation
`treeVal` / `treeNodeAddr` with update-locality lemmas. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisRR.Seam3.Provider

open Classical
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
open PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll7 AspisRR.FixB.Swap
open AspisRR.Seam.Generic AspisRR.Seam2 AspisRR.Seam3.Generic
open ManySpend ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.Rpl.Root3
open ManySpend.Rpl.B4 ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.PublicCampaign

/-! ### 1. Injectivity helpers and formal counterexamples -/

section Counterexamples

theorem node_inj_pair (hBytesInj : Function.Injective (bytes : State → Bytes))
    {l₁ r₁ l₂ r₂ : State}
    (h : AspisRR.BlitzB2cW2.node l₁ r₁ = AspisRR.BlitzB2cW2.node l₂ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have h1 : bytes l₁ ++ ([255] ++ bytes r₁) = bytes l₂ ++ ([255] ++ bytes r₂) := by
    have h' : (18 : AspisV8R19.DuplexFrames.Byte) :: (bytes l₁ ++ ([255] ++ bytes r₁)) =
        (18 : AspisV8R19.DuplexFrames.Byte) :: (bytes l₂ ++ ([255] ++ bytes r₂)) := by
      simpa [AspisRR.BlitzB2cW2.node, AspisRR.RoundKS9.nodeC, List.append_assoc] using h
    exact (List.cons.inj h').2
  have hlen : (bytes l₁).length = (bytes l₂).length := by
    rw [bytes_length, bytes_length]
  have hsplit := List.append_inj h1 hlen
  have hl : l₁ = l₂ := hBytesInj hsplit.1
  have hr_bytes : bytes r₁ = bytes r₂ := (List.cons.inj hsplit.2).2
  exact ⟨hl, hBytesInj hr_bytes⟩

theorem saltedLeafAddress_ne_node (tag : Fin 256) (payload : Bytes) (salt l r : State) :
    AspisRR.Fixed.saltedLeafAddress tag payload salt ≠ AspisRR.BlitzB2cW2.node l r := by
  intro hEq
  have hhead := congrArg List.head? hEq
  simp [AspisRR.Fixed.saltedLeafAddress, AspisR1.BinMerkle32Leaf.leafInput,
    AspisRR.BlitzB2cW2.node, AspisRR.RoundKS9.nodeC] at hhead

theorem saltedLeafAddress_salt_inj (hBytesInj : Function.Injective (bytes : State → Bytes))
    {t₁ t₂ : Fin 256} {p₁ p₂ : Bytes} {s₁ s₂ : State}
    (h : AspisRR.Fixed.saltedLeafAddress t₁ p₁ s₁ = AspisRR.Fixed.saltedLeafAddress t₂ p₂ s₂) :
    s₁ = s₂ := by
  have h1 : p₁ ++ bytes s₁ = p₂ ++ bytes s₂ := by
    unfold AspisRR.Fixed.saltedLeafAddress AspisR1.BinMerkle32Leaf.leafInput at h
    exact (List.cons.inj (List.cons.inj h).2).2
  have hrev : (bytes s₁).reverse ++ p₁.reverse = (bytes s₂).reverse ++ p₂.reverse := by
    have := congrArg List.reverse h1
    simpa [List.reverse_append] using this
  have hlen : (bytes s₁).reverse.length = (bytes s₂).reverse.length := by
    simp [bytes_length]
  have hr := (List.append_inj hrev hlen).1
  have hb : bytes s₁ = bytes s₂ := by
    simpa using congrArg List.reverse hr
  exact hBytesInj hb

/-- Counterexample 1: any `CallSlotSystem` using the effective oracle `effective ps (tableLookup ...)`
for child lookups fails `AdaptiveSound.hStepRec` whenever a child address `a ∈ D` was patched by an
earlier call to a value `v_patch ≠ table ⟨a, ha⟩`. -/
theorem counterexample_hStepRec_effective
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (defaultState : State) (table : ↥D → State)
    (ps : List (Bytes × State × Nat)) (a : Bytes) (ha : a ∈ D)
    (v_patch sib : State) (owner' : Nat)
    (hfind : findPatch ps a = some (v_patch, owner'))
    (hne : v_patch ≠ table ⟨a, ha⟩) :
    AspisRR.BlitzB2cW2.node (effective ps (tableLookup defaultState table) a) sib ≠
      AspisRR.BlitzB2cW2.node (tableLookup defaultState table a) sib ∧
    AspisRR.BlitzB2cW2.node sib (effective ps (tableLookup defaultState table) a) ≠
      AspisRR.BlitzB2cW2.node sib (tableLookup defaultState table a) := by
  have heff : effective ps (tableLookup defaultState table) a = v_patch := by
    simp [effective, hfind]
  have hraw : tableLookup defaultState table a = table ⟨a, ha⟩ := by
    unfold ManySpend.Rpl.B4.tableLookup; simp [ha]
  rw [heff, hraw]
  exact ⟨fun h => hne (node_inj_pair hBytesInj h).1, fun h => hne (node_inj_pair hBytesInj h).2⟩

/-- Counterexample 2: `hHitCover.2` in `RplB4Final.lean:447-450` is FALSE as stated for a raw-oracle
slot system (which `hStepRec` forces). When earlier patches `ps` contain both a leaf `L` (patched to
`v_patch ≠ table L`) and the resulting level-1 node `node v_patch sib`, the effective-oracle call
reads `node v_patch sib ∈ ps.map Prod.fst` (`NodeHitAtD` holds), while the raw-oracle `nodeAddrAt`
evaluates to `node (table L) sib ∉ ps.map Prod.fst`. -/
theorem counterexample_hHitCover2_unguarded
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (defaultState : State) (table : ↥D → State)
    (tag : Fin 256) (payload : Bytes) (salt : State)
    (hL : AspisRR.Fixed.saltedLeafAddress tag payload salt ∈ D)
    (v_patch sib w_node : State) (hne : v_patch ≠ table ⟨_, hL⟩) :
    let L := AspisRR.Fixed.saltedLeafAddress tag payload salt
    let ps : List (Bytes × State × Nat) :=
      [(L, v_patch, 0), (AspisRR.BlitzB2cW2.node v_patch sib, w_node, 0)]
    let O := effective ps (tableLookup defaultState table)
    AspisRR.BlitzB2cW2.node (O L) sib ∈ ps.map Prod.fst ∧
    AspisRR.BlitzB2cW2.node (tableLookup defaultState table L) sib ∉ ps.map Prod.fst := by
  intro L ps O
  have hOL : O L = v_patch := by
    simp [O, effective, ps, findPatch]
  have hrawL : tableLookup defaultState table L = table ⟨L, hL⟩ := by
    unfold ManySpend.Rpl.B4.tableLookup; simp [L, hL]
  refine ⟨?_, ?_⟩
  · rw [hOL]; simp [ps]
  · rw [hrawL]
    simp only [ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(saltedLeafAddress_ne_node tag payload salt _ _).symm,
      fun h => hne (node_inj_pair hBytesInj h).1.symm⟩

/-- Counterexample 3: `AspisR1.UnifiedSampler.Public` enforces only `79 + pubBytes.length ≤ L`
and NO domain separation from Merkle node addresses (`length = 66`). Hence an anchor query
`x.pubBytes` can equal `node l r`, so omitting `x.pubBytes` from `priorReads` breaks
`AdaptiveSound.hFreshUpdate` (updating `table` at `x.pubBytes` changes `dig` and `callDraw`). -/
theorem counterexample_anchor_pubBytes_unseparated
    (hL : 145 ≤ AspisR1.SelectedTranscriptParams.L) (l r : State) :
    ∃ x : AspisRR.Public, x.pubBytes = AspisRR.BlitzB2cW2.node l r := by
  have hlen : (AspisRR.BlitzB2cW2.node l r).length = 66 := by
    simp [AspisRR.BlitzB2cW2.node, AspisRR.RoundKS9.nodeC, bytes_length]
  exact ⟨⟨AspisRR.BlitzB2cW2.node l r, by omega, 0⟩, rfl⟩

end Counterexamples

/-! ### 2. Finite pre-campaign carrier `allNodeAddrs` -/

section Carrier

/-- The finite set of all internal Merkle node addresses `node l r` over 32-byte states
(`card = 2^512`), fixed completely before any campaign runs. -/
def allNodeAddrs : Finset Bytes :=
  (Finset.univ : Finset (State × State)).image
    (fun lr : State × State => AspisRR.BlitzB2cW2.node lr.1 lr.2)

theorem mem_allNodeAddrs (l r : State) : AspisRR.BlitzB2cW2.node l r ∈ allNodeAddrs := by
  unfold allNodeAddrs
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨(l, r), rfl⟩

theorem card_allNodeAddrs (hBytesInj : Function.Injective (bytes : State → Bytes)) :
    allNodeAddrs.card = Fintype.card State * Fintype.card State := by
  unfold allNodeAddrs
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod]
  intro a b h
  have ⟨h1, h2⟩ := node_inj_pair hBytesInj h
  exact Prod.ext h1 h2

/-- Pigeonhole helper: if `seen.length < D.card`, there exists `a ∈ D` with `a ∉ seen`. -/
theorem exists_mem_not_mem_of_length_lt_card (D : Finset Bytes) (seen : List Bytes)
    (hlt : seen.length < D.card) :
    ∃ a ∈ D, a ∉ seen := by
  by_contra h
  push_neg at h
  have hsub : D ⊆ seen.toFinset := fun a ha => List.mem_toFinset.mpr (h a ha)
  have hle : D.card ≤ seen.length :=
    le_trans (Finset.card_le_card hsub) (List.toFinset_card_le seen)
  omega

/-- Deterministic dummy address in `D \ seen` when one exists (depends only on `D` and `seen`). -/
def dummyAddr (D : Finset Bytes) (seen : List Bytes) : Bytes :=
  if h : ∃ a ∈ D, a ∉ seen then Classical.choose h else []

theorem dummyAddr_spec (D : Finset Bytes) (seen : List Bytes)
    (h : ∃ a ∈ D, a ∉ seen) :
    dummyAddr D seen ∈ D ∧ dummyAddr D seen ∉ seen := by
  unfold dummyAddr
  rw [dif_pos h]
  exact Classical.choose_spec h

end Carrier

/-! ### 3. Leaf coordinate map `rplLeafCoord` into `PublicTR` -/

section LeafCoord

private theorem mem_publicTRPositions_of_queryValueSlots (qs : List Nat) (qIdx : Fin 22)
    {slot : PTOP.ComposeFactor33P.Block33 × Nat}
    (hmem : slot ∈ V1Close.queryValueSlots (qs.getD qIdx.val 0)) :
    slot ∈ V1Close.publicTRPositions qs := by
  unfold V1Close.publicTRPositions V1Close.fullPublicationSlots V1Close.publicationSlots
  rw [List.mem_toFinset]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_flatten]
  refine ⟨V1Close.queryValueSlots (qs.getD qIdx.val 0), ?_, hmem⟩
  exact List.mem_ofFn.mpr ⟨qIdx, rfl⟩

/-- Explicit `PublicTR` coordinate of the leaf salt for path `p : Fin 66` (`t = p / 22`,
`qIdx = p % 22`) in `decodePublic40 (publicTCReader tc)`. -/
def rplLeafCoord (tc : V1Close.ReplayTC → State) (p : Fin pathsPerCall) :
    V1Close.PublicTR (PTOP.ComposeChallenge40P.decodePublic40 (V1Close.publicTCReader tc)).queries :=
  let qs := (PTOP.ComposeChallenge40P.decodePublic40 (V1Close.publicTCReader tc)).queries
  let qIdx : Fin 22 := ⟨p.val % 22, Nat.mod_lt _ (by decide)⟩
  if p.val / 22 = 0 then
    ⟨(PTOP.ComposeFactor33P.Block33.c1Salts, 2 * qs.getD (p.val % 22) 0 + 1),
      mem_publicTRPositions_of_queryValueSlots qs qIdx (by unfold V1Close.queryValueSlots; apply List.mem_append_left; simp [qIdx])⟩
  else if p.val / 22 = 1 then
    ⟨(PTOP.ComposeFactor33P.Block33.c2Salts, 2 * qs.getD (p.val % 22) 0 + 1),
      mem_publicTRPositions_of_queryValueSlots qs qIdx (by unfold V1Close.queryValueSlots; apply List.mem_append_left; simp [qIdx])⟩
  else
    ⟨(PTOP.ComposeFactor33P.Block33.opening, 10 + (2 * (qs.getD (p.val % 22) 0 / 4) + 1)),
      mem_publicTRPositions_of_queryValueSlots qs qIdx (by unfold V1Close.queryValueSlots; apply List.mem_append_left; simp [qIdx])⟩

theorem rplLeafCoord_ne_of_tree_pos_ne (tc : V1Close.ReplayTC → State)
    (p₁ p₂ : Fin pathsPerCall)
    (hne : let qs := (PTOP.ComposeChallenge40P.decodePublic40 (V1Close.publicTCReader tc)).queries
           let t₁ : Fin 3 := ⟨p₁.val / 22, by have := p₁.isLt; unfold pathsPerCall at this; omega⟩
           let t₂ : Fin 3 := ⟨p₂.val / 22, by have := p₂.isLt; unfold pathsPerCall at this; omega⟩
           let q₁ := qs.getD (p₁.val % 22) 0
           let q₂ := qs.getD (p₂.val % 22) 0
           let pos₁ := if t₁.val = 0 then q₁ else if t₁.val = 1 then q₁ else q₁ / 4
           let pos₂ := if t₂.val = 0 then q₂ else if t₂.val = 1 then q₂ else q₂ / 4
           (t₁.val, pos₁) ≠ (t₂.val, pos₂)) :
    rplLeafCoord tc p₁ ≠ rplLeafCoord tc p₂ := by
  intro heq
  have hval := congrArg Subtype.val heq
  have hp1 : p₁.val / 22 < 3 := by have := p₁.isLt; unfold pathsPerCall at this; omega
  have hp2 : p₂.val / 22 < 3 := by have := p₂.isLt; unfold pathsPerCall at this; omega
  dsimp only [rplLeafCoord] at hval
  dsimp only at hne
  by_cases h10 : p₁.val / 22 = 0
  · by_cases h20 : p₂.val / 22 = 0
    · simp only [h10, h20, ↓reduceIte, Prod.mk.injEq, true_and] at hval
      apply hne; simp only [h10, h20, ↓reduceIte, Prod.mk.injEq]; exact ⟨trivial, by omega⟩
    · by_cases h21 : p₂.val / 22 = 1 <;> simp [h10, h20, h21] at hval
  · by_cases h11 : p₁.val / 22 = 1
    · by_cases h20 : p₂.val / 22 = 0
      · simp [h10, h11, h20] at hval
      · by_cases h21 : p₂.val / 22 = 1
        · simp only [h10, h11, h20, h21, ↓reduceIte, Prod.mk.injEq, true_and, Nat.one_ne_zero] at hval
          apply hne; simp only [h10, h11, h20, h21, ↓reduceIte, Prod.mk.injEq, Nat.one_ne_zero]; exact ⟨trivial, by omega⟩
        · simp [h10, h11, h20, h21] at hval
    · by_cases h20 : p₂.val / 22 = 0
      · simp [h10, h11, h20] at hval
      · by_cases h21 : p₂.val / 22 = 1
        · simp [h10, h11, h20, h21] at hval
        · have ht1 : p₁.val / 22 = 2 := by omega
          have ht2 : p₂.val / 22 = 2 := by omega
          simp only [h10, h11, h20, h21, ↓reduceIte, Prod.mk.injEq, true_and] at hval
          apply hne
          simp only [ht1, ht2, ↓reduceIte, Prod.mk.injEq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
          exact ⟨trivial, by omega⟩

end LeafCoord

/-! ### 4. Pure recursive raw-oracle Merkle evaluation `treeVal` and locality under updates -/

section TreeVal

def sibIdx (u : Nat) : Nat := if u % 2 = 0 then u + 1 else u - 1

theorem sibIdx_ne_self (u : Nat) : sibIdx u ≠ u := by
  unfold sibIdx; split_ifs <;> omega

theorem sibIdx_div_two (u : Nat) : sibIdx u / 2 = u / 2 := by
  unfold sibIdx; split_ifs <;> omega

def pubLeafAddrAt (pub : PVSim.Causal.Publication) (t : Fin 3) (pos : Nat) : Option Bytes :=
  match pub.openings.find? (fun q => decide ((opening q t).position = pos)) with
  | some q =>
    let o := opening q t
    some (AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt)
  | none => none

/-- Bottom-up evaluation of the Merkle tree at `(l, t, pos)` under oracle `H`, using `before`
on unopened (frontier) subtrees and hashing opened subtrees from their leaves. -/
def treeVal (H : Bytes → State) (pub : PVSim.Causal.Publication) (before : TreeReader) :
    Nat → Fin 3 → Nat → State
  | 0, t, pos =>
      match pubLeafAddrAt pub t pos with
      | some a => H a
      | none =>
        let s := treeSlot t 0 pos
        before s.1 s.2
  | l + 1, t, pos =>
      if pub.openings.any (fun q => decide ((opening q t).position / 2 ^ (l + 1) = pos)) then
        let lv := treeVal H pub before l t (2 * pos)
        let rv := treeVal H pub before l t (2 * pos + 1)
        H (AspisRR.BlitzB2cW2.node lv rv)
      else
        let s := treeSlot t (l + 1) pos
        before s.1 s.2

/-- Address hashed at opened node `(l, t, pos)` under oracle `H`. -/
def treeNodeAddr (H : Bytes → State) (pub : PVSim.Causal.Publication) (before : TreeReader) :
    Nat → Fin 3 → Nat → Bytes
  | 0, t, pos =>
      match pubLeafAddrAt pub t pos with
      | some a => a
      | none => []
  | l + 1, t, pos =>
      AspisRR.BlitzB2cW2.node
        (treeVal H pub before l t (2 * pos))
        (treeVal H pub before l t (2 * pos + 1))

theorem pubLeafAddrAt_eq_of_coherent (pub : PVSim.Causal.Publication)
    (hcoh : LeafCoherent pub) (t : Fin 3) (q : PVSim.Causal.QueryOpening8)
    (hq : q ∈ pub.openings) :
    pubLeafAddrAt pub t (opening q t).position =
      some (AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
        (opening q t).leaf.payload (opening q t).leaf.salt) := by
  unfold pubLeafAddrAt
  cases hf : pub.openings.find? (fun q' => decide ((opening q' t).position = (opening q t).position)) with
  | none =>
    exfalso
    have h1 : (fun q' => decide ((opening q' t).position = (opening q t).position)) q = true := by simp
    have h2 := List.find?_eq_none.mp hf q hq
    simp [h1] at h2
  | some q' =>
    have hmem' : q' ∈ pub.openings := List.mem_of_find?_eq_some hf
    have hpos' : (opening q' t).position = (opening q t).position := by
      have hp := List.find?_some hf; simp only [decide_eq_true_eq] at hp; exact hp
    have hleaf := hcoh q' hmem' q hq t hpos'
    exact congrArg some hleaf

theorem treeVal_eq_lookup_treeNodeAddr (H : Bytes → State) (pub : PVSim.Causal.Publication)
    (before : TreeReader) (hcoh : LeafCoherent pub)
    (t : Fin 3) (q : PVSim.Causal.QueryOpening8) (hq : q ∈ pub.openings) :
    ∀ l : Nat,
      treeVal H pub before l t ((opening q t).position / 2 ^ l) =
        H (treeNodeAddr H pub before l t ((opening q t).position / 2 ^ l)) := by
  intro l
  cases l with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one, treeVal, treeNodeAddr]
    rw [pubLeafAddrAt_eq_of_coherent pub hcoh t q hq]
  | succ m =>
    simp only [treeVal, treeNodeAddr]
    have hany : pub.openings.any (fun q' => decide ((opening q' t).position / 2 ^ (m + 1) =
        (opening q t).position / 2 ^ (m + 1))) = true :=
      List.any_eq_true.mpr ⟨q, hq, decide_eq_true rfl⟩
    rw [hany, if_pos rfl]

/-- Key locality theorem for `treeVal` under a point update `Function.update H a w`:
for any level `l ≤ k_tgt`, if `a` is avoided by every opened node `(t₀, h', pos₀)` with `h' ≤ l`
and `(t₀, h', pos₀) ≠ (t_tgt, k_tgt, pos_tgt)`, then `treeVal (Function.update H a w)` equals
`treeVal H` at every `(t', l, pos') ≠ (t_tgt, k_tgt, pos_tgt)`. -/
theorem treeVal_update_eq (H : Bytes → State) (pub : PVSim.Causal.Publication)
    (before : TreeReader) (a : Bytes) (w : State)
    (t_tgt : Fin 3) (k_tgt pos_tgt : Nat) :
    ∀ (l : Nat), l ≤ k_tgt →
      (∀ (h' : Nat), h' ≤ l → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
        q₀ ∈ pub.openings →
        (t₀, h', (opening q₀ t₀).position / 2 ^ h') ≠ (t_tgt, k_tgt, pos_tgt) →
        treeNodeAddr H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h') ≠ a) →
      ∀ (t' : Fin 3) (pos' : Nat),
        (t', l, pos') ≠ (t_tgt, k_tgt, pos_tgt) →
        treeVal (Function.update H a w) pub before l t' pos' =
          treeVal H pub before l t' pos' := by
  intro l
  induction l with
  | zero =>
    intro _ havoid t' pos' hne
    simp only [treeVal]
    cases hleaf : pubLeafAddrAt pub t' pos' with
    | none => rfl
    | some addr =>
      dsimp only
      unfold pubLeafAddrAt at hleaf
      cases hf : pub.openings.find? (fun q => decide ((opening q t').position = pos')) with
      | none => rw [hf] at hleaf; cases hleaf
      | some q₀ =>
        rw [hf] at hleaf
        have hq₀ : q₀ ∈ pub.openings := List.mem_of_find?_eq_some hf
        have hpos₀ : (opening q₀ t').position = pos' := by
          have hp := List.find?_some hf; simp only [decide_eq_true_eq] at hp; exact hp
        have hne' : (t', 0, (opening q₀ t').position / 2 ^ 0) ≠ (t_tgt, k_tgt, pos_tgt) := by
          simpa [hpos₀] using hne
        have ha_ne : treeNodeAddr H pub before 0 t' ((opening q₀ t').position / 2 ^ 0) ≠ a :=
          havoid 0 (Nat.le_refl 0) t' q₀ hq₀ hne'
        have haddr_eq : treeNodeAddr H pub before 0 t' ((opening q₀ t').position / 2 ^ 0) = addr := by
          simp only [treeNodeAddr, Nat.pow_zero, Nat.div_one, hpos₀]
          unfold pubLeafAddrAt
          rw [hf]
          exact Option.some.inj hleaf
        rw [haddr_eq] at ha_ne
        simp [Function.update, ha_ne]
  | succ m ih =>
    intro hmk havoid t' pos' hne
    have hmlt : m < k_tgt := Nat.lt_of_succ_le hmk
    have havoid_m :
        ∀ (h' : Nat), h' ≤ m → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
          q₀ ∈ pub.openings →
          (t₀, h', (opening q₀ t₀).position / 2 ^ h') ≠ (t_tgt, k_tgt, pos_tgt) →
          treeNodeAddr H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h') ≠ a :=
      fun h' hm => havoid h' (Nat.le_trans hm (Nat.le_succ m))
    simp only [treeVal]
    split_ifs with hany
    · obtain ⟨q₀, hq₀, hpos₀_dec⟩ := List.any_eq_true.mp hany
      have hpos₀ : (opening q₀ t').position / 2 ^ (m + 1) = pos' := by
        simp only [decide_eq_true_eq] at hpos₀_dec; exact hpos₀_dec
      have hl_ne : (t', m, 2 * pos') ≠ (t_tgt, k_tgt, pos_tgt) := by
        intro heq
        have : m = k_tgt := congrArg (fun x => x.2.1) heq
        omega
      have hr_ne : (t', m, 2 * pos' + 1) ≠ (t_tgt, k_tgt, pos_tgt) := by
        intro heq
        have : m = k_tgt := congrArg (fun x => x.2.1) heq
        omega
      have hlv := ih (Nat.le_of_lt hmlt) havoid_m t' (2 * pos') hl_ne
      have hrv := ih (Nat.le_of_lt hmlt) havoid_m t' (2 * pos' + 1) hr_ne
      rw [hlv, hrv]
      have hne' : (t', m + 1, (opening q₀ t').position / 2 ^ (m + 1)) ≠ (t_tgt, k_tgt, pos_tgt) := by
        simpa [hpos₀] using hne
      have ha_ne : treeNodeAddr H pub before (m + 1) t' ((opening q₀ t').position / 2 ^ (m + 1)) ≠ a :=
        havoid (m + 1) (Nat.le_refl _) t' q₀ hq₀ hne'
      rw [hpos₀] at ha_ne
      change Function.update H a w (treeNodeAddr H pub before (m + 1) t' pos') =
        H (treeNodeAddr H pub before (m + 1) t' pos')
      simp [Function.update, ha_ne]
    · rfl

/-- Agreement of `treeVal` under two oracles `O` and `H` up to level `l`, when `O` and `H`
agree on all opened node addresses at levels `≤ l`. -/
theorem treeVal_agree_up_to (O H : Bytes → State) (pub : PVSim.Causal.Publication)
    (before : TreeReader) :
    ∀ (l : Nat),
      (∀ (h' : Nat), h' ≤ l → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
        q₀ ∈ pub.openings →
        O (treeNodeAddr H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h')) =
        H (treeNodeAddr H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h'))) →
      ∀ (t' : Fin 3) (pos' : Nat),
        treeVal O pub before l t' pos' = treeVal H pub before l t' pos' := by
  intro l
  induction l with
  | zero =>
    intro hag t' pos'
    simp only [treeVal]
    cases hleaf : pubLeafAddrAt pub t' pos' with
    | none => rfl
    | some addr =>
      dsimp only
      unfold pubLeafAddrAt at hleaf
      cases hf : pub.openings.find? (fun q => decide ((opening q t').position = pos')) with
      | none => rw [hf] at hleaf; cases hleaf
      | some q₀ =>
        rw [hf] at hleaf
        have hq₀ : q₀ ∈ pub.openings := List.mem_of_find?_eq_some hf
        have hpos₀ : (opening q₀ t').position = pos' := by
          have hp := List.find?_some hf; simp only [decide_eq_true_eq] at hp; exact hp
        have haddr_eq : treeNodeAddr H pub before 0 t' ((opening q₀ t').position / 2 ^ 0) = addr := by
          simp only [treeNodeAddr, Nat.pow_zero, Nat.div_one, hpos₀]
          unfold pubLeafAddrAt
          rw [hf]
          exact Option.some.inj hleaf
        have h0 := hag 0 (Nat.le_refl 0) t' q₀ hq₀
        rwa [haddr_eq] at h0
  | succ m ih =>
    intro hag t' pos'
    have hag_m :
        ∀ (h' : Nat), h' ≤ m → ∀ (t₀ : Fin 3) (q₀ : PVSim.Causal.QueryOpening8),
          q₀ ∈ pub.openings →
          O (treeNodeAddr H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h')) =
          H (treeNodeAddr H pub before h' t₀ ((opening q₀ t₀).position / 2 ^ h')) :=
      fun h' hm => hag h' (Nat.le_trans hm (Nat.le_succ m))
    simp only [treeVal]
    split_ifs with hany
    · obtain ⟨q₀, hq₀, hpos₀_dec⟩ := List.any_eq_true.mp hany
      have hpos₀ : (opening q₀ t').position / 2 ^ (m + 1) = pos' := by
        simp only [decide_eq_true_eq] at hpos₀_dec; exact hpos₀_dec
      rw [ih hag_m t' (2 * pos'), ih hag_m t' (2 * pos' + 1)]
      have hm1 := hag (m + 1) (Nat.le_refl _) t' q₀ hq₀
      rw [hpos₀] at hm1
      exact hm1
    · rfl

end TreeVal

end AspisRR.Seam3.Provider

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Provider.counterexample_hStepRec_effective
#print axioms AspisRR.Seam3.Provider.counterexample_hStepRec_effective

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Provider.counterexample_hHitCover2_unguarded
#print axioms AspisRR.Seam3.Provider.counterexample_hHitCover2_unguarded

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Provider.counterexample_anchor_pubBytes_unseparated
#print axioms AspisRR.Seam3.Provider.counterexample_anchor_pubBytes_unseparated
