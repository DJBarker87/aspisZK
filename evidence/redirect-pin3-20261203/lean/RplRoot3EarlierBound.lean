import RplRoot3Defs
import RplRoot3LeafFresh
import RplRoot3NodeFresh

/-! Final assembly of delivery-keyed `EarlierBelowRootPatchBoundD` under `lawInd`:
- `B4Formula3 calls = calls * ((calls * 120) * (1/2^186 + 107080/2^256) + 1122 * ((calls * 120) / 2^256))`,
  with `1122 = 3 * 22 * 17` (3 trees × 22 opened paths × 17 internal levels below root).
- Proves `law_mass_mono`, `law_mass_or_le`, `law_mass_fin_exists_le` directly for any `HonestCall.Law`.
- Proves `earlier_below_root_patch_boundD_lawInd` plugging in `lawInd_leafHit_bound` and
  `lawInd_nodeHit_bound` directly (discharging both `hLeafFresh` and `hNodeFresh`). -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace ManySpend.Rpl.Root3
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
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.PublicCampaign
open ManySpend.FiniteLaw ManySpend.SimFresh
open scoped BigOperators

/-- Final explicit formula for `B4` under delivery classification (`1122 = 3 * 22 * 17`). -/
def B4Formula3 (calls : Nat) : ℚ :=
  (calls : ℚ) *
    ((calls * 120 : ℚ) * epsPProved +
     (internalNodesPerCall : ℚ) * ((calls * 120 : ℚ) / (2 : ℚ)^256))

theorem B4Formula3_eq (calls : Nat) :
    B4Formula3 calls =
      (calls : ℚ) *
        ((calls * 120 : ℚ) * (1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256) +
         1122 * ((calls * 120 : ℚ) / (2 : ℚ)^256)) := by
  unfold B4Formula3 internalNodesPerCall
  rw [epsPProved_eq]
  norm_num

theorem law_mass_mono {T : Type} (L : Law T) (P Q : T → Prop) (h : ∀ d, P d → Q d) :
    L.mass P ≤ L.mass Q := by
  rw [mass_expectation, mass_expectation]
  apply ManySpend.FiniteLaw.expectation_mono
  intro d
  by_cases hp : P d
  · rw [ind_true hp, ind_true (h d hp)]
  · simp only [indicator, hp, ite_false]
    split_ifs <;> norm_num

private theorem listExpect_add {T : Type} (xs : List (T × ℚ)) (f g : T → ℚ) :
    listExpect xs (fun d => f d + g d) = listExpect xs f + listExpect xs g := by
  induction xs with
  | nil => simp [listExpect]
  | cons hd tl ih =>
    simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem law_mass_or_le {T : Type} (L : Law T) (P Q : T → Prop) :
    L.mass (fun d => P d ∨ Q d) ≤ L.mass P + L.mass Q := by
  rw [mass_expectation, mass_expectation, mass_expectation]
  have hpt : ∀ d, indicator (P d ∨ Q d) ≤ indicator (P d) + indicator (Q d) := by
    intro d
    by_cases hp : P d
    · simp only [indicator, hp, true_or, ite_true]
      split_ifs <;> norm_num
    · by_cases hq : Q d
      · simp [indicator, hp, hq]
      · simp [indicator, hp, hq]
  calc expectation L (fun d => indicator (P d ∨ Q d))
      ≤ expectation L (fun d => indicator (P d) + indicator (Q d)) :=
        ManySpend.FiniteLaw.expectation_mono L _ _ hpt
    _ = expectation L (fun d => indicator (P d)) + expectation L (fun d => indicator (Q d)) :=
        listExpect_add L.weights _ _

private theorem listExpect_fin_sum {T : Type} {n : Nat} (xs : List (T × ℚ)) (f : Fin n → T → ℚ) :
    listExpect xs (fun d => ∑ i : Fin n, f i d) = ∑ i : Fin n, listExpect xs (f i) := by
  induction xs with
  | nil => simp [listExpect]
  | cons hd tl ih =>
    calc listExpect (hd :: tl) (fun d => ∑ i : Fin n, f i d)
        = hd.2 * (∑ i : Fin n, f i hd.1) + listExpect tl (fun d => ∑ i : Fin n, f i d) := rfl
      _ = (∑ i : Fin n, hd.2 * f i hd.1) + (∑ i : Fin n, listExpect tl (f i)) := by
          rw [Finset.mul_sum, ih]
      _ = ∑ i : Fin n, (hd.2 * f i hd.1 + listExpect tl (f i)) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin n, listExpect (hd :: tl) (f i) := rfl

theorem law_mass_fin_exists_le {T : Type} {n : Nat} (L : Law T) (P : Fin n → T → Prop) :
    L.mass (fun d => ∃ i : Fin n, P i d) ≤ ∑ i : Fin n, L.mass (P i) := by
  rw [mass_expectation]
  have hpt : ∀ d, indicator (∃ i : Fin n, P i d) ≤ ∑ i : Fin n, indicator (P i d) := by
    intro d
    by_cases h : ∃ i : Fin n, P i d
    · obtain ⟨i, hi⟩ := h
      rw [ind_true ⟨i, hi⟩]
      calc (1 : ℚ) = indicator (P i d) := (ind_true hi).symm
        _ ≤ ∑ j : Fin n, indicator (P j d) :=
            Finset.single_le_sum (fun j _ => ind_nonneg (P j d)) (Finset.mem_univ i)
    · simp only [indicator, h, ite_false]
      exact Finset.sum_nonneg (fun j _ => ind_nonneg (P j d))
  calc expectation L (fun d => indicator (∃ i : Fin n, P i d))
      ≤ expectation L (fun d => ∑ i : Fin n, indicator (P i d)) :=
        ManySpend.FiniteLaw.expectation_mono L _ _ hpt
    _ = ∑ i : Fin n, expectation L (fun d => indicator (P i d)) := listExpect_fin_sum L.weights _
    _ = ∑ i : Fin n, L.mass (P i) := by
        apply Finset.sum_congr rfl; intro i _; exact (mass_expectation L (P i)).symm

section FinalBound
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Complete delivery-keyed `EarlierBelowRootPatchBoundD` under `lawInd`, with both
`hLeafFresh` (discharged via `lawInd_leafHit_bound` from `simFresh_raw`) and
`hNodeFresh` (discharged via `lawInd_nodeHit_bound` from `node_injective` +
`uniformLaw_fresh_node_hit_le`) plugged in. -/
theorem earlier_below_root_patch_boundD_lawInd
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (hN : NonceAtom wallet)
    (shownByD : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → Prop)
    (installedBy : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → List (Bytes × State × Nat))
    (call : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hCallsBelow : ∀ d owner, shownByD d owner → owner < calls)
    (viewOf : Fin calls → (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → PublicView)
    (digOf : Fin calls → (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → State)
    (earlierPatchesOf : Fin calls → (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → List Bytes)
    (hPatchLen : ∀ owner table real simRest, (earlierPatchesOf owner table real simRest).length ≤ calls * 120)
    (hOwnerCausal : ∀ owner table real simRest seed addr,
      let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        D calls rest table real (replaceSeed simRest owner seed)
      shownByD d owner.val →
      installedBy d owner.val addr →
      rootShape addr →
      (patchesBeforeCall d owner.val).map Prod.fst = earlierPatchesOf owner table real simRest ∧
      ∃ j pub replay s t,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 (viewOf owner table real simRest) seed.simCoins (digOf owner table real simRest) id seed.publicTape
          = .inr (some (j, pub, replay)) ∧
        call d d.oracle owner.val addr =
          rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
            seed.publicTape j pub d.oracle s t)
    (slotHit : Fin calls → Fin internalNodesPerCall →
      HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop)
    (hSlotCover : ∀ (owner : Fin calls) d,
      NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
      ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
      ∃ slot : Fin internalNodesPerCall, slotHit owner slot d)
    (hSlotFresh : ∀ (owner : Fin calls) (slot : Fin internalNodesPerCall)
      (real sim : Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint),
      ∃ (addrOf : (↥D → State) → ↥D)
        (sibOf : (↥D → State) → State)
        (sideOf : (↥D → State) → Bool)
        (patchesOf : (↥D → State) → List Bytes),
        (∀ table, (patchesOf table).length ≤ calls * 120) ∧
        (∀ table w, addrOf (Function.update table (addrOf table) w) = addrOf table) ∧
        (∀ table w, sibOf (Function.update table (addrOf table) w) = sibOf table) ∧
        (∀ table w, sideOf (Function.update table (addrOf table) w) = sideOf table) ∧
        (∀ table w, patchesOf (Function.update table (addrOf table) w) = patchesOf table) ∧
        (∀ table,
          slotHit owner slot (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
            D calls rest table real sim) →
          (if sideOf table
           then AspisRR.BlitzB2cW2.node (table (addrOf table)) (sibOf table)
           else AspisRR.BlitzB2cW2.node (sibOf table) (table (addrOf table))) ∈ patchesOf table)) :
    EarlierBelowRootPatchBoundD HonestCall.Draw.oracle
      (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet).mass
      shownByD installedBy rootShape patchesBeforeCall call (B4Formula3 calls) := by
  let L := lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet
  unfold EarlierBelowRootPatchBoundD
  have hcov : ∀ d,
      EarlierBelowRootPatchHitD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call d →
      ∃ i : Fin calls,
        LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d ∨
        (NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d ∧
         ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d) := by
    intro d ⟨owner, addr, hshown, hinst, hroot, hnot⟩
    have hlt : owner < calls := hCallsBelow d owner hshown
    simp only [NoEarlierBelowRootPatch, not_forall] at hnot
    obtain ⟨p, hp, a, ha, hne⟩ := hnot
    have hmem : a ∈ (patchesBeforeCall d owner).map Prod.fst :=
      mem_map_fst_of_findPatch_ne_none _ a hne
    by_cases hleaf_any : LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner d
    · exact ⟨⟨owner, hlt⟩, Or.inl hleaf_any⟩
    · rcases reads_leaf_or_node (call d d.oracle owner addr).oracle p a ha with hleaf | ⟨l, r, hnode⟩
      · exact absurd ⟨addr, hshown, hinst, hroot, p, hp, by rwa [← hleaf]⟩ hleaf_any
      · refine ⟨⟨owner, hlt⟩, Or.inr ⟨⟨addr, hshown, hinst, hroot, p, hp, l, r, ?_, ?_⟩, hleaf_any⟩⟩
        · rwa [← hnode]
        · rwa [← hnode]
  calc L.mass (fun d => EarlierBelowRootPatchHitD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call d)
      ≤ L.mass (fun d => ∃ i : Fin calls,
          LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d ∨
          (NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d ∧
           ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d)) :=
        law_mass_mono L _ _ hcov
    _ ≤ ∑ i : Fin calls, L.mass (fun d =>
          LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d ∨
          (NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d ∧
           ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d)) :=
        law_mass_fin_exists_le L _
    _ ≤ ∑ i : Fin calls,
          (L.mass (LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val) +
           L.mass (fun d =>
             NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d ∧
             ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d)) :=
        Finset.sum_le_sum fun i _ => law_mass_or_le L _ _
    _ ≤ ∑ _i : Fin calls,
          ((calls * 120 : ℚ) * epsPProved +
           (internalNodesPerCall : ℚ) * ((calls * 120 : ℚ) / (2 : ℚ)^256)) := by
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add
          (lawInd_leafHit_bound pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 D calls rest wallet hN shownByD installedBy rootShape
            patchesBeforeCall call i (viewOf i) (digOf i) (earlierPatchesOf i)
            (hPatchLen i) (hOwnerCausal i))
          (lawInd_nodeHit_bound pivot g base words layout tower ext terminal queryPoint foldPoint
            hBytesInj D calls rest wallet shownByD installedBy rootShape patchesBeforeCall call i
            (slotHit i) (hSlotCover i) (hSlotFresh i))
    _ = B4Formula3 calls := by
        simp [B4Formula3, Finset.sum_const, nsmul_eq_mul]; ring

end FinalBound

#print axioms B4Formula3_eq
#print axioms law_mass_mono
#print axioms law_mass_or_le
#print axioms law_mass_fin_exists_le
#print axioms earlier_below_root_patch_boundD_lawInd
end ManySpend.Rpl.Root3
