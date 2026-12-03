import RplRoot3Defs
import RplRoot3LeafFresh

/-! Discharging `hNodeFresh` under `lawInd` from `node_injective`, `card_State`,
and oracle uniformity on `uniformLaw (↥D → State)`:
1. `average_node_hit_single_le`: for fixed `(isLeft, sib, u)`, a uniform `w : State`
   satisfies `(if isLeft then node w sib else node sib w) = u` with probability `≤ 1 / 2^256`
   (by `node_injective` + `card_State`).
2. `average_node_hit_list_le`: union bound over a fixed list `R : List Bytes` gives
   `R.length / 2^256`.
3. `uniformLaw_fresh_node_hit_le`: for an adaptive campaign whose queried child address
   `addrOf table : ↥D`, sibling `sibOf table`, side `sideOf table`, and earlier patch list
   `patchesOf table` (`length ≤ M`) are invariant under `Function.update table (addrOf table) w`
   (i.e. `addrOf table` was not read or patched before), the involution
   `Φ(table, w) = (Function.update table (addrOf table) w, table (addrOf table))` on
   `(↥D → State) × State` proves `expectation (uniformLaw (↥D → State)) (indicator E) ≤ M / 2^256`.
4. `lawInd_nodeHit_bound`: union bound over the `3 * 22 * 17 = 1122` internal node slots
   of a call (3 trees × 22 paths × 17 levels below root) gives
   `1122 * ((calls * 120) / 2^256)` for `NodeHitAtD ∧ ¬ LeafHitAtD` under `lawInd`. -/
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

/-- Internal-node hit event for delivery-keyed `EarlierBelowRootPatchHitD`. -/
def NodeHitAtD
    {Draw : Type}
    (oracleOf : Draw → (Bytes → State))
    (shownByD : Draw → Nat → Prop)
    (installedBy : Draw → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : Draw → Nat → List (Bytes × State × Nat))
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (owner : Nat) (d : Draw) : Prop :=
  ∃ addr, shownByD d owner ∧ installedBy d owner addr ∧ rootShape addr ∧
    ∃ p ∈ (call d (oracleOf d) owner addr).ownPaths,
      ∃ l r : State,
        AspisRR.BlitzB2cW2.node l r ∈ p.reads AspisRR.BlitzB2cW2.node (call d (oracleOf d) owner addr).oracle ∧
        AspisRR.BlitzB2cW2.node l r ∈ (patchesBeforeCall d owner).map Prod.fst

/-- Per-target uniformity bound on `State`: by `node_injective` and `card_State`,
at most one `w : State` maps to a fixed target `u : Bytes` under `node w sib` or `node sib w`. -/
theorem average_node_hit_single_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (isLeft : Bool) (sib : State) (u : Bytes) :
    average (fun w : State =>
      indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u)) ≤
      1 / (2 : ℚ)^256 := by
  by_cases hex : ∃ w0 : State,
      (if isLeft then AspisRR.BlitzB2cW2.node w0 sib else AspisRR.BlitzB2cW2.node sib w0) = u
  · obtain ⟨w0, hw0⟩ := hex
    have hpt : ∀ w : State,
        indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u) ≤
        indicator (w = w0) := by
      intro w
      by_cases h : (if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u
      · have heq : w = w0 := by
          cases isLeft with
          | true =>
            simp only [ite_true] at h hw0
            exact (node_injective hBytesInj (h.trans hw0.symm)).1
          | false =>
            simp only [Bool.false_eq_true, ite_false] at h hw0
            exact (node_injective hBytesInj (h.trans hw0.symm)).2
        rw [ind_true h, ind_true heq]
      · simp only [indicator, h, ite_false]
        split_ifs <;> norm_num
    calc average (fun w : State =>
            indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u))
        ≤ average (fun w : State => indicator (w = w0)) := average_mono' _ _ hpt
      _ = 1 / (Fintype.card State : ℚ) := by
          unfold average indicator
          rw [Finset.sum_eq_single w0]
          · simp
          · intro w _ hw; simp [hw]
          · intro h; exact absurd (Finset.mem_univ w0) h
      _ = 1 / (2 : ℚ)^256 := by rw [card_State]; norm_num
  · have hzero : ∀ w : State,
        indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u) = 0 := by
      intro w
      have hn : ¬ ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u) :=
        fun h => hex ⟨w, h⟩
      simp [indicator, hn]
    simp only [hzero, average_const]
    positivity

/-- Fixed-list union bound on `State`: hitting any `u ∈ R` has probability `≤ R.length / 2^256`. -/
theorem average_node_hit_list_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (isLeft : Bool) (sib : State) (R : List Bytes) :
    average (fun w : State =>
      indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) ∈ R)) ≤
      (R.length : ℚ) / (2 : ℚ)^256 := by
  induction R with
  | nil =>
    have hzero : ∀ w : State,
        indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) ∈ ([] : List Bytes)) = 0 := by
      intro w; simp [indicator]
    simp only [hzero, average_const, List.length_nil, Nat.cast_zero, zero_div, le_refl]
  | cons u tl ih =>
    have hpt : ∀ w : State,
        indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) ∈ u :: tl) ≤
        indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u) +
        indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) ∈ tl) := by
      intro w
      simp only [List.mem_cons]
      by_cases h1 : (if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u
      · simp only [indicator, h1, true_or, ite_true]
        split_ifs <;> norm_num
      · by_cases h2 : (if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) ∈ tl
        · simp [indicator, h1, h2]
        · simp [indicator, h1, h2]
    calc average (fun w : State =>
            indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) ∈ u :: tl))
        ≤ average (fun w : State =>
            indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u) +
            indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) ∈ tl)) :=
          average_mono' _ _ hpt
      _ = average (fun w : State =>
            indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) = u)) +
          average (fun w : State =>
            indicator ((if isLeft then AspisRR.BlitzB2cW2.node w sib else AspisRR.BlitzB2cW2.node sib w) ∈ tl)) := by
          unfold average
          rw [Finset.sum_add_distrib, add_div]
      _ ≤ 1 / (2 : ℚ)^256 + (tl.length : ℚ) / (2 : ℚ)^256 :=
          add_le_add (average_node_hit_single_le hBytesInj isLeft sib u) ih
      _ = ((u :: tl).length : ℚ) / (2 : ℚ)^256 := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

private theorem sum_swap_invol {T S : Type} [Fintype T] [Fintype S]
    (swap : T × S → T × S) (hinv : Function.LeftInverse swap swap)
    (f : T → ℚ) :
    (∑ t : T, ∑ _s : S, f t) = (∑ t : T, ∑ s : S, f (swap (t, s)).1) := by
  let e : _root_.Equiv (T × S) (T × S) := ⟨swap, swap, hinv, hinv⟩
  calc (∑ t : T, ∑ _s : S, f t)
      = ∑ p : T × S, f p.1 := (Fintype.sum_prod_type (fun p : T × S => f p.1)).symm
    _ = ∑ p : T × S, f (e p).1 :=
        (Fintype.sum_equiv e (fun p => f (e p).1) (fun p => f p.1) (fun _ => rfl)).symm
    _ = ∑ t : T, ∑ s : S, f (swap (t, s)).1 := Fintype.sum_prod_type (fun p : T × S => f (e p).1)

/-- Adaptive oracle-uniformity theorem via involution bijection on `(↥D → State) × State`:
if `addrOf`, `sibOf`, `sideOf`, and `patchesOf` are invariant under updating the oracle table
at the uninspected child address `addrOf table`, then hitting `patchesOf table` (`length ≤ M`)
with `node (table (addrOf table)) (sibOf table)` (or reversed) has probability `≤ M / 2^256`. -/
theorem uniformLaw_fresh_node_hit_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (M : Nat)
    (E : (↥D → State) → Prop)
    (addrOf : (↥D → State) → ↥D)
    (sibOf : (↥D → State) → State)
    (sideOf : (↥D → State) → Bool)
    (patchesOf : (↥D → State) → List Bytes)
    (hLen : ∀ table, (patchesOf table).length ≤ M)
    (hAddrInv : ∀ table w, addrOf (Function.update table (addrOf table) w) = addrOf table)
    (hSibInv : ∀ table w, sibOf (Function.update table (addrOf table) w) = sibOf table)
    (hSideInv : ∀ table w, sideOf (Function.update table (addrOf table) w) = sideOf table)
    (hPatchInv : ∀ table w, patchesOf (Function.update table (addrOf table) w) = patchesOf table)
    (hHit : ∀ table, E table →
      (if sideOf table
       then AspisRR.BlitzB2cW2.node (table (addrOf table)) (sibOf table)
       else AspisRR.BlitzB2cW2.node (sibOf table) (table (addrOf table))) ∈ patchesOf table) :
    expectation (uniformLaw (↥D → State)) (fun table => indicator (E table)) ≤
      (M : ℚ) / (2 : ℚ)^256 := by
  let swap : (↥D → State) × State → (↥D → State) × State :=
    fun p => (Function.update p.1 (addrOf p.1) p.2, p.1 (addrOf p.1))
  have swap_invol : Function.LeftInverse swap swap := by
    intro ⟨table, w⟩
    dsimp only [swap]
    rw [hAddrInv table w]
    ext1
    · funext y
      by_cases hy : y = addrOf table
      · subst hy; simp [Function.update]
      · simp [Function.update, hy]
    · simp [Function.update]
  let e : _root_.Equiv ((↥D → State) × State) ((↥D → State) × State) :=
    { toFun := swap, invFun := swap, left_inv := swap_invol, right_inv := swap_invol }
  have hinner : ∀ table : ↥D → State,
      average (fun w : State => indicator (E (Function.update table (addrOf table) w))) ≤
        (M : ℚ) / (2 : ℚ)^256 := by
    intro table
    have hpt : ∀ w : State,
        indicator (E (Function.update table (addrOf table) w)) ≤
        indicator ((if sideOf table
          then AspisRR.BlitzB2cW2.node w (sibOf table)
          else AspisRR.BlitzB2cW2.node (sibOf table) w) ∈ patchesOf table) := by
      intro w
      by_cases he : E (Function.update table (addrOf table) w)
      · have hm := hHit (Function.update table (addrOf table) w) he
        rw [hAddrInv table w, hSibInv table w, hSideInv table w, hPatchInv table w,
          Function.update_self] at hm
        simp [indicator, he, hm]
      · simp only [indicator, he, ite_false]
        split_ifs <;> norm_num
    have hlen : ((patchesOf table).length : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast hLen table
    calc average (fun w : State => indicator (E (Function.update table (addrOf table) w)))
        ≤ average (fun w : State =>
            indicator ((if sideOf table
              then AspisRR.BlitzB2cW2.node w (sibOf table)
              else AspisRR.BlitzB2cW2.node (sibOf table) w) ∈ patchesOf table)) :=
          average_mono' _ _ hpt
      _ ≤ ((patchesOf table).length : ℚ) / (2 : ℚ)^256 :=
          average_node_hit_list_le hBytesInj (sideOf table) (sibOf table) (patchesOf table)
      _ ≤ (M : ℚ) / (2 : ℚ)^256 :=
          div_le_div_of_nonneg_right hlen (by positivity)
  have hcardS : (0 : ℚ) < (Fintype.card State : ℚ) := by rw [card_State]; positivity
  have hcardT : (0 : ℚ) < (Fintype.card (↥D → State) : ℚ) := by exact_mod_cast Fintype.card_pos
  have hsum_swap :
      (∑ table : ↥D → State, ∑ _w : State, indicator (E table)) =
      (∑ table : ↥D → State, ∑ w : State, indicator (E (Function.update table (addrOf table) w))) :=
    sum_swap_invol swap swap_invol (fun table => indicator (E table))
  have hsum_le :
      (∑ table : ↥D → State, ∑ w : State, indicator (E (Function.update table (addrOf table) w))) ≤
      (Fintype.card (↥D → State) : ℚ) * ((Fintype.card State : ℚ) * ((M : ℚ) / (2 : ℚ)^256)) := by
    have hrow : ∀ table : ↥D → State,
        (∑ w : State, indicator (E (Function.update table (addrOf table) w))) ≤
        (Fintype.card State : ℚ) * ((M : ℚ) / (2 : ℚ)^256) := by
      intro table
      have h := hinner table
      unfold average at h
      exact (div_le_iff₀ hcardS).mp h |>.trans_eq (mul_comm _ _)
    calc (∑ table : ↥D → State, ∑ w : State, indicator (E (Function.update table (addrOf table) w)))
        ≤ ∑ _table : ↥D → State, ((Fintype.card State : ℚ) * ((M : ℚ) / (2 : ℚ)^256)) :=
          Finset.sum_le_sum fun table _ => hrow table
      _ = (Fintype.card (↥D → State) : ℚ) * ((Fintype.card State : ℚ) * ((M : ℚ) / (2 : ℚ)^256)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hmul :
      (Fintype.card State : ℚ) * (∑ table : ↥D → State, indicator (E table)) ≤
      (Fintype.card State : ℚ) * ((Fintype.card (↥D → State) : ℚ) * ((M : ℚ) / (2 : ℚ)^256)) := by
    have hlhs : (Fintype.card State : ℚ) * (∑ table : ↥D → State, indicator (E table)) =
        ∑ table : ↥D → State, ∑ _w : State, indicator (E table) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro table _
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs, hsum_swap]
    linarith
  have hmain : (∑ table : ↥D → State, indicator (E table)) ≤
      (Fintype.card (↥D → State) : ℚ) * ((M : ℚ) / (2 : ℚ)^256) :=
    le_of_mul_le_mul_left hmul hcardS
  rw [expectation_uniform]
  unfold average
  exact (div_le_iff₀ hcardT).mpr (by linarith)

section NodeFresh
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Number of below-root internal node positions per call across all 3 trees:
3 trees × 22 opened paths × 17 internal levels = 1122. -/
def internalNodesPerCall : Nat := 3 * 22 * 17

/-- Discharge of `hNodeFresh` under `lawInd` (off `LeafHitAtD`):
each of the `1122` internal node slots of call `owner` hits the earlier patch list
(length `≤ calls * 120`) with probability `≤ (calls * 120) / 2^256` by `uniformLaw_fresh_node_hit_le`,
giving `1122 * ((calls * 120) / 2^256)` total. -/
theorem lawInd_nodeHit_bound
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50)
    (shownByD : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → Prop)
    (installedBy : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → List (Bytes × State × Nat))
    (call : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (owner : Fin calls)
    (slotHit : Fin internalNodesPerCall →
      HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop)
    (hSlotCover : ∀ d,
      NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
      ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
      ∃ slot : Fin internalNodesPerCall, slotHit slot d)
    (hSlotFresh : ∀ (slot : Fin internalNodesPerCall)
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
          slotHit slot (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
            D calls rest table real sim) →
          (if sideOf table
           then AspisRR.BlitzB2cW2.node (table (addrOf table)) (sibOf table)
           else AspisRR.BlitzB2cW2.node (sibOf table) (table (addrOf table))) ∈ patchesOf table)) :
    (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet).mass
      (fun d =>
        NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d ∧
        ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d) ≤
      (internalNodesPerCall : ℚ) * ((calls * 120 : ℚ) / (2 : ℚ)^256) := by
  have hslot_le : ∀ slot : Fin internalNodesPerCall,
      expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet)
        (fun d => indicator (slotHit slot d)) ≤
      (calls * 120 : ℚ) / (2 : ℚ)^256 := by
    intro slot
    rw [lawInd_expectation]
    have hcomm :
        expectation (uniformLaw (↥D → State)) (fun table =>
          expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun real =>
            expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun sim =>
              indicator (slotHit slot (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
                D calls rest table real sim))))) =
        expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun real =>
          expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun sim =>
            expectation (uniformLaw (↥D → State)) (fun table =>
              indicator (slotHit slot (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
                D calls rest table real sim))))) := by
      rw [expectation_comm]
      apply congrArg (expectation _)
      funext real
      exact expectation_comm _ _ _
    rw [hcomm]
    calc _ ≤ expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun _ =>
              expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun _ =>
                (calls * 120 : ℚ) / (2 : ℚ)^256)) := by
            apply ManySpend.FiniteLaw.expectation_mono; intro real
            apply ManySpend.FiniteLaw.expectation_mono; intro sim
            obtain ⟨addrOf, sibOf, sideOf, patchesOf, hLen, hA, hS, hSide, hP, hH⟩ :=
              hSlotFresh slot real sim
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using
              uniformLaw_fresh_node_hit_le hBytesInj D (calls * 120)
                (fun table => slotHit slot (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
                  D calls rest table real sim))
                addrOf sibOf sideOf patchesOf hLen hA hS hSide hP hH
      _ = (calls * 120 : ℚ) / (2 : ℚ)^256 := by simp only [expectation_const]
  rw [mass_expectation]
  have hcov : ∀ d,
      indicator (NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d ∧
        ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d) ≤
      ∑ slot : Fin internalNodesPerCall, indicator (slotHit slot d) := by
    intro d
    by_cases h : NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d ∧
        ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d
    · obtain ⟨slot, hslot⟩ := hSlotCover d h.1 h.2
      rw [ind_true h]
      calc (1 : ℚ) = indicator (slotHit slot d) := (ind_true hslot).symm
        _ ≤ ∑ s : Fin internalNodesPerCall, indicator (slotHit s d) :=
            Finset.single_le_sum (fun s _ => ind_nonneg (slotHit s d)) (Finset.mem_univ slot)
    · simp only [indicator, h, ite_false]
      exact Finset.sum_nonneg (fun s _ => ind_nonneg (slotHit s d))
  have hsum_eq : ∀ {T : Type} (xs : List (T × ℚ)) (f : Fin internalNodesPerCall → T → ℚ),
      listExpect xs (fun d => ∑ slot : Fin internalNodesPerCall, f slot d) =
      ∑ slot : Fin internalNodesPerCall, listExpect xs (f slot) := by
    intro T xs f
    induction xs with
    | nil => simp [listExpect]
    | cons hd tl ih =>
      calc listExpect (hd :: tl) (fun d => ∑ slot : Fin internalNodesPerCall, f slot d)
          = hd.2 * (∑ slot : Fin internalNodesPerCall, f slot hd.1) +
            listExpect tl (fun d => ∑ slot : Fin internalNodesPerCall, f slot d) := rfl
        _ = (∑ slot : Fin internalNodesPerCall, hd.2 * f slot hd.1) +
            (∑ slot : Fin internalNodesPerCall, listExpect tl (f slot)) := by
            rw [Finset.mul_sum, ih]
        _ = ∑ slot : Fin internalNodesPerCall, (hd.2 * f slot hd.1 + listExpect tl (f slot)) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ slot : Fin internalNodesPerCall, listExpect (hd :: tl) (f slot) := rfl
  calc expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet)
        (fun d => indicator (NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d ∧
          ¬ LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d))
      ≤ expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet)
          (fun d => ∑ slot : Fin internalNodesPerCall, indicator (slotHit slot d)) :=
        ManySpend.FiniteLaw.expectation_mono _ _ _ hcov
    _ = ∑ slot : Fin internalNodesPerCall,
          expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet)
            (fun d => indicator (slotHit slot d)) := hsum_eq _ _
    _ ≤ ∑ _slot : Fin internalNodesPerCall, ((calls * 120 : ℚ) / (2 : ℚ)^256) :=
        Finset.sum_le_sum fun slot _ => hslot_le slot
    _ = (internalNodesPerCall : ℚ) * ((calls * 120 : ℚ) / (2 : ℚ)^256) := by
        simp [Finset.sum_const, nsmul_eq_mul]

end NodeFresh

#print axioms average_node_hit_single_le
#print axioms average_node_hit_list_le
#print axioms uniformLaw_fresh_node_hit_le
#print axioms lawInd_nodeHit_bound
end ManySpend.Rpl.Root3
