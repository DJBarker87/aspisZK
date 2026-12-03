import RplB4Defs

/-! Probabilistic bounds for adaptive `SlotStale` (by induction on height) and
off-`SlotStale` internal node hits, replacing the false pointwise `hSlotFresh`:
1. `uniformLaw_fresh_node_hit_cond_le`: conditional involution theorem on `(↥D → State) × State`
   requiring update-invariance ONLY on `{table | Fresh table}`.
2. `uniformLaw_levelStale_step_le`: one height step (`k → k + 1`) bounded by
   `66 * ((Nr + calls * P + 1122) / 2^256)` under `AdaptiveSound` (explicit carrier cover on `D`).
3. `uniformLaw_slotStale_le`: induction on height `0 .. 16` giving
   `Pr[SlotStale] ≤ Pr[LevelStale 0] + 1056 * ((Nr + calls * P + 1122) / 2^256)`.
4. `uniformLaw_offStale_nodeHit_le`: off `SlotStale`, internal node hits on earlier patches
   have probability `≤ 1122 * ((calls * P) / 2^256)`.
5. `average_distinct_coord_eq_le` and `seedLaw_coord_coll_le`: level-0 leaf self-collision bound
   `≤ (8 * 66 * 66) / 2^256 ≤ 66 * ((Nr + calls * P + 1122) / 2^256)`. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace ManySpend.Rpl.B4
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
open ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.Rpl.Root3
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.PublicCampaign
open ManySpend.FiniteLaw ManySpend.SimFresh
open scoped BigOperators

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

/-- Conditional adaptive oracle-uniformity theorem via piecewise involution on `(↥D → State) × State`:
update-invariance is required ONLY when `Fresh table` holds (no global pointwise invariance). -/
theorem uniformLaw_fresh_node_hit_cond_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (M : Nat)
    (Fresh E : (↥D → State) → Prop)
    (addrOf : (↥D → State) → ↥D)
    (sibOf : (↥D → State) → State)
    (sideOf : (↥D → State) → Bool)
    (targetOf : (↥D → State) → List Bytes)
    (hLen : ∀ table, Fresh table → (targetOf table).length ≤ M)
    (hFreshInv : ∀ table w, Fresh table → Fresh (Function.update table (addrOf table) w))
    (hAddrInv : ∀ table w, Fresh table → addrOf (Function.update table (addrOf table) w) = addrOf table)
    (hSibInv : ∀ table w, Fresh table → sibOf (Function.update table (addrOf table) w) = sibOf table)
    (hSideInv : ∀ table w, Fresh table → sideOf (Function.update table (addrOf table) w) = sideOf table)
    (hTargetInv : ∀ table w, Fresh table → targetOf (Function.update table (addrOf table) w) = targetOf table)
    (hHit : ∀ table, Fresh table → E table →
      (if sideOf table
       then AspisRR.BlitzB2cW2.node (table (addrOf table)) (sibOf table)
       else AspisRR.BlitzB2cW2.node (sibOf table) (table (addrOf table))) ∈ targetOf table) :
    expectation (uniformLaw (↥D → State)) (fun table => indicator (Fresh table ∧ E table)) ≤
      (M : ℚ) / (2 : ℚ)^256 := by
  let swap : (↥D → State) × State → (↥D → State) × State :=
    fun p => if Fresh p.1 then (Function.update p.1 (addrOf p.1) p.2, p.1 (addrOf p.1)) else p
  have swap_invol : Function.LeftInverse swap swap := by
    intro ⟨table, w⟩
    dsimp only [swap]
    by_cases hf : Fresh table
    · simp only [hf, ite_true]
      have hf' := hFreshInv table w hf
      have ha' := hAddrInv table w hf
      simp only [hf', ite_true, ha']
      ext1
      · funext y
        by_cases hy : y = addrOf table
        · subst hy; simp [Function.update]
        · simp [Function.update, hy]
      · simp [Function.update]
    · simp only [hf, ite_false]
  have hinner : ∀ table : ↥D → State,
      average (fun w : State => indicator (Fresh (swap (table, w)).1 ∧ E (swap (table, w)).1)) ≤
        (M : ℚ) / (2 : ℚ)^256 := by
    intro table
    by_cases hf : Fresh table
    · have hswap : ∀ w : State, (swap (table, w)).1 = Function.update table (addrOf table) w := by
        intro w; simp [swap, hf]
      have hpt : ∀ w : State,
          indicator (Fresh (swap (table, w)).1 ∧ E (swap (table, w)).1) ≤
          indicator ((if sideOf table
            then AspisRR.BlitzB2cW2.node w (sibOf table)
            else AspisRR.BlitzB2cW2.node (sibOf table) w) ∈ targetOf table) := by
        intro w
        rw [hswap w]
        by_cases he : Fresh (Function.update table (addrOf table) w) ∧ E (Function.update table (addrOf table) w)
        · have hm := hHit (Function.update table (addrOf table) w) he.1 he.2
          rw [hAddrInv table w hf, hSibInv table w hf, hSideInv table w hf, hTargetInv table w hf,
            Function.update_self] at hm
          simp [indicator, he, hm]
        · simp only [indicator, he, ite_false]
          split_ifs <;> norm_num
      have hlen : ((targetOf table).length : ℚ) ≤ (M : ℚ) := by
        exact_mod_cast hLen table hf
      calc average (fun w : State => indicator (Fresh (swap (table, w)).1 ∧ E (swap (table, w)).1))
          ≤ average (fun w : State =>
              indicator ((if sideOf table
                then AspisRR.BlitzB2cW2.node w (sibOf table)
                else AspisRR.BlitzB2cW2.node (sibOf table) w) ∈ targetOf table)) :=
            average_mono' _ _ hpt
        _ ≤ ((targetOf table).length : ℚ) / (2 : ℚ)^256 :=
            average_node_hit_list_le hBytesInj (sideOf table) (sibOf table) (targetOf table)
        _ ≤ (M : ℚ) / (2 : ℚ)^256 :=
            div_le_div_of_nonneg_right hlen (by positivity)
    · have hzero : ∀ w : State,
          indicator (Fresh (swap (table, w)).1 ∧ E (swap (table, w)).1) = 0 := by
        intro w
        have hsw : (swap (table, w)).1 = table := by simp [swap, hf]
        rw [hsw]
        simp [indicator, hf]
      simp only [hzero, average_const]
      positivity
  have hcardS : (0 : ℚ) < (Fintype.card State : ℚ) := by rw [card_State]; positivity
  have hcardT : (0 : ℚ) < (Fintype.card (↥D → State) : ℚ) := by exact_mod_cast Fintype.card_pos
  have hsum_swap :
      (∑ table : ↥D → State, ∑ _w : State, indicator (Fresh table ∧ E table)) =
      (∑ table : ↥D → State, ∑ w : State, indicator (Fresh (swap (table, w)).1 ∧ E (swap (table, w)).1)) :=
    sum_swap_invol swap swap_invol (fun table => indicator (Fresh table ∧ E table))
  have hsum_le :
      (∑ table : ↥D → State, ∑ w : State, indicator (Fresh (swap (table, w)).1 ∧ E (swap (table, w)).1)) ≤
      (Fintype.card (↥D → State) : ℚ) * ((Fintype.card State : ℚ) * ((M : ℚ) / (2 : ℚ)^256)) := by
    have hrow : ∀ table : ↥D → State,
        (∑ w : State, indicator (Fresh (swap (table, w)).1 ∧ E (swap (table, w)).1)) ≤
        (Fintype.card State : ℚ) * ((M : ℚ) / (2 : ℚ)^256) := by
      intro table
      have h := hinner table
      unfold average at h
      exact (div_le_iff₀ hcardS).mp h |>.trans_eq (mul_comm _ _)
    calc (∑ table : ↥D → State, ∑ w : State, indicator (Fresh (swap (table, w)).1 ∧ E (swap (table, w)).1))
        ≤ ∑ _table : ↥D → State, ((Fintype.card State : ℚ) * ((M : ℚ) / (2 : ℚ)^256)) :=
          Finset.sum_le_sum fun table _ => hrow table
      _ = (Fintype.card (↥D → State) : ℚ) * ((Fintype.card State : ℚ) * ((M : ℚ) / (2 : ℚ)^256)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hmul :
      (Fintype.card State : ℚ) * (∑ table : ↥D → State, indicator (Fresh table ∧ E table)) ≤
      (Fintype.card State : ℚ) * ((Fintype.card (↥D → State) : ℚ) * ((M : ℚ) / (2 : ℚ)^256)) := by
    have hlhs : (Fintype.card State : ℚ) * (∑ table : ↥D → State, indicator (Fresh table ∧ E table)) =
        ∑ table : ↥D → State, ∑ _w : State, indicator (Fresh table ∧ E table) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro table _
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs, hsum_swap]
    linarith
  have hmain : (∑ table : ↥D → State, indicator (Fresh table ∧ E table)) ≤
      (Fintype.card (↥D → State) : ℚ) * ((M : ℚ) / (2 : ℚ)^256) :=
    le_of_mul_le_mul_left hmul hcardS
  rw [expectation_uniform]
  unfold average
  exact (div_le_iff₀ hcardT).mpr (by linarith)

/-- Structural and adaptive non-query invariance properties of a call's slot system
for a fixed `(real, sim)` under `table : ↥D → State`.
Every field holds for an adaptive sequential campaign (including one that reads node
addresses before the call) provided `D` covers all child addresses of the call. -/
structure AdaptiveSound {D : Finset Bytes} (Nr calls P : Nat) (defaultState : State)
    (S : CallSlotSystem D) : Prop where
  /-- Carrier cover on `D`: every child address queried by the call lies in `D`. -/
  hCarrier : ∀ table p h, S.childAddr table p h ∈ D
  /-- Prior oracle reads before the call are bounded by `Nr`. -/
  hPriorLen : ∀ table, (S.priorReads table).length ≤ Nr
  /-- Earlier installed patches before the call are bounded by `calls * P`. -/
  hPatchLen : ∀ table, (S.earlierPatches table).length ≤ calls * P
  /-- Height recursion: level `k + 1` child address is the level `k` node address. -/
  hStepRec : ∀ table p (k : Nat) (hk : k + 1 < levelsPerCall),
    S.childAddr table p ⟨k + 1, hk⟩ = S.nodeAddrAt defaultState table p ⟨k, by omega⟩
  /-- Tree parent uniqueness: distinct parent slots at level `k + 1` have distinct child slots at level `k`. -/
  hParentSlotId : ∀ table p p' (k : Nat) (hk : k + 1 < levelsPerCall),
    S.slotId table p ⟨k + 1, hk⟩ ≠ S.slotId table p' ⟨k + 1, hk⟩ →
    S.slotId table p ⟨k, by omega⟩ ≠ S.slotId table p' ⟨k, by omega⟩
  /-- Adaptive non-query invariance: when all slots up to level `k` are fresh (`FreshUpTo S table k`),
  updating `table` at `S.childAddr table p k` leaves the prior prefix (`priorReads`, `earlierPatches`),
  slot identities, all level-`≤ k` child addresses, and the siblings/sides of `p` and all non-sibling
  peers at level `k` unchanged. -/
  hFreshUpdate : ∀ (table : ↥D → State) (w : State) (p : Fin pathsPerCall) (k : Fin levelsPerCall),
    FreshUpTo S table k.val →
    let a : ↥D := ⟨S.childAddr table p k, hCarrier table p k⟩
    let t' := Function.update table a w
    S.priorReads t' = S.priorReads table ∧
    S.earlierPatches t' = S.earlierPatches table ∧
    (∀ p' h', S.slotId t' p' h' = S.slotId table p' h') ∧
    (∀ p' (h' : Fin levelsPerCall), h'.val ≤ k.val → S.childAddr t' p' h' = S.childAddr table p' h') ∧
    S.sib t' p k = S.sib table p k ∧
    S.side t' p k = S.side table p k ∧
    (∀ (hk1 : k.val + 1 < levelsPerCall) (p' : Fin pathsPerCall),
      S.slotId table p' ⟨k.val + 1, hk1⟩ ≠ S.slotId table p ⟨k.val + 1, hk1⟩ →
      S.sib t' p' k = S.sib table p' k ∧ S.side t' p' k = S.side table p' k)

/-- All child addresses at levels `≤ k` of the call. -/
def lowerAddrs {D : Finset Bytes} (S : CallSlotSystem D) (table : ↥D → State) (k : Nat) : List Bytes :=
  (List.finRange levelsPerCall).flatMap fun h =>
    if h.val ≤ k then (List.finRange pathsPerCall).map fun p' => S.childAddr table p' h else []

/-- All level-`k` node addresses of peer paths `p'` whose level-`k+1` parent slot differs from `p`'s. -/
def peerNodeAddrs {D : Finset Bytes} (S : CallSlotSystem D) (defaultState : State)
    (table : ↥D → State) (p : Fin pathsPerCall) (k : Fin levelsPerCall)
    (hk1 : k.val + 1 < levelsPerCall) : List Bytes :=
  (List.finRange pathsPerCall).filterMap fun p' =>
    if S.slotId table p' ⟨k.val + 1, hk1⟩ ≠ S.slotId table p ⟨k.val + 1, hk1⟩
    then some (S.nodeAddrAt defaultState table p' k)
    else none

/-- Full target list that `nodeAddrAt p k` must avoid for level `k + 1` to stay fresh. -/
def stepTargets {D : Finset Bytes} (S : CallSlotSystem D) (defaultState : State)
    (table : ↥D → State) (p : Fin pathsPerCall) (k : Fin levelsPerCall)
    (hk1 : k.val + 1 < levelsPerCall) : List Bytes :=
  S.priorSeen table ++ lowerAddrs S table k.val ++ peerNodeAddrs S defaultState table p k hk1

private theorem finRange_le_sum_le (n k c : Nat) :
    ((List.finRange n).map (fun h : Fin n => if h.val ≤ k then c else 0)).sum ≤ (k + 1) * c := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hprev : ((List.finRange m).map (fun i : Fin m =>
        if (Fin.castSucc i).val ≤ k then c else 0)).sum =
        ((List.finRange m).map (fun i : Fin m => if i.val ≤ k then c else 0)).sum := rfl
    rw [List.map_map]
    change ((List.finRange m).map (fun i : Fin m => if i.val ≤ k then c else 0)).sum +
      (if m ≤ k then c else 0) ≤ (k + 1) * c
    by_cases hmk : m ≤ k
    · have hall : ((List.finRange m).map (fun i : Fin m => if i.val ≤ k then c else 0)).sum = m * c := by
        have hmap : (List.finRange m).map (fun i : Fin m => if i.val ≤ k then c else 0) =
            List.replicate m c := by
          apply List.ext_getElem
          · simp [List.length_finRange]
          · intro j hj1 hj2
            simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
            have : j ≤ k := by
              rw [List.length_map, List.length_finRange] at hj1
              omega
            simp [this]
        rw [hmap, List.sum_replicate, smul_eq_mul]
      rw [hall, if_pos hmk]
      have h1 : m * c + c = (m + 1) * c := by ring
      rw [h1]
      exact Nat.mul_le_mul_right c (Nat.succ_le_succ hmk)
    · rw [if_neg hmk, add_zero]
      exact ih

private theorem lowerAddrs_length_le {D : Finset Bytes} (S : CallSlotSystem D)
    (table : ↥D → State) (k : Nat) (_hk : k < levelsPerCall) :
    (lowerAddrs S table k).length ≤ (k + 1) * pathsPerCall := by
  unfold lowerAddrs
  rw [List.length_flatMap]
  have hmap : ∀ h : Fin levelsPerCall,
      (if h.val ≤ k then (List.finRange pathsPerCall).map (fun p' => S.childAddr table p' h) else []).length =
      if h.val ≤ k then pathsPerCall else 0 := by
    intro h
    split_ifs <;> simp [List.length_finRange]
  simp only [hmap]
  exact finRange_le_sum_le levelsPerCall k pathsPerCall

private theorem peerNodeAddrs_length_le {D : Finset Bytes} (S : CallSlotSystem D)
    (defaultState : State) (table : ↥D → State) (p : Fin pathsPerCall)
    (k : Fin levelsPerCall) (hk1 : k.val + 1 < levelsPerCall) :
    (peerNodeAddrs S defaultState table p k hk1).length ≤ pathsPerCall := by
  unfold peerNodeAddrs
  calc ((List.finRange pathsPerCall).filterMap _).length
      ≤ (List.finRange pathsPerCall).length := List.length_filterMap_le _ _
    _ = pathsPerCall := List.length_finRange

private theorem stepTargets_length_le {D : Finset Bytes} {Nr calls P : Nat}
    {defaultState : State} {S : CallSlotSystem D}
    (hA : AdaptiveSound Nr calls P defaultState S)
    (table : ↥D → State) (p : Fin pathsPerCall)
    (k : Fin levelsPerCall) (hk1 : k.val + 1 < levelsPerCall) :
    (stepTargets S defaultState table p k hk1).length ≤ Nr + calls * P + internalNodesPerCall := by
  unfold stepTargets CallSlotSystem.priorSeen
  rw [List.length_append, List.length_append, List.length_append]
  have h1 := hA.hPriorLen table
  have h2 := hA.hPatchLen table
  have h3 := lowerAddrs_length_le S table k.val k.isLt
  have h4 := peerNodeAddrs_length_le S defaultState table p k hk1
  have h5 : (k.val + 1) * pathsPerCall + pathsPerCall ≤ internalNodesPerCall := by
    have hk2 : k.val + 2 ≤ levelsPerCall := hk1
    calc (k.val + 1) * pathsPerCall + pathsPerCall
        = (k.val + 2) * pathsPerCall := by ring
      _ ≤ levelsPerCall * pathsPerCall := Nat.mul_le_mul_right pathsPerCall hk2
      _ = internalNodesPerCall := by unfold levelsPerCall pathsPerCall internalNodesPerCall; decide
  omega

private theorem freshUpTo_update {D : Finset Bytes} {Nr calls P : Nat}
    {defaultState : State} {S : CallSlotSystem D}
    (hA : AdaptiveSound Nr calls P defaultState S)
    (table : ↥D → State) (w : State) (p : Fin pathsPerCall) (k : Fin levelsPerCall)
    (hf : FreshUpTo S table k.val) :
    FreshUpTo S (Function.update table ⟨S.childAddr table p k, hA.hCarrier table p k⟩ w) k.val := by
  have hu := hA.hFreshUpdate table w p k hf
  obtain ⟨hpr, hpa, hsid, hch, _, _, _⟩ := hu
  intro ⟨j, hjk, hj⟩
  apply hf
  refine ⟨j, hjk, ?_⟩
  rcases hj with ⟨p1, h1, rfl, hmem⟩ | ⟨p1, h1, rfl, p2, h2, hle, hne, heq⟩
  · left
    refine ⟨p1, h1, rfl, ?_⟩
    unfold CallSlotSystem.priorSeen at hmem ⊢
    rw [hpr, hpa, hch p1 h1 hjk] at hmem
    exact hmem
  · right
    refine ⟨p1, h1, rfl, p2, h2, hle, ?_, ?_⟩
    · rw [hsid p1 h1, hsid p2 h2] at hne; exact hne
    · rw [hch p1 h1 hjk, hch p2 h2 (le_trans hle hjk)] at heq; exact heq

private theorem stepTargets_update {D : Finset Bytes} {Nr calls P : Nat}
    {defaultState : State} {S : CallSlotSystem D}
    (hA : AdaptiveSound Nr calls P defaultState S)
    (table : ↥D → State) (w : State) (p : Fin pathsPerCall)
    (k : Fin levelsPerCall) (hk1 : k.val + 1 < levelsPerCall)
    (hf : FreshUpTo S table k.val) :
    stepTargets S defaultState (Function.update table ⟨S.childAddr table p k, hA.hCarrier table p k⟩ w) p k hk1 =
    stepTargets S defaultState table p k hk1 := by
  let a : ↥D := ⟨S.childAddr table p k, hA.hCarrier table p k⟩
  let t' := Function.update table a w
  have hu := hA.hFreshUpdate table w p k hf
  obtain ⟨hpr, hpa, hsid, hch, _, _, hpeer⟩ := hu
  unfold stepTargets
  have h1 : S.priorSeen t' = S.priorSeen table := by
    unfold CallSlotSystem.priorSeen; rw [hpr, hpa]
  have h2 : lowerAddrs S t' k.val = lowerAddrs S table k.val := by
    unfold lowerAddrs
    congr 1; funext h
    by_cases hle : h.val ≤ k.val
    · simp only [hle, ite_true]
      congr 1; funext p'; exact hch p' h hle
    · simp [hle]
  have h3 : peerNodeAddrs S defaultState t' p k hk1 = peerNodeAddrs S defaultState table p k hk1 := by
    unfold peerNodeAddrs
    congr 1; funext p'
    rw [hsid p' ⟨k.val + 1, hk1⟩, hsid p ⟨k.val + 1, hk1⟩]
    by_cases hne : S.slotId table p' ⟨k.val + 1, hk1⟩ ≠ S.slotId table p ⟨k.val + 1, hk1⟩
    · rw [if_pos hne, if_pos hne]
      congr 1
      have hne_k : S.slotId table p' k ≠ S.slotId table p k :=
        hA.hParentSlotId table p' p k.val hk1 hne
      have haddr_ne : S.childAddr table p' k ≠ S.childAddr table p k := by
        intro heq
        exact hf ⟨k.val, le_refl _, Or.inr ⟨p', k, rfl, p, k, le_refl _, hne_k, heq⟩⟩
      have ⟨hsib, hside⟩ := hpeer hk1 p' hne
      unfold CallSlotSystem.nodeAddrAt tableLookup
      rw [hch p' k (le_refl _), hsib, hside]
      have hmemD : S.childAddr table p' k ∈ D := hA.hCarrier table p' k
      simp only [hmemD, dite_true]
      have hsub_ne : (⟨S.childAddr table p' k, hmemD⟩ : ↥D) ≠ a := by
        intro hsub; exact haddr_ne (congrArg Subtype.val hsub)
      dsimp only [t']
      rw [Function.update_of_ne hsub_ne]
    · simp [hne]
  rw [h1, h2, h3]

/-- One height step (`k → k + 1`): given freshness up to level `k`, the probability that
level `k + 1` becomes stale is at most `66 * ((Nr + calls * P + 1122) / 2^256)`. -/
theorem uniformLaw_levelStale_step_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    {D : Finset Bytes} {Nr calls P : Nat} {defaultState : State}
    {S : CallSlotSystem D} (hA : AdaptiveSound Nr calls P defaultState S)
    (k : Nat) (hk1 : k + 1 < levelsPerCall) :
    expectation (uniformLaw (↥D → State))
      (fun table => indicator (FreshUpTo S table k ∧ LevelStale S table (k + 1))) ≤
      (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
  let kf : Fin levelsPerCall := ⟨k, by omega⟩
  let kf1 : Fin levelsPerCall := ⟨k + 1, hk1⟩
  let slotBad : Fin pathsPerCall → (↥D → State) → Prop := fun p table =>
    S.childAddr table p kf1 ∈ stepTargets S defaultState table p kf hk1
  have hcov : ∀ table,
      (FreshUpTo S table k ∧ LevelStale S table (k + 1)) →
      ∃ p : Fin pathsPerCall, FreshUpTo S table k ∧ slotBad p table := by
    intro table ⟨hf, hst⟩
    rcases hst with ⟨p, h, hh, hmem⟩ | ⟨p, h, hh, p', h', hle, hne, heq⟩
    · have hh' : h = kf1 := Fin.ext hh
      subst hh'
      refine ⟨p, hf, ?_⟩
      unfold slotBad stepTargets
      simp [List.mem_append, hmem]
    · have hh' : h = kf1 := Fin.ext hh
      subst hh'
      refine ⟨p, hf, ?_⟩
      unfold slotBad stepTargets
      by_cases hlt : h'.val ≤ k
      · have hmem_low : S.childAddr table p' h' ∈ lowerAddrs S table kf.val := by
          unfold lowerAddrs
          exact List.mem_flatMap.mpr ⟨h', List.mem_finRange h', by
            simp only [kf, hlt, ite_true]
            exact List.mem_map.mpr ⟨p', List.mem_finRange p', rfl⟩⟩
        rw [heq]
        exact List.mem_append_left _ (List.mem_append_right _ hmem_low)
      · have heqh' : h' = kf1 := Fin.ext (by omega)
        subst heqh'
        have hmem_peer : S.nodeAddrAt defaultState table p' kf ∈ peerNodeAddrs S defaultState table p kf hk1 := by
          unfold peerNodeAddrs
          refine List.mem_filterMap.mpr ⟨p', List.mem_finRange p', ?_⟩
          have hne' : S.slotId table p' ⟨kf.val + 1, hk1⟩ ≠ S.slotId table p ⟨kf.val + 1, hk1⟩ := hne.symm
          simp [hne']
        rw [heq, hA.hStepRec table p' k hk1]
        exact List.mem_append_right _ hmem_peer
  have hslot : ∀ p : Fin pathsPerCall,
      expectation (uniformLaw (↥D → State))
        (fun table => indicator (FreshUpTo S table k ∧ slotBad p table)) ≤
      (Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256 := by
    intro p
    have hmain := uniformLaw_fresh_node_hit_cond_le hBytesInj D (Nr + calls * P + internalNodesPerCall)
      (fun table => FreshUpTo S table k) (slotBad p)
      (fun table => ⟨S.childAddr table p kf, hA.hCarrier table p kf⟩)
      (fun table => S.sib table p kf)
      (fun table => S.side table p kf)
      (fun table => stepTargets S defaultState table p kf hk1)
      (fun table _ => stepTargets_length_le hA table p kf hk1)
      (fun table w hf => freshUpTo_update hA table w p kf hf)
      (fun table w hf => Subtype.ext ((hA.hFreshUpdate table w p kf hf).2.2.2.1 p kf (le_refl _)))
      (fun table w hf => (hA.hFreshUpdate table w p kf hf).2.2.2.2.1)
      (fun table w hf => (hA.hFreshUpdate table w p kf hf).2.2.2.2.2.1)
      (fun table w hf => stepTargets_update hA table w p kf hk1 hf)
      (by
        intro table _ hbad
        unfold slotBad at hbad
        rw [hA.hStepRec table p k hk1] at hbad
        unfold CallSlotSystem.nodeAddrAt tableLookup at hbad
        have hmemD : S.childAddr table p ⟨k, by omega⟩ ∈ D := hA.hCarrier table p kf
        simpa only [kf, hmemD, dite_true] using hbad)
    convert hmain using 1
    push_cast; ring
  calc expectation (uniformLaw (↥D → State))
        (fun table => indicator (FreshUpTo S table k ∧ LevelStale S table (k + 1)))
      = (uniformLaw (↥D → State)).mass (fun table => FreshUpTo S table k ∧ LevelStale S table (k + 1)) :=
        (mass_expectation _ _).symm
    _ ≤ (uniformLaw (↥D → State)).mass (fun table => ∃ p : Fin pathsPerCall, FreshUpTo S table k ∧ slotBad p table) :=
        law_mass_mono _ _ _ hcov
    _ ≤ ∑ p : Fin pathsPerCall, (uniformLaw (↥D → State)).mass (fun table => FreshUpTo S table k ∧ slotBad p table) :=
        law_mass_fin_exists_le _ _
    _ ≤ ∑ _p : Fin pathsPerCall, ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
        apply Finset.sum_le_sum
        intro p _
        rw [mass_expectation]
        exact hslot p
    _ = (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Induction on height `m ≤ 16`: bounds `StaleUpTo S table m` by level-0 staleness plus
`m * 66 * ((Nr + calls * P + 1122) / 2^256)`. -/
theorem uniformLaw_staleUpTo_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    {D : Finset Bytes} {Nr calls P : Nat} {defaultState : State}
    {S : CallSlotSystem D} (hA : AdaptiveSound Nr calls P defaultState S)
    (m : Nat) (hm : m ≤ childLevelsPerCall) :
    expectation (uniformLaw (↥D → State)) (fun table => indicator (StaleUpTo S table m)) ≤
      expectation (uniformLaw (↥D → State)) (fun table => indicator (LevelStale S table 0)) +
      (m : ℚ) * ((pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) := by
  induction m with
  | zero =>
    have heq : ∀ table, StaleUpTo S table 0 ↔ LevelStale S table 0 := by
      intro table
      constructor
      · intro ⟨j, hj0, hj⟩; have : j = 0 := Nat.eq_zero_of_le_zero hj0; subst this; exact hj
      · intro h0; exact ⟨0, le_refl 0, h0⟩
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hfun : (fun table => indicator (StaleUpTo S table 0)) =
        (fun table => indicator (LevelStale S table 0)) := by
      funext table; simp [heq table]
    rw [hfun]
  | succ k ih =>
    have hk_le : k ≤ childLevelsPerCall := Nat.le_of_succ_le hm
    have hk1 : k + 1 < levelsPerCall := by unfold childLevelsPerCall levelsPerCall at *; omega
    have hcov : ∀ table, StaleUpTo S table (k + 1) →
        StaleUpTo S table k ∨ (FreshUpTo S table k ∧ LevelStale S table (k + 1)) := by
      intro table ⟨j, hjk1, hj⟩
      by_cases hst : StaleUpTo S table k
      · exact Or.inl hst
      · have hjeq : j = k + 1 := by
          by_contra hne
          exact hst ⟨j, by omega, hj⟩
        subst hjeq
        exact Or.inr ⟨hst, hj⟩
    have hstep := uniformLaw_levelStale_step_le hBytesInj hA k hk1
    calc expectation (uniformLaw (↥D → State)) (fun table => indicator (StaleUpTo S table (k + 1)))
        = (uniformLaw (↥D → State)).mass (fun table => StaleUpTo S table (k + 1)) :=
          (mass_expectation _ _).symm
      _ ≤ (uniformLaw (↥D → State)).mass
            (fun table => StaleUpTo S table k ∨ (FreshUpTo S table k ∧ LevelStale S table (k + 1))) :=
          law_mass_mono _ _ _ hcov
      _ ≤ (uniformLaw (↥D → State)).mass (fun table => StaleUpTo S table k) +
          (uniformLaw (↥D → State)).mass (fun table => FreshUpTo S table k ∧ LevelStale S table (k + 1)) :=
          law_mass_or_le _ _ _
      _ = expectation (uniformLaw (↥D → State)) (fun table => indicator (StaleUpTo S table k)) +
          expectation (uniformLaw (↥D → State)) (fun table => indicator (FreshUpTo S table k ∧ LevelStale S table (k + 1))) := by
          rw [mass_expectation, mass_expectation]
      _ ≤ (expectation (uniformLaw (↥D → State)) (fun table => indicator (LevelStale S table 0)) +
           (k : ℚ) * ((pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256))) +
          ((pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) :=
          add_le_add (ih hk_le) hstep
      _ = expectation (uniformLaw (↥D → State)) (fun table => indicator (LevelStale S table 0)) +
          ((k + 1 : Nat) : ℚ) * ((pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) := by
          push_cast; ring

/-- Full height-induction bound on `SlotStale` (`m = 16`):
`Pr[SlotStale] ≤ Pr[LevelStale 0] + (16 * 66) * ((Nr + calls * P + 1122) / 2^256)`. -/
theorem uniformLaw_slotStale_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    {D : Finset Bytes} {Nr calls P : Nat} {defaultState : State}
    {S : CallSlotSystem D} (hA : AdaptiveSound Nr calls P defaultState S) :
    expectation (uniformLaw (↥D → State)) (fun table => indicator (SlotStale S table)) ≤
      expectation (uniformLaw (↥D → State)) (fun table => indicator (LevelStale S table 0)) +
      (childLevelsPerCall : ℚ) * ((pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) :=
  uniformLaw_staleUpTo_le hBytesInj hA childLevelsPerCall (le_refl _)

/-- Off `SlotStale`, internal node hits on `earlierPatches` across all `1122 = 66 * 17` slots
have probability at most `1122 * ((calls * P) / 2^256)`. -/
theorem uniformLaw_offStale_nodeHit_le
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    {D : Finset Bytes} {Nr calls P : Nat} {defaultState : State}
    {S : CallSlotSystem D} (hA : AdaptiveSound Nr calls P defaultState S) :
    expectation (uniformLaw (↥D → State))
      (fun table => indicator (¬ SlotStale S table ∧
        ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
          S.nodeAddrAt defaultState table p h ∈ S.earlierPatches table)) ≤
      (internalNodesPerCall : ℚ) * ((calls * P : ℚ) / (2 : ℚ)^256) := by
  let slotHit : Fin pathsPerCall → Fin levelsPerCall → (↥D → State) → Prop :=
    fun p h table => S.nodeAddrAt defaultState table p h ∈ S.earlierPatches table
  have hsingle : ∀ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
      expectation (uniformLaw (↥D → State))
        (fun table => indicator (FreshUpTo S table h.val ∧ slotHit p h table)) ≤
      (calls * P : ℚ) / (2 : ℚ)^256 := by
    intro p h
    have hmain := uniformLaw_fresh_node_hit_cond_le hBytesInj D (calls * P)
      (fun table => FreshUpTo S table h.val) (slotHit p h)
      (fun table => ⟨S.childAddr table p h, hA.hCarrier table p h⟩)
      (fun table => S.sib table p h)
      (fun table => S.side table p h)
      S.earlierPatches
      (fun table _ => hA.hPatchLen table)
      (fun table w hf => freshUpTo_update hA table w p h hf)
      (fun table w hf => Subtype.ext ((hA.hFreshUpdate table w p h hf).2.2.2.1 p h (le_refl _)))
      (fun table w hf => (hA.hFreshUpdate table w p h hf).2.2.2.2.1)
      (fun table w hf => (hA.hFreshUpdate table w p h hf).2.2.2.2.2.1)
      (fun table w hf => (hA.hFreshUpdate table w p h hf).2.1)
      (by
        intro table _ hhit
        unfold slotHit CallSlotSystem.nodeAddrAt tableLookup at hhit
        have hmemD : S.childAddr table p h ∈ D := hA.hCarrier table p h
        simpa only [hmemD, dite_true] using hhit)
    convert hmain using 1
    push_cast; ring
  have hcov : ∀ table,
      (¬ SlotStale S table ∧ ∃ p h, slotHit p h table) →
      ∃ p : Fin pathsPerCall, ∃ h : Fin levelsPerCall, FreshUpTo S table h.val ∧ slotHit p h table := by
    intro table ⟨hn, p, h, hhit⟩
    exact ⟨p, h, not_slotStale_implies_freshUpTo S table h hn, hhit⟩
  calc expectation (uniformLaw (↥D → State))
        (fun table => indicator (¬ SlotStale S table ∧ ∃ p h, slotHit p h table))
      = (uniformLaw (↥D → State)).mass (fun table => ¬ SlotStale S table ∧ ∃ p h, slotHit p h table) :=
        (mass_expectation _ _).symm
    _ ≤ (uniformLaw (↥D → State)).mass
          (fun table => ∃ p : Fin pathsPerCall, ∃ h : Fin levelsPerCall, FreshUpTo S table h.val ∧ slotHit p h table) :=
        law_mass_mono _ _ _ hcov
    _ ≤ ∑ p : Fin pathsPerCall,
          (uniformLaw (↥D → State)).mass
            (fun table => ∃ h : Fin levelsPerCall, FreshUpTo S table h.val ∧ slotHit p h table) :=
        law_mass_fin_exists_le _ _
    _ ≤ ∑ p : Fin pathsPerCall, ∑ h : Fin levelsPerCall,
          (uniformLaw (↥D → State)).mass (fun table => FreshUpTo S table h.val ∧ slotHit p h table) :=
        Finset.sum_le_sum fun p _ => law_mass_fin_exists_le _ _
    _ ≤ ∑ _p : Fin pathsPerCall, ∑ _h : Fin levelsPerCall, ((calls * P : ℚ) / (2 : ℚ)^256) := by
        apply Finset.sum_le_sum; intro p _
        apply Finset.sum_le_sum; intro h _
        rw [mass_expectation]
        exact hsingle p h
    _ = (internalNodesPerCall : ℚ) * ((calls * P : ℚ) / (2 : ℚ)^256) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        unfold pathsPerCall levelsPerCall internalNodesPerCall
        push_cast; ring

/-- Uniformity of two distinct coordinates of a random function `α → State`:
`Pr[r x = r y] ≤ 1 / 2^256` whenever `x ≠ y`. -/
theorem average_distinct_coord_eq_le {α : Type} [Fintype α] [DecidableEq α]
    (x y : α) (hxy : x ≠ y) :
    average (fun r : α → State => indicator (r x = r y)) ≤ 1 / (2 : ℚ)^256 := by
  let swap : (α → State) × State → (α → State) × State :=
    fun p => (Function.update p.1 x p.2, p.1 x)
  have swap_invol : Function.LeftInverse swap swap := by
    intro ⟨r, w⟩
    dsimp only [swap]
    ext1
    · funext z
      by_cases hz : z = x
      · subst hz; simp [Function.update]
      · simp [Function.update, hz]
    · simp [Function.update]
  have hinner : ∀ r : α → State,
      average (fun w : State => indicator ((Function.update r x w) x = (Function.update r x w) y)) =
        1 / (2 : ℚ)^256 := by
    intro r
    have hsimp : ∀ w : State,
        indicator ((Function.update r x w) x = (Function.update r x w) y) = indicator (w = r y) := by
      intro w
      rw [Function.update_self, Function.update_of_ne hxy.symm]
    simp only [hsimp]
    unfold average indicator
    rw [Finset.sum_eq_single (r y)]
    · simp only [ite_true]; rw [card_State]; norm_num
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ (r y)) h
  have hcardS : (0 : ℚ) < (Fintype.card State : ℚ) := by rw [card_State]; positivity
  have hcardR : (0 : ℚ) < (Fintype.card (α → State) : ℚ) := by exact_mod_cast Fintype.card_pos
  have hsum_swap :
      (∑ r : α → State, ∑ _w : State, indicator (r x = r y)) =
      (∑ r : α → State, ∑ w : State, indicator ((Function.update r x w) x = (Function.update r x w) y)) :=
    sum_swap_invol swap swap_invol (fun r => indicator (r x = r y))
  have hrow : ∀ r : α → State,
      (∑ w : State, indicator ((Function.update r x w) x = (Function.update r x w) y)) =
      (Fintype.card State : ℚ) * (1 / (2 : ℚ)^256) := by
    intro r
    have h := hinner r
    unfold average at h
    exact ((div_eq_iff (ne_of_gt hcardS)).mp h).trans (mul_comm _ _)
  have hlhs : (Fintype.card State : ℚ) * (∑ r : α → State, indicator (r x = r y)) =
      (Fintype.card State : ℚ) * ((Fintype.card (α → State) : ℚ) * (1 / (2 : ℚ)^256)) := by
    calc (Fintype.card State : ℚ) * (∑ r : α → State, indicator (r x = r y))
        = ∑ r : α → State, ∑ _w : State, indicator (r x = r y) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ r : α → State, ∑ w : State, indicator ((Function.update r x w) x = (Function.update r x w) y) :=
          hsum_swap
      _ = ∑ _r : α → State, ((Fintype.card State : ℚ) * (1 / (2 : ℚ)^256)) :=
          Finset.sum_congr rfl fun r _ => hrow r
      _ = (Fintype.card State : ℚ) * ((Fintype.card (α → State) : ℚ) * (1 / (2 : ℚ)^256)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hmain : (∑ r : α → State, indicator (r x = r y)) =
      (Fintype.card (α → State) : ℚ) * (1 / (2 : ℚ)^256) :=
    mul_left_cancel₀ (ne_of_gt hcardS) hlhs
  unfold average
  rw [hmain, mul_div_cancel_left₀ _ (ne_of_gt hcardR)]

/-- Polymorphic distinct-coordinate collision bound for `dependentExpect`:
avoids unfolding `FieldSeed` / `JointSeed` in the kernel. -/
theorem dep_tr_pair_eq_le {X J : Type} {Y Fs : (X → State) → Type}
    [Fintype X] [DecidableEq X] {_ : Fintype J} [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Y t)]
    {_ : ∀ t, Fintype (Fs t)} {iT : Fintype (X → State)} {iR : ∀ t, Fintype (Y t → State)}
    (c1 c2 : ∀ t : X → State, Y t) :
    dependentExpect (T := X → State) (J := J) (R := fun t => Y t → State) (F := Fs)
      (fun s => indicator (c1 s.tc ≠ c2 s.tc ∧ s.tr (c1 s.tc) = s.tr (c2 s.tc))) ≤
      1 / (2 : ℚ)^256 := by
  unfold dependentExpect
  have h1 : ∀ (t : X → State) (r : Y t → State),
      average (fun _j : J => average (fun _f : Fs t =>
        indicator (c1 t ≠ c2 t ∧ r (c1 t) = r (c2 t)))) ≤
      indicator (c1 t ≠ c2 t ∧ r (c1 t) = r (c2 t)) := by
    intro t r
    apply average_le_of_le _ _ (ind_nonneg _)
    intro _j
    apply average_le_of_le _ _ (ind_nonneg _)
    intro _f
    exact le_refl _
  have h2 : ∀ t : X → State,
      average (fun r : Y t → State => average (fun _j : J => average (fun _f : Fs t =>
        indicator (c1 t ≠ c2 t ∧ r (c1 t) = r (c2 t))))) ≤
      1 / (2 : ℚ)^256 := by
    intro t
    calc average (fun r : Y t → State => average (fun _j : J => average (fun _f : Fs t =>
            indicator (c1 t ≠ c2 t ∧ r (c1 t) = r (c2 t)))))
        ≤ average (fun r : Y t → State => indicator (c1 t ≠ c2 t ∧ r (c1 t) = r (c2 t))) :=
          average_mono' _ _ (h1 t)
      _ ≤ 1 / (2 : ℚ)^256 := by
          by_cases hne : c1 t ≠ c2 t
          · have hsimp : (fun r : Y t → State => indicator (c1 t ≠ c2 t ∧ r (c1 t) = r (c2 t))) =
                (fun r => indicator (r (c1 t) = r (c2 t))) := by
              funext r; simp [hne]
            rw [hsimp]
            convert average_distinct_coord_eq_le (c1 t) (c2 t) hne
          · have hzero : (fun r : Y t → State => indicator (c1 t ≠ c2 t ∧ r (c1 t) = r (c2 t))) =
                fun _ => (0 : ℚ) := by
              funext r; simp [indicator, hne]
            rw [hzero, average_const]
            positivity
  exact average_le_of_le _ _ (by positivity) h2

section LeafSelfColl
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Under `seedLaw wallet`, any collision between two distinct `PublicTR` coordinates
across the `K = 8` attempts and `66` leaf paths has probability at most `(8 * 66 * 66) / 2^256`. -/
theorem seedLaw_coord_coll_le
    (wallet : Law PC50)
    (coord : ∀ (tc : ReplayTC → State), Fin pathsPerCall →
      PublicTR (decodePublic40 (publicTCReader tc)).queries) :
    expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
      (fun seed => indicator (∃ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        coord (seed.publicTape j).tc p₁ ≠ coord (seed.publicTape j).tc p₂ ∧
        (seed.publicTape j).tr (coord (seed.publicTape j).tc p₁) =
        (seed.publicTape j).tr (coord (seed.publicTape j).tc p₂))) ≤
      ((PTOP.CallLawPivot.K * pathsPerCall * pathsPerCall : Nat) : ℚ) / (2 : ℚ)^256 := by
  let SL := seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  have hsingle : ∀ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
      expectation SL (fun seed => indicator (
        coord (seed.publicTape j).tc p₁ ≠ coord (seed.publicTape j).tc p₂ ∧
        (seed.publicTape j).tr (coord (seed.publicTape j).tc p₁) =
        (seed.publicTape j).tr (coord (seed.publicTape j).tc p₂))) ≤
      1 / (2 : ℚ)^256 := by
    intro j p₁ p₂
    rw [seedLaw_expectation]
    have hinner : ∀ (real sim : PC50),
        tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint)
          PTOP.CallLawPivot.K (fun tape => indicator (
            coord (tape j).tc p₁ ≠ coord (tape j).tc p₂ ∧
            (tape j).tr (coord (tape j).tc p₁) = (tape j).tr (coord (tape j).tc p₂))) ≤
        1 / (2 : ℚ)^256 := by
      intro _ _
      rw [tapeExpect_coord _ (seedExpect_const pivot g base words layout tower ext terminal queryPoint foldPoint)
        _ j (fun s => indicator (coord s.tc p₁ ≠ coord s.tc p₂ ∧ s.tr (coord s.tc p₁) = s.tr (coord s.tc p₂)))]
      unfold seedExpect
      exact dep_tr_pair_eq_le
        (X := ReplayTC) (J := JointSeed pivot g base words layout tower)
        (Y := fun t => PublicTR (decodePublic40 (publicTCReader t)).queries)
        (Fs := FieldSeed pivot g base words tower ext terminal queryPoint foldPoint)
        (fun t => coord t p₁) (fun t => coord t p₂)
    calc expectation wallet (fun real => expectation wallet (fun sim =>
            tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint)
              PTOP.CallLawPivot.K (fun tape => indicator (
                coord (tape j).tc p₁ ≠ coord (tape j).tc p₂ ∧
                (tape j).tr (coord (tape j).tc p₁) = (tape j).tr (coord (tape j).tc p₂)))))
        ≤ expectation wallet (fun _real => expectation wallet (fun _sim => (1 / (2 : ℚ)^256))) := by
          apply ManySpend.FiniteLaw.expectation_mono; intro real
          apply ManySpend.FiniteLaw.expectation_mono; intro sim
          exact hinner real sim
      _ = 1 / (2 : ℚ)^256 := by
          simp [ManySpend.FiniteLaw.expectation_const]
  calc expectation SL (fun seed => indicator (∃ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
          coord (seed.publicTape j).tc p₁ ≠ coord (seed.publicTape j).tc p₂ ∧
          (seed.publicTape j).tr (coord (seed.publicTape j).tc p₁) =
          (seed.publicTape j).tr (coord (seed.publicTape j).tc p₂)))
      = SL.mass (fun seed => ∃ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
          coord (seed.publicTape j).tc p₁ ≠ coord (seed.publicTape j).tc p₂ ∧
          (seed.publicTape j).tr (coord (seed.publicTape j).tc p₁) =
          (seed.publicTape j).tr (coord (seed.publicTape j).tc p₂)) :=
        (mass_expectation _ _).symm
    _ ≤ ∑ j : Fin PTOP.CallLawPivot.K,
          SL.mass (fun seed => ∃ (p₁ p₂ : Fin pathsPerCall),
            coord (seed.publicTape j).tc p₁ ≠ coord (seed.publicTape j).tc p₂ ∧
            (seed.publicTape j).tr (coord (seed.publicTape j).tc p₁) =
            (seed.publicTape j).tr (coord (seed.publicTape j).tc p₂)) :=
        law_mass_fin_exists_le _ _
    _ ≤ ∑ j : Fin PTOP.CallLawPivot.K, ∑ p₁ : Fin pathsPerCall,
          SL.mass (fun seed => ∃ (p₂ : Fin pathsPerCall),
            coord (seed.publicTape j).tc p₁ ≠ coord (seed.publicTape j).tc p₂ ∧
            (seed.publicTape j).tr (coord (seed.publicTape j).tc p₁) =
            (seed.publicTape j).tr (coord (seed.publicTape j).tc p₂)) :=
        Finset.sum_le_sum fun j _ => law_mass_fin_exists_le _ _
    _ ≤ ∑ j : Fin PTOP.CallLawPivot.K, ∑ p₁ : Fin pathsPerCall, ∑ p₂ : Fin pathsPerCall,
          SL.mass (fun seed =>
            coord (seed.publicTape j).tc p₁ ≠ coord (seed.publicTape j).tc p₂ ∧
            (seed.publicTape j).tr (coord (seed.publicTape j).tc p₁) =
            (seed.publicTape j).tr (coord (seed.publicTape j).tc p₂)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p₁ _ => law_mass_fin_exists_le _ _
    _ ≤ ∑ _j : Fin PTOP.CallLawPivot.K, ∑ _p₁ : Fin pathsPerCall, ∑ _p₂ : Fin pathsPerCall,
          (1 / (2 : ℚ)^256) := by
        apply Finset.sum_le_sum; intro j _
        apply Finset.sum_le_sum; intro p₁ _
        apply Finset.sum_le_sum; intro p₂ _
        rw [mass_expectation]
        exact hsingle j p₁ p₂
    _ = ((PTOP.CallLawPivot.K * pathsPerCall * pathsPerCall : Nat) : ℚ) / (2 : ℚ)^256 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Numeric slack absorption: `8 * 66 * 66 = 34848 ≤ 66 * 1122 = 74052 ≤ 66 * (Nr + calls * P + 1122)`. -/
theorem leafSelfColl_le_one_level (Nr calls P : Nat) :
    ((PTOP.CallLawPivot.K * pathsPerCall * pathsPerCall : Nat) : ℚ) / (2 : ℚ)^256 ≤
      (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
  have hnat : PTOP.CallLawPivot.K * pathsPerCall * pathsPerCall ≤
      pathsPerCall * (Nr + calls * P + internalNodesPerCall) := by
    have hconst : PTOP.CallLawPivot.K * pathsPerCall * pathsPerCall ≤
        pathsPerCall * internalNodesPerCall := by
      unfold PTOP.CallLawPivot.K pathsPerCall internalNodesPerCall
      decide
    have hmono : pathsPerCall * internalNodesPerCall ≤
        pathsPerCall * (Nr + calls * P + internalNodesPerCall) :=
      Nat.mul_le_mul_left pathsPerCall (Nat.le_add_left _ _)
    exact le_trans hconst hmono
  have hq : ((PTOP.CallLawPivot.K * pathsPerCall * pathsPerCall : Nat) : ℚ) ≤
      (pathsPerCall : ℚ) * (Nr + calls * P + internalNodesPerCall : ℚ) := by
    exact_mod_cast hnat
  calc ((PTOP.CallLawPivot.K * pathsPerCall * pathsPerCall : Nat) : ℚ) / (2 : ℚ)^256
      ≤ ((pathsPerCall : ℚ) * (Nr + calls * P + internalNodesPerCall : ℚ)) / (2 : ℚ)^256 :=
        div_le_div_of_nonneg_right hq (by positivity)
    _ = (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
        ring

end LeafSelfColl

end ManySpend.Rpl.B4
