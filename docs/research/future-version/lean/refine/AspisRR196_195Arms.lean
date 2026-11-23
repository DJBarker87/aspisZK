import AspisRR196_195Revert

/-! Round 195, items 2 and 3: the seed test and the salt guess for one call `m`,
and their sum over calls. For a complete background oracle `H`, a campaign, a call
`m` and a budget `Q` on the number of log entries (of every origin) before call
`m`: over the uniform seed and pre-sampled answers of call `m`, with every other
coordinate fixed, the event "an entry of `What` is a derivation address of call
`m`" (arm A) or "an adversary-origin entry of `What` is the leaf address of one of
call `m`'s pre-sampled salts" (arm B) has mass at most `(Q + 262144 * Q) / 2^256`
(`arms_bound`). Summed over the calls (`pointwise_outside`) this bounds
`Round80.Outside2` for every complete background oracle, and by the swap of round
195 (`average_mass_le`) the lazy mass averaged over the tape (`average_outside`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196
attribute [local instance] Classical.propDecidable

theorem mean_add' {T : Type} [Fintype T] [Nonempty T] (f g : T → ℚ) :
    mean (fun t => f t + g t) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

/-- A uniform seed matches the seed slice of at most `|qs|` addresses. -/
theorem slice_guess (qs : List Bytes) :
    mean (fun s : State => if ∃ q ∈ qs, bytes s = seedSlice q then (1 : ℚ) else 0) ≤
      (qs.length : ℚ) / (2 : ℚ)^256 := by
  have pt : ∀ s : State,
      (if ∃ q ∈ qs, bytes s = seedSlice q then (1 : ℚ) else 0) ≤
        (if ∃ q' ∈ qs.map seedSlice, bytes s = AspisRR.Round123.seedSuffix q' then (1 : ℚ)
          else 0) := by
    intro s
    by_cases h : ∃ q ∈ qs, bytes s = seedSlice q
    · obtain ⟨q, mem, e⟩ := h
      have : ∃ q' ∈ qs.map seedSlice, bytes s = AspisRR.Round123.seedSuffix q' := by
        refine ⟨seedSlice q, List.mem_map_of_mem mem, ?_⟩
        rw [seedSuffix_of_len _ (by rw [← e]; exact bytes_length s)]
        exact e
      rw [if_pos ⟨q, mem, e⟩, if_pos this]
    · rw [if_neg h]
      split <;> norm_num
  calc _ ≤ mean (fun s : State => if ∃ q' ∈ qs.map seedSlice,
          bytes s = AspisRR.Round123.seedSuffix q' then (1 : ℚ) else 0) := FS.mean_mono pt
    _ ≤ ((qs.map seedSlice).length : ℚ) / (2 : ℚ)^256 := AspisRR.Round123.list_seed_guess _
    _ = _ := by rw [List.length_map]

theorem advEntries_length_le (v : List (Bytes × State) × List VisitTrace.Origin) :
    (advEntries v).length ≤ v.1.length := by
  unfold advEntries
  rw [List.length_map]
  calc _ ≤ (v.1.zip v.2).length := List.length_filter_le _ _
    _ ≤ v.1.length := by rw [List.length_zip]; exact Nat.min_le_left _ _

/-- Arm A: the derivation address of call `m` is an entry of the view. -/
def hitA {n : Nat} (C : CampN n) (H : Bytes → State) (τ : Fin n → Coord) (m : Nat) : Prop :=
  ∃ e ∈ (What C H τ m).1, inD τ m e.1

/-- Arm B: an adversary-origin entry of the view is a leaf address of call `m`. -/
def hitB {n : Nat} (C : CampN n) (H : Bytes → State) (τ : Fin n → Coord) (m : Fin n) : Prop :=
  ∃ pos : Fin KK, LA ((τ m).2 pos) ∈ advEntries (What C H τ m.val)

/-- A seed different from the seeds of every call other than `m` (arbitrary when
there is none). It does not depend on coordinate `m` of the tape. -/
def freeSeed {n : Nat} (τ : Fin n → Coord) (m : Fin n) : State :=
  Classical.epsilon (fun s : State => ∀ j : Fin n, j ≠ m → (τ j).1 ≠ s)

/-- The tape with coordinate `m` replaced by the reference coordinate. -/
def tauRef {n : Nat} (τ : Fin n → Coord) (m : Fin n) : Fin n → Coord :=
  Function.update τ m (freeSeed τ m, fun _ => fun _ => 0)

theorem freeSeed_update {n : Nat} (τ : Fin n → Coord) (m : Fin n) (c : Coord) :
    freeSeed (Function.update τ m c) m = freeSeed τ m := by
  have hp : (fun s : State => ∀ j : Fin n, j ≠ m → ((Function.update τ m c) j).1 ≠ s) =
      (fun s : State => ∀ j : Fin n, j ≠ m → (τ j).1 ≠ s) := by
    funext s
    apply propext
    constructor
    · intro h j hj; rw [← Function.update_of_ne hj c τ]; exact h j hj
    · intro h j hj; rw [Function.update_of_ne hj]; exact h j hj
  unfold freeSeed
  rw [hp]

theorem tauRef_update {n : Nat} (τ : Fin n → Coord) (m : Fin n) (c : Coord) :
    tauRef (Function.update τ m c) m = tauRef τ m := by
  unfold tauRef
  rw [freeSeed_update, Function.update_idem]

theorem tapeOf_apply {n : Nat} (τ : Fin n → Coord) (j : Fin n) : tapeOf τ j.val = (τ j).1 :=
  extTape_at (fun j => (τ j).1) j

/-- The reference tape has distinct seeds whenever the tape has. -/
theorem good_tauRef {n : Nat} (τ : Fin n → Coord) (m : Fin n) (hg : GoodTape n (tapeOf τ)) :
    GoodTape n (tapeOf (tauRef τ m)) := by
  have ex : ∃ s : State, ∀ j : Fin n, j ≠ m → (τ j).1 ≠ s :=
    ⟨(τ m).1, fun j hj e => hj (hg j m (by rw [tapeOf_apply, tapeOf_apply]; exact e))⟩
  have fs : ∀ j : Fin n, j ≠ m → (τ j).1 ≠ freeSeed τ m := by
    unfold freeSeed
    exact Classical.epsilon_spec ex
  intro a b e
  rw [tapeOf_apply, tapeOf_apply] at e
  unfold tauRef at e
  by_cases ha : a = m <;> by_cases hb : b = m
  · rw [ha, hb]
  · subst ha
    rw [Function.update_self, Function.update_of_ne hb] at e
    exact absurd e.symm (fs b hb)
  · subst hb
    rw [Function.update_self, Function.update_of_ne ha] at e
    exact absurd e (fs a ha)
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at e
    exact hg a b (by rw [tapeOf_apply, tapeOf_apply]; exact e)

/-- The view before call `m` under the reference tape. It does not depend on
coordinate `m` of the tape, and on a tape with distinct seeds it is the view. -/
@[irreducible] def Wref {n m : Nat} (C : CampN m) (H : Bytes → State) (τ : Fin n → Coord) (j : Fin n) :=
  What C H (tauRef τ j) j.val

theorem Wref_update {n m : Nat} (C : CampN m) (H : Bytes → State) (τ : Fin n → Coord)
    (j : Fin n) (c : Coord) : Wref C H (Function.update τ j c) j = Wref C H τ j := by
  unfold Wref
  rw [tauRef_update]

theorem What_eq_Wref {n m : Nat} (C : CampN m) (H : Bytes → State) (τ : Fin n → Coord)
    (j : Fin n) (hg : GoodTape n (tapeOf τ)) :
    What C H τ j.val = Wref C H τ j := by
  unfold Wref tauRef
  exact (What_update C H τ j _ hg (by
    have := good_tauRef τ j hg
    unfold tauRef at this
    exact this)).symm

theorem arms_bound {n : Nat} (C : CampN n) (H : Bytes → State) (m : Fin n)
    (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ (hitA C H τ m.val ∨ hitB C H τ m) then (1 : ℚ) else 0) ≤
      ((Q : ℚ) + (KK : ℚ) * Q) / (2 : ℚ)^256 := by
  let G : (List (Bytes × State) × List VisitTrace.Origin) → Coord → ℚ := fun W c =>
    if (∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => c.1) m.val i) ∨
        ∃ pos : Fin KK, LA (c.2 pos) ∈ advEntries W then 1 else 0
  have pt : ∀ τ : Fin n → Coord,
      (if hitA C H τ m.val ∨ hitB C H τ m then (1 : ℚ) else 0) =
        G (What C H τ m.val) (τ m) := by
    intro τ
    have tm : tapeOf τ m.val = (τ m).1 := extTape_at (fun j => (τ j).1) m
    have dd : ∀ i : Nat, deriveN (tapeOf τ) m.val i = deriveN (fun _ => (τ m).1) m.val i :=
      fun i => deriveN_congr _ _ _ (by rw [tm]) i
    have iff : (hitA C H τ m.val ∨ hitB C H τ m) ↔
        ((∃ e ∈ (What C H τ m.val).1, ∃ i : Fin KK,
            e.1 = deriveN (fun _ => (τ m).1) m.val i) ∨
          ∃ pos : Fin KK, LA ((τ m).2 pos) ∈ advEntries (What C H τ m.val)) := by
      unfold hitA hitB inD
      simp only [dd]
    simp only [G]
    by_cases h : hitA C H τ m.val ∨ hitB C H τ m
    · rw [if_pos h, if_pos (iff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (iff.mpr h'))]
  have ref : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ (hitA C H τ m.val ∨ hitB C H τ m) then (1 : ℚ) else 0) ≤
        G (Wref C H τ m) (τ m) := by
    intro τ
    by_cases hgd : GoodTape n (tapeOf τ)
    · have e := pt τ
      rw [What_eq_Wref C H τ m hgd] at e
      rw [← e]
      simp only [hgd, true_and]
      exact le_refl _
    · rw [if_neg (fun h => hgd h.1)]
      simp only [G]
      split <;> norm_num
  refine le_trans (FS.mean_mono ref) ?_
  rw [mean_split_coord (A := Coord) m (fun τ => Wref C H τ m)
    (fun τ c => Wref_update C H τ m c) G]
  have inner : ∀ τ : Fin n → Coord, mean (fun c : Coord => G (Wref C H τ m) c) ≤
      ((Q : ℚ) + (KK : ℚ) * Q) / (2 : ℚ)^256 := by
    intro τ
    have hlen : (Wref C H τ m).1.length ≤ Q := by
      unfold Wref What; exact budget _ _
    generalize Wref C H τ m = W at hlen ⊢
    have hadv : (advEntries W).length ≤ Q := le_trans (advEntries_length_le W) hlen
    have two : ∀ (s : State) (w : Fin KK → State), G W (s, w) ≤
        (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0) +
        (if ∃ attempt q, q ∈ advEntries W ∧
            bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
      intro s w
      simp only [G]
      by_cases hA : ∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => s) m.val i
      · obtain ⟨e, mem, i, ei⟩ := hA
        have : ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q := by
          refine ⟨e.1, List.mem_map_of_mem mem, ?_⟩
          rw [ei, deriveN_slice]
        rw [if_pos (Or.inl ⟨e, mem, i, ei⟩), if_pos this]
        split <;> norm_num
      · by_cases hB : ∃ pos : Fin KK, LA (w pos) ∈ advEntries W
        · obtain ⟨pos, hp⟩ := hB
          have : ∃ attempt q, q ∈ advEntries W ∧
              bytes (w attempt) = AspisRR.Round123.seedSuffix q :=
            ⟨pos, LA (w pos), hp, (LA_suffix _).symm⟩
          rw [if_pos (Or.inr ⟨pos, hp⟩), if_pos this]
          split <;> norm_num
        · rw [if_neg (by intro h; rcases h with h | h; exact hA h; exact hB h)]
          have a0 : (0 : ℚ) ≤ (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ)
              else 0) := by split <;> norm_num
          have b0 : (0 : ℚ) ≤ (if ∃ attempt q, q ∈ advEntries W ∧
              bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
            split <;> norm_num
          linarith
    calc mean (fun c : Coord => G W c)
        = mean (fun s : State => mean (fun w : Fin KK → State => G W (s, w))) :=
          mean_prod (fun (s : State) (w : Fin KK → State) => G W (s, w))
      _ ≤ mean (fun s : State => mean (fun w : Fin KK → State =>
            (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0) +
            (if ∃ attempt q, q ∈ advEntries W ∧
              bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0))) :=
          FS.mean_mono (fun s => FS.mean_mono (fun w => two s w))
      _ = mean (fun s : State =>
            (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0)) +
          mean (fun w : Fin KK → State =>
            (if ∃ attempt q, q ∈ advEntries W ∧
              bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) := by
          have e1 : ∀ s : State, mean (fun w : Fin KK → State =>
              (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0) +
              (if ∃ attempt q, q ∈ advEntries W ∧
                bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) =
              (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0) +
              mean (fun w : Fin KK → State =>
                (if ∃ attempt q, q ∈ advEntries W ∧
                  bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) := by
            intro s
            rw [mean_add', mean_const]
          simp_rw [e1]
          rw [mean_add', mean_const]
      _ ≤ ((Q : ℚ) / (2 : ℚ)^256) + (Q : ℚ) * KK / (2 : ℚ)^256 := by
          apply add_le_add
          · refine le_trans (slice_guess _) ?_
            rw [List.length_map]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
          · refine le_trans (AspisRR.Round123.campaign_seed_guess (a := KK) (advEntries W)) ?_
            exact div_le_div_of_nonneg_right (by
              have : ((advEntries W).length : ℚ) ≤ Q := by exact_mod_cast hadv
              have h0 : (0 : ℚ) ≤ KK := by positivity
              nlinarith) (by positivity)
      _ = ((Q : ℚ) + (KK : ℚ) * Q) / (2 : ℚ)^256 := by ring
  calc _ ≤ mean (fun _ : Fin n → Coord => ((Q : ℚ) + (KK : ℚ) * Q) / (2 : ℚ)^256) :=
        FS.mean_mono inner
    _ = _ := mean_const _

#print axioms slice_guess
#print axioms arms_bound
end AspisRR.Round196
end
