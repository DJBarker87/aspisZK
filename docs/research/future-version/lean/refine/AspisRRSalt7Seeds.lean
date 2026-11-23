import AspisRRSalt7Shape2
import AspisRR196_Seeds

/-! RR-SALT round 7, item 3 (first links): the seed collision of round 196 and the
derivation-address touch (the seed half of round 199's touch event) stated ONCE over
`CampaignShape2`, then instantiated for `genN` and for the real run `genR2`.

Generic over a carrier `A` (finite, non-empty):
* `seeds_not_inj_gen`: `N` independent uniform seeds in `A` are pairwise distinct except with mass
  at most `C(N,2) / |A|` (round 196's `seeds_not_injective`, which is the case `A = State`, and
  round 2's `nz_seeds_not_injective`, the case `A = NZ`).
* `adaptive_guess_gen`: for a view that does not depend on coordinate `j`, a list of at most `K`
  queries chosen from the view contains the (injective) image of coordinate `j` with mass at most
  `K / |A|` (round 2's `adaptive_seed_guess` for `NZ`).

Over any `S : CampaignShape2 n` (the law is the uniform law of the seed vector `tapeEquiv t`):
* `shape2_good_of_inj`: an injective seed vector is a good tape.
* `shape2_seed_collision`: the mass of the bad tapes is at most `C(nSeed,2) / |Car|`.
* `shape2_touch`: for every oracle `H`, campaign `C`, call `m < n` and count budget `K` on the
  number of entries of the view before call `m` (every origin), the mass of the event
  `TouchSeed`, "some entry of the view before call `m` is a derivation address of call `m`", is at
  most `nAtt * K / |Car|`. The event is a statement about every entry of the view; the budget is a
  count, not a restriction on what the adversary submits or queries.

Instances: `genN` has `nSeed = n`, `|Car| = 2^256`, `nAtt = 1`: collision `C(n,2)/2^256`, touch
`K/2^256`. `genR2` has `nSeed = 8 n`, `|Car| = 2^256 - 1` (non-zero seeds), `nAtt = 8` (one seed
per attempt; the three families of an attempt share its seed, so there is no family factor):
collision `C(8n,2)/(2^256 - 1) = 4n(8n-1)/(2^256-1)`, touch `8K/(2^256 - 1)`, for a fixed
complete oracle (the lazy-oracle interchange for `genR2` is round 4's `lazy_touch_arm2`).

What this is not: round 198's `TouchLab` (a view entry that is a hidden LEAF address of call `m`
on the staged oracle with pre-sampled hidden labels) is NOT restated. It needs the value-level
trees of families 1 and 2 and the hidden-label addressing of the real run, which are not
modelled. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt7
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
attribute [local instance] Classical.propDecidable
attribute [instance] CampaignShape2.carFin CampaignShape2.carNe

/-! ### Generic carrier -/

theorem pair_gen {A : Type} [Fintype A] [Nonempty A] (v : A) :
    mean (fun s : A => if v = s then (1 : ℚ) else 0) = 1 / (Fintype.card A : ℚ) := by
  unfold mean
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ v)]

theorem pair_collision_gen {A : Type} [Fintype A] [Nonempty A] {N : Nat} (a b : Fin N)
    (hab : a ≠ b) :
    mean (fun t : Fin N → A => if t a = t b then (1 : ℚ) else 0) ≤ 1 / (Fintype.card A : ℚ) := by
  have split := AspisRR.Round196.mean_split_coord (A := A) b (fun t : Fin N → A => t a)
    (fun t s => Function.update_of_ne hab s t)
    (fun v s => if v = s then (1 : ℚ) else 0)
  refine le_trans (le_of_eq split) ?_
  have inner : ∀ t : Fin N → A,
      mean (fun s : A => if t a = s then (1 : ℚ) else 0) ≤ 1 / (Fintype.card A : ℚ) :=
    fun t => le_of_eq (pair_gen (t a))
  calc _ ≤ mean (fun _ : Fin N → A => 1 / (Fintype.card A : ℚ)) := FS.mean_mono inner
    _ = _ := mean_const _

theorem seeds_not_inj_gen {A : Type} [Fintype A] [Nonempty A] (N : Nat) :
    mean (fun t : Fin N → A => if Function.Injective t then (0 : ℚ) else 1) ≤
      (N.choose 2 : ℚ) / (Fintype.card A : ℚ) := by
  let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun u : Fin N × Fin N => u.1 < u.2)
  have pt : ∀ t : Fin N → A, (if Function.Injective t then (0 : ℚ) else 1) ≤
      ∑ u ∈ S, (if t u.1 = t u.2 then (1 : ℚ) else 0) := by
    intro t
    by_cases hi : Function.Injective t
    · rw [if_pos hi]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    · rw [if_neg hi]
      unfold Function.Injective at hi
      push_neg at hi
      obtain ⟨x, y, hxy, hne⟩ := hi
      have one : ∀ u : Fin N × Fin N, u ∈ S → t u.1 = t u.2 → (1 : ℚ) ≤
          ∑ v ∈ S, (if t v.1 = t v.2 then (1 : ℚ) else 0) := by
        intro u hu he
        have := Finset.single_le_sum (f := fun v : Fin N × Fin N =>
          (if t v.1 = t v.2 then (1 : ℚ) else 0)) (fun _ _ => by split <;> norm_num) hu
        simpa only [if_pos he] using this
      rcases lt_or_gt_of_ne hne with h | h
      · exact one (x, y) (by simp [S, h]) hxy
      · exact one (y, x) (by simp [S, h]) hxy.symm
  have card : S.card = N.choose 2 := by
    have := Fintype.card_product_filter_lt (α := Fin N)
    simpa [S] using this
  calc mean (fun t : Fin N → A => if Function.Injective t then (0 : ℚ) else 1)
      ≤ mean (fun t : Fin N → A => ∑ u ∈ S, (if t u.1 = t u.2 then (1 : ℚ) else 0)) :=
        FS.mean_mono pt
    _ = ∑ u ∈ S, mean (fun t : Fin N → A => if t u.1 = t u.2 then (1 : ℚ) else 0) := by
        simp only [mean, Finset.sum_div]
        rw [Finset.sum_comm]
    _ ≤ ∑ u ∈ S, 1 / (Fintype.card A : ℚ) :=
        Finset.sum_le_sum (fun u hu => pair_collision_gen u.1 u.2
          (ne_of_lt (Finset.mem_filter.mp hu).2))
    _ = (N.choose 2 : ℚ) / (Fintype.card A : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card]
        ring

theorem guess_gen {A : Type} [Fintype A] [Nonempty A] (f : A → Bytes) (hf : Function.Injective f)
    (q : Bytes) :
    mean (fun s : A => if f s = q then (1 : ℚ) else 0) ≤ 1 / (Fintype.card A : ℚ) := by
  by_cases hit : ∃ s, f s = q
  · obtain ⟨v, hv⟩ := hit
    have iff : ∀ s : A, f s = q ↔ v = s := fun s => by
      constructor
      · intro h; exact hf (hv.trans h.symm)
      · intro h; rw [← h]; exact hv
    simp_rw [iff]
    exact le_of_eq (pair_gen v)
  · have no : ∀ s : A, ¬ f s = q := fun s h => hit ⟨s, h⟩
    simp only [if_neg (no _), mean_const]
    have : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    positivity

theorem adaptive_guess_gen {A α : Type} [Fintype A] [Nonempty A] {N : Nat} (j : Fin N)
    (f : A → Bytes) (hf : Function.Injective f) (V : (Fin N → A) → α)
    (inv : ∀ t s, V (Function.update t j s) = V t) (qs : α → List Bytes) (K : Nat)
    (hK : ∀ t, (qs (V t)).length ≤ K) :
    mean (fun t : Fin N → A => if ∃ q ∈ qs (V t), f (t j) = q then (1 : ℚ) else 0) ≤
      (K : ℚ) / (Fintype.card A : ℚ) := by
  have split := AspisRR.Round196.mean_split_coord (A := A) j V inv
    (fun v s => if ∃ q ∈ qs v, f s = q then (1 : ℚ) else 0)
  refine le_trans (le_of_eq split) ?_
  have inner : ∀ t : Fin N → A,
      mean (fun s : A => if ∃ q ∈ qs (V t), f s = q then (1 : ℚ) else 0) ≤
        (K : ℚ) / (Fintype.card A : ℚ) := by
    intro t
    have pt : ∀ s : A, (if ∃ q ∈ qs (V t), f s = q then (1 : ℚ) else 0) ≤
        ∑ q ∈ (qs (V t)).toFinset, (if f s = q then (1 : ℚ) else 0) := by
      intro s
      by_cases h : ∃ q ∈ qs (V t), f s = q
      · rw [if_pos h]
        obtain ⟨q, hq, he⟩ := h
        have := Finset.single_le_sum (f := fun q : Bytes => (if f s = q then (1 : ℚ) else 0))
          (fun _ _ => by split <;> norm_num) (List.mem_toFinset.mpr hq)
        simpa only [if_pos he] using this
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    calc _ ≤ mean (fun s : A => ∑ q ∈ (qs (V t)).toFinset,
            (if f s = q then (1 : ℚ) else 0)) := FS.mean_mono pt
      _ = ∑ q ∈ (qs (V t)).toFinset, mean (fun s : A => if f s = q then (1 : ℚ) else 0) := by
          simp only [mean, Finset.sum_div]
          rw [Finset.sum_comm]
      _ ≤ ∑ q ∈ (qs (V t)).toFinset, 1 / (Fintype.card A : ℚ) :=
          Finset.sum_le_sum (fun q _ => guess_gen f hf q)
      _ ≤ (K : ℚ) / (Fintype.card A : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have h1 : ((qs (V t)).toFinset.card : ℚ) ≤ K :=
            Nat.cast_le.mpr ((List.toFinset_card_le _).trans (hK t))
          have h2 : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right h1 h2.le
  calc _ ≤ mean (fun _ : Fin N → A => (K : ℚ) / (Fintype.card A : ℚ)) := FS.mean_mono inner
    _ = _ := mean_const _

/-! ### Over a shape -/

section Shape
variable {n : Nat} (S : CampaignShape2 n)

theorem att_lt (i : Nat) (hi : i < S.nAddr) : S.att i < S.nAtt := by
  rw [(S.layout i hi).2]
  have := S.nAddr_eq
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  omega

theorem seedFun_at (v : Fin S.nSeed → S.Car) (c : Nat) (h : c < S.nSeed) :
    seedFun S.tapeEquiv S.carDefault (S.tapeEquiv.symm v) c = v ⟨c, h⟩ := by
  simp only [seedFun, h, dite_true, Equiv.apply_symm_apply]

/-- An injective seed vector is a good tape. -/
theorem shape2_good_of_inj (t : S.Tape) (hinj : Function.Injective (S.tapeEquiv t)) :
    S.Good t := by
  intro a b i j ha hb hi hj e
  rw [S.seedAt_eq t a i ha hi, S.seedAt_eq t b j hb hj] at e
  have e1 := S.seedVal_inj e
  have la := S.seedCoord_lt a (S.att i) ha (att_lt S i hi)
  have lb := S.seedCoord_lt b (S.att j) hb (att_lt S j hj)
  simp only [seedFun, la, lb, dite_true] at e1
  have e2 := hinj e1
  have e3 : S.seedCoord a (S.att i) = S.seedCoord b (S.att j) := congrArg Fin.val e2
  exact S.seedCoord_inj a b _ _ ha hb (att_lt S i hi) (att_lt S j hj) e3

/-- The mass of the bad tapes: at most `C(nSeed,2) / |Car|`. -/
theorem shape2_seed_collision :
    mean (fun v : Fin S.nSeed → S.Car =>
      if S.Good (S.tapeEquiv.symm v) then (0 : ℚ) else 1) ≤
      (S.nSeed.choose 2 : ℚ) / (Fintype.card S.Car : ℚ) := by
  refine le_trans (FS.mean_mono (g := fun v : Fin S.nSeed → S.Car =>
    if Function.Injective v then (0 : ℚ) else 1) ?_) (seeds_not_inj_gen S.nSeed)
  intro v
  by_cases hi : Function.Injective v
  · rw [if_pos hi, if_pos (shape2_good_of_inj S _ (by
      simpa only [Equiv.apply_symm_apply] using hi))]
  · rw [if_neg hi]
    split <;> norm_num

/-- The event that the view before call `m` has an entry whose input is a derivation address of
call `m`. -/
def TouchSeed (t : S.Tape) (H : Bytes → State) (C : CampN n) (m : Nat) : Prop :=
  ∃ e ∈ (viewS (S.smp t) (S.cd t) H C m).1, ∃ i, i < S.nAddr ∧ e.1 = S.derive t m i

theorem shape2_touch (H : Bytes → State) (C : CampN n) (m : Nat) (hm : m < n) (K : Nat)
    (budget : ∀ t : S.Tape, (viewS (S.smp t) (S.cd t) H C m).1.length ≤ K) :
    mean (fun v : Fin S.nSeed → S.Car =>
      if TouchSeed S (S.tapeEquiv.symm v) H C m then (1 : ℚ) else 0) ≤
      ((S.nAtt : ℚ) * K) / (Fintype.card S.Car : ℚ) := by
  let f : S.Car → Bytes := fun c => bytes (S.seedVal c)
  have hf : Function.Injective f := fun a b e =>
    S.seedVal_inj (ReadScope.bytes_injective e)
  let V : (Fin S.nSeed → S.Car) → List (Bytes × State) × List VisitTrace.Origin :=
    fun v => viewS (S.smp (S.tapeEquiv.symm v)) (S.cd (S.tapeEquiv.symm v)) H C m
  let qs : List (Bytes × State) × List VisitTrace.Origin → List Bytes :=
    fun w => w.1.map (fun e => S.seedOf e.1)
  let J : Fin S.nAtt → Fin S.nSeed :=
    fun k => ⟨S.seedCoord m k.1, S.seedCoord_lt m k.1 hm k.2⟩
  have inv : ∀ (k : Fin S.nAtt) (v : Fin S.nSeed → S.Car) (s : S.Car),
      V (Function.update v (J k) s) = V v := by
    intro k v s
    apply shape_view_congr S.toCampaignShape _ _ C H m
    intro j hj
    apply S.slot_local
    intro k' hk'
    have hjn : j < n := lt_trans hj hm
    have lt1 := S.seedCoord_lt j k' hjn hk'
    rw [seedFun_at S _ _ lt1, seedFun_at S _ _ lt1]
    have ne : (⟨S.seedCoord j k', lt1⟩ : Fin S.nSeed) ≠ J k := by
      intro e
      have e' : S.seedCoord j k' = S.seedCoord m k.1 := congrArg Fin.val e
      have := (S.seedCoord_inj j m k' k.1 hjn hm hk' k.2 e').1
      omega
    exact Function.update_of_ne ne s v
  have sub : ∀ v : Fin S.nSeed → S.Car,
      (if TouchSeed S (S.tapeEquiv.symm v) H C m then (1 : ℚ) else 0) ≤
      ∑ k : Fin S.nAtt, (if ∃ q ∈ qs (V v), f (v (J k)) = q then (1 : ℚ) else 0) := by
    intro v
    by_cases h : TouchSeed S (S.tapeEquiv.symm v) H C m
    · rw [if_pos h]
      obtain ⟨e, he, i, hi, ei⟩ := h
      let k : Fin S.nAtt := ⟨S.att i, att_lt S i hi⟩
      have hq : ∃ q ∈ qs (V v), f (v (J k)) = q := by
        refine ⟨S.seedOf e.1, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
        rw [ei, S.derive_slice, S.seedAt_eq _ m i hm hi,
          seedFun_at S v _ (S.seedCoord_lt m (S.att i) hm (att_lt S i hi))]
      have one := Finset.single_le_sum
        (f := fun k : Fin S.nAtt => if ∃ q ∈ qs (V v), f (v (J k)) = q then (1 : ℚ) else 0)
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ k)
      simpa only [if_pos hq] using one
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  calc mean (fun v : Fin S.nSeed → S.Car =>
        if TouchSeed S (S.tapeEquiv.symm v) H C m then (1 : ℚ) else 0)
      ≤ mean (fun v : Fin S.nSeed → S.Car => ∑ k : Fin S.nAtt,
          (if ∃ q ∈ qs (V v), f (v (J k)) = q then (1 : ℚ) else 0)) := FS.mean_mono sub
    _ = ∑ k : Fin S.nAtt, mean (fun v : Fin S.nSeed → S.Car =>
          if ∃ q ∈ qs (V v), f (v (J k)) = q then (1 : ℚ) else 0) := by
        simp only [mean, Finset.sum_div]
        rw [Finset.sum_comm]
    _ ≤ ∑ _k : Fin S.nAtt, (K : ℚ) / (Fintype.card S.Car : ℚ) :=
        Finset.sum_le_sum (fun k _ =>
          adaptive_guess_gen (J k) f hf V (inv k) qs K (fun v => by
            show ((V v).1.map (fun e => S.seedOf e.1)).length ≤ K
            rw [List.length_map]
            exact budget _))
    _ = ((S.nAtt : ℚ) * K) / (Fintype.card S.Car : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Shape

/-! ### Instances -/

theorem shapeN2_card (n : Nat) : Fintype.card (shapeN2 n).Car = 2 ^ 256 :=
  RoundSalt2.card_State

theorem shapeR2'_card (P : PubData) (acc : AccFn) (n : Nat) :
    (Fintype.card (shapeR2' P acc n).Car : ℚ) = (2 : ℚ) ^ 256 - 1 :=
  RoundSalt2.card_NZ_rat

theorem shapeN2_smp (n : Nat) (t : Fin n → State) :
    (shapeN2 n).smp t = sampleN (extTape t) := by
  simp only [shapeN2, shapeN]

theorem shapeN2_cd (n : Nat) (t : Fin n → State) :
    (shapeN2 n).cd t = callCodeN (extTape t) := by
  simp only [shapeN2, shapeN]

theorem shapeR2'_smp (P : PubData) (acc : AccFn) (n : Nat) (t : Fin (8 * n) → RoundSalt2.NZ) :
    (shapeR2' P acc n).smp t = sampleR P acc (tapeOf t) := by
  simp only [shapeR2', shapeR2]

theorem shapeR2'_cd (P : PubData) (acc : AccFn) (n : Nat) (t : Fin (8 * n) → RoundSalt2.NZ) :
    (shapeR2' P acc n).cd t = callCodeR2 P acc (tapeOf t) := by
  simp only [shapeR2', shapeR2]

/-- `genN`: the seeds of `n` calls collide with mass at most `C(n,2) / 2^256`. -/
theorem genN_seed_collision (n : Nat) :
    mean (fun t : Fin n → State => if (shapeN2 n).Good t then (0 : ℚ) else 1) ≤
      (n.choose 2 : ℚ) / (2 : ℚ) ^ 256 := by
  have h := shape2_seed_collision (shapeN2 n)
  have e1 : (((shapeN2 n).nSeed.choose 2 : Nat) : ℚ) / (Fintype.card (shapeN2 n).Car : ℚ) =
      (n.choose 2 : ℚ) / (2 : ℚ) ^ 256 := by
    have c : ((Fintype.card (shapeN2 n).Car : Nat) : ℚ) = (2 : ℚ) ^ 256 := by
      rw [shapeN2_card]; norm_num
    have s : (shapeN2 n).nSeed = n := rfl
    rw [c, s]
  exact le_trans h (le_of_eq e1)

/-- `genR2`: the seeds of the `8 n` attempts of `n` calls collide with mass at most
`C(8n,2) / (2^256 - 1) = 4n(8n-1) / (2^256 - 1)`. -/
theorem genR2_seed_collision (P : PubData) (acc : AccFn) (n : Nat) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      if (shapeR2' P acc n).Good t then (0 : ℚ) else 1) ≤
      ((4 * n * (8 * n - 1) : Nat) : ℚ) / ((2 : ℚ) ^ 256 - 1) := by
  have h := shape2_seed_collision (shapeR2' P acc n)
  have e1 : (((shapeR2' P acc n).nSeed.choose 2 : Nat) : ℚ) /
      (Fintype.card (shapeR2' P acc n).Car : ℚ) =
      ((4 * n * (8 * n - 1) : Nat) : ℚ) / ((2 : ℚ) ^ 256 - 1) := by
    rw [shapeR2'_card]
    have s : (shapeR2' P acc n).nSeed = 8 * n := rfl
    rw [s, AspisRR.RoundSalt.choose_eight]
  exact le_trans h (le_of_eq e1)

/-- `genN`: for a fixed complete oracle, a view of at most `K` entries before call `m` has an
entry that is a derivation address of call `m` with mass at most `K / 2^256`. The view is that of
`viewS (sampleN (extTape t)) (callCodeN (extTape t))` (`shapeN2_smp`, `shapeN2_cd`). -/
theorem genN_touch (n : Nat) (H : Bytes → State) (C : CampN n) (m : Nat) (hm : m < n) (K : Nat)
    (budget : ∀ t : Fin n → State,
      (viewS ((shapeN2 n).smp t) ((shapeN2 n).cd t) H C m).1.length ≤ K) :
    mean (fun t : Fin n → State =>
      if TouchSeed (shapeN2 n) t H C m then (1 : ℚ) else 0) ≤ (K : ℚ) / (2 : ℚ) ^ 256 := by
  have h := shape2_touch (shapeN2 n) H C m hm K budget
  have e1 : (((shapeN2 n).nAtt : Nat) : ℚ) * K / (Fintype.card (shapeN2 n).Car : ℚ) =
      (K : ℚ) / (2 : ℚ) ^ 256 := by
    have c : ((Fintype.card (shapeN2 n).Car : Nat) : ℚ) = (2 : ℚ) ^ 256 := by
      rw [shapeN2_card]; norm_num
    have s : (shapeN2 n).nAtt = 1 := rfl
    rw [c, s]; norm_num
  exact le_trans h (le_of_eq e1)

/-- `genR2`: the same for the real run, over the family-0 derivation addresses of all `8`
attempts: mass at most `8 K / (2^256 - 1)`. The view is that of
`viewS (sampleR P acc (tapeOf t)) (callCodeR2 P acc (tapeOf t))` (`shapeR2'_smp`,
`shapeR2'_cd`). -/
theorem genR2_touch (P : PubData) (acc : AccFn) (n : Nat) (H : Bytes → State) (C : CampN n)
    (m : Nat) (hm : m < n) (K : Nat)
    (budget : ∀ t : Fin (8 * n) → RoundSalt2.NZ,
      (viewS ((shapeR2' P acc n).smp t) ((shapeR2' P acc n).cd t) H C m).1.length ≤ K) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      if TouchSeed (shapeR2' P acc n) t H C m then (1 : ℚ) else 0) ≤
      (8 * K : ℚ) / ((2 : ℚ) ^ 256 - 1) := by
  have h := shape2_touch (shapeR2' P acc n) H C m hm K budget
  have e1 : (((shapeR2' P acc n).nAtt : Nat) : ℚ) * K /
      (Fintype.card (shapeR2' P acc n).Car : ℚ) = (8 * K : ℚ) / ((2 : ℚ) ^ 256 - 1) := by
    rw [shapeR2'_card]
    have s : (shapeR2' P acc n).nAtt = 8 := rfl
    rw [s]; norm_num
  exact le_trans h (le_of_eq e1)

#print axioms pair_collision_gen
#print axioms seeds_not_inj_gen
#print axioms adaptive_guess_gen
#print axioms shape2_good_of_inj
#print axioms shape2_seed_collision
#print axioms shape2_touch
#print axioms genN_seed_collision
#print axioms genR2_seed_collision
#print axioms genN_touch
#print axioms genR2_touch
#print axioms shapeN2_smp
#print axioms shapeR2'_cd
end AspisRR.RoundSalt7
end
