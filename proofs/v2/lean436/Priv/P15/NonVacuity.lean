import Priv.P15.FreeDisjoint
import Priv.P14.Owner
import Priv.Referee.SoundGeometry

noncomputable section
namespace V2.ZK.P15
open Sound Sound.RO Sound.IOP Sound.IOP.Payment Honest Concrete
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-! ### 1. Symbolic base-field Poseidon2 mirror over `M`

All Poseidon2 permutation steps are defined symbolically over `M` and lifted to `F`
via `algebraMap M F`. Marking `externalM`, `fullM`, `partialRoundM`, and `blockState`
locally irreducible ensures no concrete fifth-power S-box chain is ever reduced by the kernel. -/

abbrev StateM := ℕ → M

def externalM (z : StateM) : StateM :=
  let mixed := fun i =>
    let j := 4 * (i / 4)
    let a := z j
    let b := z (j + 1)
    let c := z (j + 2)
    let d := z (j + 3)
    match i % 4 with
    | 0 => 2 * a + 3 * b + c + d
    | 1 => a + 2 * b + 3 * c + d
    | 2 => a + b + 2 * c + 3 * d
    | _ => 3 * a + b + c + 2 * d
  fun i => mixed i + ∑ g : Fin 6, mixed (4 * g.val + i % 4)

def fullM (r : ℕ) (z : StateM) : StateM :=
  externalM fun i => (z i + (((Payment.fullConstants[r]?.getD [])[i]?.getD 0 : ℕ) : M)) ^ 5

def partialRoundM (r : ℕ) (z : StateM) (u : M) : StateM :=
  let y := fun i => if i = 0 then (u + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z i
  let s := ∑ j : Fin 24, y j.val
  fun i => if i = 0 then s - 2 * y 0 else s + 2 ^ (i - 1) * y i

private def liftState (z : StateM) : Payment.State := fun c => algebraMap M F (z c)

private theorem externalM_map (z : StateM) (i : ℕ) :
    algebraMap M F (externalM z i) = Payment.external (liftState z) i := by
  have hm : ∀ k, algebraMap M F
      (match k % 4 with
       | 0 => 2 * z (4 * (k / 4)) + 3 * z (4 * (k / 4) + 1) + z (4 * (k / 4) + 2) + z (4 * (k / 4) + 3)
       | 1 => z (4 * (k / 4)) + 2 * z (4 * (k / 4) + 1) + 3 * z (4 * (k / 4) + 2) + z (4 * (k / 4) + 3)
       | 2 => z (4 * (k / 4)) + z (4 * (k / 4) + 1) + 2 * z (4 * (k / 4) + 2) + 3 * z (4 * (k / 4) + 3)
       | _ => 3 * z (4 * (k / 4)) + z (4 * (k / 4) + 1) + z (4 * (k / 4) + 2) + 2 * z (4 * (k / 4) + 3)) =
      (match k % 4 with
       | 0 => 2 * liftState z (4 * (k / 4)) + 3 * liftState z (4 * (k / 4) + 1) + liftState z (4 * (k / 4) + 2) + liftState z (4 * (k / 4) + 3)
       | 1 => liftState z (4 * (k / 4)) + 2 * liftState z (4 * (k / 4) + 1) + 3 * liftState z (4 * (k / 4) + 2) + liftState z (4 * (k / 4) + 3)
       | 2 => liftState z (4 * (k / 4)) + liftState z (4 * (k / 4) + 1) + 2 * liftState z (4 * (k / 4) + 2) + 3 * liftState z (4 * (k / 4) + 3)
       | _ => 3 * liftState z (4 * (k / 4)) + liftState z (4 * (k / 4) + 1) + liftState z (4 * (k / 4) + 2) + 2 * liftState z (4 * (k / 4) + 3)) := by
    intro k
    dsimp only [liftState]
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> rw [h] <;> simp only [map_add, map_mul, map_ofNat]
  unfold externalM Payment.external
  rw [map_add, map_sum]
  exact congrArg₂ (· + ·) (hm i) (Finset.sum_congr rfl fun g _ => hm (4 * g.val + i % 4))

private theorem fullM_map (r : ℕ) (z : StateM) (i : ℕ) :
    algebraMap M F (fullM r z i) = Payment.full r (liftState z) i := by
  unfold fullM Payment.full
  rw [externalM_map]
  congr 1
  funext k
  simp only [liftState, map_pow, map_add, map_natCast]

private theorem partialRoundM_map (r : ℕ) (z : StateM) (u : M) (i : ℕ) :
    algebraMap M F (partialRoundM r z u i) = Payment.partialRound r (liftState z) (algebraMap M F u) i := by
  unfold partialRoundM Payment.partialRound
  have hy : ∀ k, algebraMap M F
      (if k = 0 then (u + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z k) =
      (if k = 0 then (algebraMap M F u + ((Payment.partialConstants[r]?.getD 0 : ℕ) : F)) ^ 5 else liftState z k) := by
    intro k
    by_cases hk : k = 0
    · rw [if_pos hk, if_pos hk]; simp only [map_pow, map_add, map_natCast]
    · rw [if_neg hk, if_neg hk]; rfl
  have hsum : algebraMap M F (∑ j : Fin 24,
        if j.val = 0 then (u + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j.val) =
      ∑ j : Fin 24,
        if j.val = 0 then (algebraMap M F u + ((Payment.partialConstants[r]?.getD 0 : ℕ) : F)) ^ 5 else liftState z j.val := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => hy j.val
  dsimp only
  by_cases hi : i = 0
  · rw [if_pos hi, if_pos hi, map_sub, map_mul, map_ofNat, hsum, hy 0]
  · rw [if_neg hi, if_neg hi, if_neg hi, if_neg hi, map_add, map_mul, map_pow, map_ofNat, hsum]; rfl

attribute [local irreducible] externalM fullM partialRoundM

def quadFill (r0 : ℕ) (s : StateM) : StateM :=
  let u := partialRoundM r0 s (s 0)
  let v := partialRoundM (r0 + 1) u (u 0)
  let w := partialRoundM (r0 + 2) v (v 0)
  fun c =>
    if c < 24 then s c
    else if c = 24 then u 0
    else if c = 25 then v 0
    else if c = 26 then w 0
    else 0

def quadNext (r0 : ℕ) (s : StateM) : StateM :=
  let u := partialRoundM r0 s (s 0)
  let v := partialRoundM (r0 + 1) u (u 0)
  let w := partialRoundM (r0 + 2) v (v 0)
  partialRoundM (r0 + 3) w (w 0)

def pairNext (r0 : ℕ) (s : StateM) : StateM :=
  let u := partialRoundM r0 s (s 0)
  partialRoundM (r0 + 1) u (u 0)

def blockState (init abs : StateM) : ℕ → StateM
  | 0 => init
  | 1 => fullM 1 (fullM 0 (externalM fun i => if i < 14 then init i + abs i else init i))
  | 2 => fullM 3 (fullM 2 (blockState init abs 1))
  | 3 => quadNext 0 (blockState init abs 2)
  | 4 => quadNext 4 (blockState init abs 3)
  | 5 => quadNext 8 (blockState init abs 4)
  | 6 => quadNext 12 (blockState init abs 5)
  | 7 => pairNext 16 (blockState init abs 6)
  | 8 => pairNext 18 (blockState init abs 7)
  | 9 => pairNext 20 (blockState init abs 8)
  | 10 => fullM 5 (fullM 4 (blockState init abs 9))
  | 11 => fullM 7 (fullM 6 (blockState init abs 10))
  | _ => 0

private theorem blockState_zero (init abs : StateM) : blockState init abs 0 = init := by
  rw [blockState]

def blockRowM (init abs : StateM) (lr : ℕ) : StateM :=
  if 2 ≤ lr ∧ lr ≤ 5 then quadFill (4 * (lr - 2)) (blockState init abs lr)
  else if lr < 12 then fun c => if c < 24 then blockState init abs lr c else 0
  else if lr = 12 then fun c => if c < 24 then abs c else 0
  else 0

private theorem ext_congr {z₁ z₂ : Payment.State} (hz : ∀ c < 24, z₁ c = z₂ c) :
    ∀ c < 24, Payment.external z₁ c = Payment.external z₂ c := by
  have hm : ∀ i < 24,
      (match i % 4 with
       | 0 => 2 * z₁ (4 * (i / 4)) + 3 * z₁ (4 * (i / 4) + 1) + z₁ (4 * (i / 4) + 2) + z₁ (4 * (i / 4) + 3)
       | 1 => z₁ (4 * (i / 4)) + 2 * z₁ (4 * (i / 4) + 1) + 3 * z₁ (4 * (i / 4) + 2) + z₁ (4 * (i / 4) + 3)
       | 2 => z₁ (4 * (i / 4)) + z₁ (4 * (i / 4) + 1) + 2 * z₁ (4 * (i / 4) + 2) + 3 * z₁ (4 * (i / 4) + 3)
       | _ => 3 * z₁ (4 * (i / 4)) + z₁ (4 * (i / 4) + 1) + z₁ (4 * (i / 4) + 2) + 2 * z₁ (4 * (i / 4) + 3)) =
      (match i % 4 with
       | 0 => 2 * z₂ (4 * (i / 4)) + 3 * z₂ (4 * (i / 4) + 1) + z₂ (4 * (i / 4) + 2) + z₂ (4 * (i / 4) + 3)
       | 1 => z₂ (4 * (i / 4)) + 2 * z₂ (4 * (i / 4) + 1) + 3 * z₂ (4 * (i / 4) + 2) + z₂ (4 * (i / 4) + 3)
       | 2 => z₂ (4 * (i / 4)) + z₂ (4 * (i / 4) + 1) + 2 * z₂ (4 * (i / 4) + 2) + 3 * z₂ (4 * (i / 4) + 3)
       | _ => 3 * z₂ (4 * (i / 4)) + z₂ (4 * (i / 4) + 1) + z₂ (4 * (i / 4) + 2) + 2 * z₂ (4 * (i / 4) + 3)) := by
    intro i hi
    rw [hz (4 * (i / 4)) (by omega), hz (4 * (i / 4) + 1) (by omega),
        hz (4 * (i / 4) + 2) (by omega), hz (4 * (i / 4) + 3) (by omega)]
  intro c hc
  unfold Payment.external
  exact congrArg₂ (· + ·) (hm c hc) (Finset.sum_congr rfl fun k _ => hm (4 * k.val + c % 4) (by omega))

private theorem fl_congr (r : ℕ) {z₁ z₂ : Payment.State} (hz : ∀ c < 24, z₁ c = z₂ c) :
    ∀ c < 24, Payment.full r z₁ c = Payment.full r z₂ c :=
  ext_congr fun i hi => by simp only [hz i hi]

private theorem pr_congr (r : ℕ) {z₁ z₂ : Payment.State} {u₁ u₂ : F}
    (hz : ∀ c < 24, z₁ c = z₂ c) (hu : u₁ = u₂) :
    ∀ c < 24, Payment.partialRound r z₁ u₁ c = Payment.partialRound r z₂ u₂ c := by
  intro c hc
  unfold Payment.partialRound
  have hy : ∀ j : Fin 24,
      (if j.val = 0 then (u₁ + ((Payment.partialConstants[r]?.getD 0 : ℕ) : F)) ^ 5 else z₁ j.val) =
      (if j.val = 0 then (u₂ + ((Payment.partialConstants[r]?.getD 0 : ℕ) : F)) ^ 5 else z₂ j.val) := by
    intro j; by_cases hj : j.val = 0
    · rw [if_pos hj, if_pos hj, hu]
    · rw [if_neg hj, if_neg hj, hz j.val j.isLt]
  have hs : (∑ j : Fin 24, if j.val = 0 then (u₁ + ((Payment.partialConstants[r]?.getD 0 : ℕ) : F)) ^ 5 else z₁ j.val) =
      (∑ j : Fin 24, if j.val = 0 then (u₂ + ((Payment.partialConstants[r]?.getD 0 : ℕ) : F)) ^ 5 else z₂ j.val) :=
    Finset.sum_congr rfl fun j _ => hy j
  dsimp only
  by_cases hc0 : c = 0
  · rw [if_pos hc0, if_pos hc0, hs, if_pos rfl, if_pos rfl, hu]
  · rw [if_neg hc0, if_neg hc0, hs, if_neg hc0, if_neg hc0, hz c hc]

private theorem quad_step_eq (r0 : ℕ) (s : StateM) :
    (∀ c < 24, (Payment.quad r0 (liftState (quadFill r0 s))).1 c = liftState (quadNext r0 s) c) ∧
    (∀ c : Fin 4, (Payment.quad r0 (liftState (quadFill r0 s))).2 c.val = 0) := by
  let uM := partialRoundM r0 s (s 0)
  let vM := partialRoundM (r0 + 1) uM (uM 0)
  let wM := partialRoundM (r0 + 2) vM (vM 0)
  have hz24 : ∀ c < 24, liftState (quadFill r0 s) c = liftState s c := fun c hc => by
    simp [liftState, quadFill, hc]
  have hz_24 : liftState (quadFill r0 s) 24 = liftState uM 0 := by simp [liftState, quadFill, uM]
  have hz_25 : liftState (quadFill r0 s) 25 = liftState vM 0 := by simp [liftState, quadFill, vM, uM]
  have hz_26 : liftState (quadFill r0 s) 26 = liftState wM 0 := by simp [liftState, quadFill, wM, vM, uM]
  have hu : ∀ c < 24, Payment.partialRound r0 (liftState (quadFill r0 s)) (liftState (quadFill r0 s) 0) c =
      liftState uM c := fun c hc => by
    dsimp only [liftState, uM]; rw [partialRoundM_map]; exact pr_congr r0 hz24 (hz24 0 (by decide)) c hc
  have hv : ∀ c < 24, Payment.partialRound (r0 + 1)
        (Payment.partialRound r0 (liftState (quadFill r0 s)) (liftState (quadFill r0 s) 0))
        (liftState (quadFill r0 s) 24) c = liftState vM c := fun c hc => by
    dsimp only [liftState, vM]; rw [partialRoundM_map]; exact pr_congr (r0 + 1) hu hz_24 c hc
  have hw : ∀ c < 24, Payment.partialRound (r0 + 2)
        (Payment.partialRound (r0 + 1)
          (Payment.partialRound r0 (liftState (quadFill r0 s)) (liftState (quadFill r0 s) 0))
          (liftState (quadFill r0 s) 24))
        (liftState (quadFill r0 s) 25) c = liftState wM c := fun c hc => by
    dsimp only [liftState, wM]; rw [partialRoundM_map]; exact pr_congr (r0 + 2) hv hz_25 c hc
  unfold Payment.quad
  refine ⟨fun c hc => ?_, fun c => ?_⟩
  · dsimp only [liftState, quadNext]
    rw [partialRoundM_map]
    exact pr_congr (r0 + 3) hw hz_26 c hc
  · fin_cases c
    · change liftState (quadFill r0 s) 24 -
        Payment.partialRound r0 (liftState (quadFill r0 s)) (liftState (quadFill r0 s) 0) 0 = 0
      rw [hz_24, hu 0 (by decide), sub_self]
    · change liftState (quadFill r0 s) 25 -
        Payment.partialRound (r0 + 1)
          (Payment.partialRound r0 (liftState (quadFill r0 s)) (liftState (quadFill r0 s) 0))
          (liftState (quadFill r0 s) 24) 0 = 0
      rw [hz_25, hv 0 (by decide), sub_self]
    · change liftState (quadFill r0 s) 26 -
        Payment.partialRound (r0 + 2)
          (Payment.partialRound (r0 + 1)
            (Payment.partialRound r0 (liftState (quadFill r0 s)) (liftState (quadFill r0 s) 0))
            (liftState (quadFill r0 s) 24))
          (liftState (quadFill r0 s) 25) 0 = 0
      rw [hz_26, hw 0 (by decide), sub_self]
    · rfl

private theorem pair_step_eq (r0 : ℕ) (s z : StateM) (hz : ∀ c < 24, z c = s c) :
    ∀ c < 24,
      Payment.partialRound (r0 + 1) (Payment.partialRound r0 (liftState z) (liftState z 0))
        (Payment.partialRound r0 (liftState z) (liftState z 0) 0) c =
      liftState (pairNext r0 s) c := by
  let uM := partialRoundM r0 s (s 0)
  have hz' : ∀ c < 24, liftState z c = liftState s c := fun c hc => congrArg (algebraMap M F) (hz c hc)
  have hu : ∀ c < 24, Payment.partialRound r0 (liftState z) (liftState z 0) c = liftState uM c :=
    fun c hc => by dsimp only [liftState, uM]; rw [partialRoundM_map]; exact pr_congr r0 hz' (hz' 0 (by decide)) c hc
  intro c hc
  dsimp only [liftState, pairNext]
  rw [partialRoundM_map]
  exact pr_congr (r0 + 1) hu (hu 0 (by decide)) c hc

private theorem pack_zero_of_eq {f₁ f₂ : Payment.State} (g : ℕ)
    (h : ∀ i : Fin 4, f₁ (4 * g + i.val) = f₂ (4 * g + i.val)) :
    Payment.pack f₁ g - Payment.pack f₂ g = 0 := by
  rw [sub_eq_zero]
  unfold Payment.pack
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h i)

private theorem pack_zero_of_zero {f : Payment.State} (h : ∀ i : Fin 4, f i.val = 0) :
    Payment.pack f 0 = 0 := by
  unfold Payment.pack
  apply Finset.sum_eq_zero
  intro i _
  simp only [mul_zero, zero_add, h i, mul_zero]

private theorem blockRowM_lt24 (init abs : StateM) (lr : ℕ) (hlr : lr < 12) (c : ℕ) (hc : c < 24) :
    blockRowM init abs lr c = blockState init abs lr c := by
  unfold blockRowM
  by_cases h1 : 2 ≤ lr ∧ lr ≤ 5
  · rw [if_pos h1]; simp [quadFill, hc]
  · rw [if_neg h1, if_pos hlr, if_pos hc]

private theorem blockRowM_poseidon (init abs : StateM) (b lr g : ℕ) (hb : b < 57) (hlr : lr < 11) :
    Payment.poseidon (16 * b + lr)
      (liftState (blockRowM init abs lr))
      (liftState (blockRowM init abs (lr + 1)))
      (liftState (blockRowM init abs (lr ^^^ 12))) g = 0 := by
  have hdiv : (16 * b + lr) / 16 = b := by omega
  have hmod : (16 * b + lr) % 16 = lr := by omega
  unfold Payment.poseidon
  dsimp only
  rw [hdiv, hmod, if_pos ⟨hb, hlr⟩]
  have hnext24 : ∀ c < 24, liftState (blockRowM init abs (lr + 1)) c =
      liftState (blockState init abs (lr + 1)) c :=
    fun c hc => congrArg (algebraMap M F) (blockRowM_lt24 init abs (lr + 1) (by omega) c hc)
  have hcur24 : ∀ c < 24, liftState (blockRowM init abs lr) c =
      liftState (blockState init abs lr) c :=
    fun c hc => congrArg (algebraMap M F) (blockRowM_lt24 init abs lr (by omega) c hc)
  have hstep :
      (∀ c < 24, (Payment.step lr (liftState (blockRowM init abs lr))
          (liftState (blockRowM init abs (lr ^^^ 12)))).1 c =
        liftState (blockState init abs (lr + 1)) c) ∧
      (∀ c : Fin 4, (Payment.step lr (liftState (blockRowM init abs lr))
          (liftState (blockRowM init abs (lr ^^^ 12)))).2 c.val = 0) := by
    interval_cases lr
    · refine ⟨fun c hc => ?_, fun _ => by unfold Payment.step; simp⟩
      unfold Payment.step; rw [if_pos rfl]; dsimp only [liftState]
      rw [blockState, fullM_map]
      refine fl_congr 1 (fun i hi => ?_) c hc
      dsimp only [liftState]; rw [fullM_map]
      refine fl_congr 0 (fun j hj => ?_) i hi
      dsimp only [liftState]; rw [externalM_map]
      refine ext_congr (fun k hk => ?_) j hj
      by_cases h14 : k < 14
      · rw [if_pos h14]; simp only [liftState, if_pos h14, map_add]
        rw [blockRowM_lt24 init abs 0 (by decide) k hk, blockState_zero]
        have hx : blockRowM init abs (0 ^^^ 12) k = abs k := by
          rw [show (0 : ℕ) ^^^ 12 = 12 by decide]; simp [blockRowM, hk]
        rw [hx]
      · rw [if_neg h14]; simp only [liftState, if_neg h14]
        rw [blockRowM_lt24 init abs 0 (by decide) k hk, blockState_zero]
    · refine ⟨fun c hc => ?_, fun _ => by unfold Payment.step; simp⟩
      unfold Payment.step; rw [if_neg (by decide), if_pos rfl]; dsimp only [liftState]
      rw [blockState, fullM_map]
      refine fl_congr 3 (fun i hi => ?_) c hc
      dsimp only [liftState]; rw [fullM_map]
      exact fl_congr 2 hcur24 i hi
    · have hq : blockRowM init abs 2 = quadFill 0 (blockState init abs 2) := by unfold blockRowM; simp
      unfold Payment.step
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), show 4 * (2 - 2) = 0 from rfl, hq]
      have hbs : blockState init abs 3 = quadNext 0 (blockState init abs 2) := by conv_lhs => rw [blockState]
      rw [hbs]; exact quad_step_eq 0 (blockState init abs 2)
    · have hq : blockRowM init abs 3 = quadFill 4 (blockState init abs 3) := by unfold blockRowM; simp
      unfold Payment.step
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), show 4 * (3 - 2) = 4 from rfl, hq]
      have hbs : blockState init abs 4 = quadNext 4 (blockState init abs 3) := by conv_lhs => rw [blockState]
      rw [hbs]; exact quad_step_eq 4 (blockState init abs 3)
    · have hq : blockRowM init abs 4 = quadFill 8 (blockState init abs 4) := by unfold blockRowM; simp
      unfold Payment.step
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), show 4 * (4 - 2) = 8 from rfl, hq]
      have hbs : blockState init abs 5 = quadNext 8 (blockState init abs 4) := by conv_lhs => rw [blockState]
      rw [hbs]; exact quad_step_eq 8 (blockState init abs 4)
    · have hq : blockRowM init abs 5 = quadFill 12 (blockState init abs 5) := by unfold blockRowM; simp
      unfold Payment.step
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), show 4 * (5 - 2) = 12 from rfl, hq]
      have hbs : blockState init abs 6 = quadNext 12 (blockState init abs 5) := by conv_lhs => rw [blockState]
      rw [hbs]; exact quad_step_eq 12 (blockState init abs 5)
    · unfold Payment.step
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide),
        show 16 + 2 * (6 - 6) = 16 from rfl]
      have hbs : blockState init abs 7 = pairNext 16 (blockState init abs 6) := by conv_lhs => rw [blockState]
      rw [hbs]
      exact ⟨pair_step_eq 16 (blockState init abs 6) _ (fun c hc => blockRowM_lt24 init abs 6 (by decide) c hc), fun _ => rfl⟩
    · unfold Payment.step
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide),
        show 16 + 2 * (7 - 6) = 18 from rfl]
      have hbs : blockState init abs 8 = pairNext 18 (blockState init abs 7) := by conv_lhs => rw [blockState]
      rw [hbs]
      exact ⟨pair_step_eq 18 (blockState init abs 7) _ (fun c hc => blockRowM_lt24 init abs 7 (by decide) c hc), fun _ => rfl⟩
    · unfold Payment.step
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide),
        show 16 + 2 * (8 - 6) = 20 from rfl]
      have hbs : blockState init abs 9 = pairNext 20 (blockState init abs 8) := by conv_lhs => rw [blockState]
      rw [hbs]
      exact ⟨pair_step_eq 20 (blockState init abs 8) _ (fun c hc => blockRowM_lt24 init abs 8 (by decide) c hc), fun _ => rfl⟩
    · refine ⟨fun c hc => ?_, fun _ => by unfold Payment.step; simp⟩
      unfold Payment.step
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        show 4 + 2 * (9 - 9) = 4 from rfl]
      dsimp only [liftState]
      rw [blockState, fullM_map]
      refine fl_congr 5 (fun i hi => ?_) c hc
      dsimp only [liftState]; rw [fullM_map]
      exact fl_congr 4 hcur24 i hi
    · refine ⟨fun c hc => ?_, fun _ => by unfold Payment.step; simp⟩
      unfold Payment.step
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        show 4 + 2 * (10 - 9) = 6 from rfl]
      dsimp only [liftState]
      rw [blockState, fullM_map]
      refine fl_congr 7 (fun i hi => ?_) c hc
      dsimp only [liftState]; rw [fullM_map]
      exact fl_congr 6 hcur24 i hi
  by_cases hg : g < 6
  · rw [if_pos hg]
    exact pack_zero_of_eq g fun i =>
      (hnext24 (4 * g + i.val) (by omega)).trans (hstep.1 (4 * g + i.val) (by omega)).symm
  · rw [if_neg hg]
    exact pack_zero_of_zero hstep.2

private theorem poseidon_state_congr (r g : ℕ) {z₁ z₂ y₁ y₂ x₁ x₂ : Payment.State}
    (hz : ∀ c < 27, z₁ c = z₂ c) (hy : ∀ c < 24, y₁ c = y₂ c) (hx : ∀ c < 14, x₁ c = x₂ c) :
    Payment.poseidon r z₁ y₁ x₁ g = Payment.poseidon r z₂ y₂ x₂ g := by
  unfold Payment.poseidon
  dsimp only
  by_cases hcond : r / 16 < 57 ∧ r % 16 < 11
  · rw [if_pos hcond, if_pos hcond]
    have hz24 : ∀ c < 24, z₁ c = z₂ c := fun c hc => hz c (by omega)
    have hstep :
        (∀ c < 24, (Payment.step (r % 16) z₁ x₁).1 c = (Payment.step (r % 16) z₂ x₂).1 c) ∧
        (∀ c < 4,  (Payment.step (r % 16) z₁ x₁).2 c = (Payment.step (r % 16) z₂ x₂).2 c) := by
      unfold Payment.step
      by_cases h0 : r % 16 = 0
      · rw [if_pos h0, if_pos h0]
        refine ⟨fl_congr 1 (fl_congr 0 (ext_congr fun c hc => ?_)), fun _ _ => rfl⟩
        by_cases h14 : c < 14
        · rw [if_pos h14, if_pos h14, hz24 c hc, hx c h14]
        · rw [if_neg h14, if_neg h14, hz24 c hc]
      · rw [if_neg h0, if_neg h0]
        by_cases h1 : r % 16 = 1
        · rw [if_pos h1, if_pos h1]; exact ⟨fl_congr 3 (fl_congr 2 hz24), fun _ _ => rfl⟩
        · rw [if_neg h1, if_neg h1]
          by_cases h5 : r % 16 ≤ 5
          · rw [if_pos h5, if_pos h5]
            unfold Payment.quad
            have hu := pr_congr (4 * (r % 16 - 2)) hz24 (hz24 0 (by decide))
            have hv := pr_congr (4 * (r % 16 - 2) + 1) hu (hz 24 (by decide))
            have hw := pr_congr (4 * (r % 16 - 2) + 2) hv (hz 25 (by decide))
            have hn := pr_congr (4 * (r % 16 - 2) + 3) hw (hz 26 (by decide))
            refine ⟨hn, fun c _ => ?_⟩
            match c with
            | 0 => exact congrArg₂ (· - ·) (hz 24 (by decide)) (hu 0 (by decide))
            | 1 => exact congrArg₂ (· - ·) (hz 25 (by decide)) (hv 0 (by decide))
            | 2 => exact congrArg₂ (· - ·) (hz 26 (by decide)) (hw 0 (by decide))
            | _ + 3 => rfl
          · rw [if_neg h5, if_neg h5]
            by_cases h8 : r % 16 ≤ 8
            · rw [if_pos h8, if_pos h8]
              have hu := pr_congr (16 + 2 * (r % 16 - 6)) hz24 (hz24 0 (by decide))
              exact ⟨pr_congr (16 + 2 * (r % 16 - 6) + 1) hu (hu 0 (by decide)), fun _ _ => rfl⟩
            · rw [if_neg h8, if_neg h8]
              exact ⟨fl_congr (4 + 2 * (r % 16 - 9) + 1) (fl_congr (4 + 2 * (r % 16 - 9)) hz24), fun _ _ => rfl⟩
    by_cases hg : g < 6
    · rw [if_pos hg, if_pos hg]
      refine congrArg₂ (· - ·) ?_ ?_
      · unfold Payment.pack; exact Finset.sum_congr rfl fun i _ => congrArg _ (hy (4 * g + i.val) (by omega))
      · unfold Payment.pack; exact Finset.sum_congr rfl fun i _ => congrArg _ (hstep.1 (4 * g + i.val) (by omega))
    · rw [if_neg hg, if_neg hg]
      unfold Payment.pack
      exact Finset.sum_congr rfl fun i _ => congrArg _ (by
        simp only [mul_zero, zero_add]; exact hstep.2 i.val i.isLt)
  · rw [if_neg hcond, if_neg hcond]

/-! ### 2. Concrete withdrawal statement and logical-order witness trace -/

def bitM (n j : ℕ) : M := if n.testBit j then 1 else 0

def wSk : StateM := fun c => if c < 10 then ((7 + c : ℕ) : M) else 0
def wInit0 : StateM := fun c => if c = 14 then (0x41530001 : M) else if c = 15 then (10 : M) else 0
def wPk : StateM := blockState wInit0 wSk 11

def wInit1 : StateM := fun c => if c = 14 then (0x41530003 : M) else if c = 15 then (22 : M) else 0
def wAbs1 : StateM := fun c => if c < 10 then wPk c else if c < 14 then ((100 + c : ℕ) : M) else 0
def wOut1 : StateM := blockState wInit1 wAbs1 11
def wAbs2 : StateM := fun c =>
  if c < 6 then ((200 + c : ℕ) : M) else if c = 6 then (187 : M) else if c = 7 then (1 : M) else 0
def wOut2 : StateM := blockState wOut1 wAbs2 11

def wInit25 : StateM := fun c => if c = 14 then (0x41530002 : M) else if c = 15 then (20 : M) else 0
def wAbs25 : StateM := fun c => if c < 10 then wSk c else if c < 14 then ((100 + c : ℕ) : M) else 0
def wOut25 : StateM := blockState wInit25 wAbs25 11
def wAbs26 : StateM := fun c => if c < 6 then ((200 + c : ℕ) : M) else 0
def wOut26 : StateM := blockState wOut25 wAbs26 11

def wAbs30 : StateM := fun c => if c < 10 then wPk c else if c < 14 then ((300 + c : ℕ) : M) else 0
def wOut30 : StateM := blockState wInit1 wAbs30 11
def wAbs31 : StateM := fun c =>
  if c < 6 then ((400 + c : ℕ) : M) else if c = 6 then (50 : M) else if c = 7 then (1 : M) else 0
def wOut31 : StateM := blockState wOut30 wAbs31 11

def wNodeInit (sib : StateM) : StateM :=
  fun c => if 10 ≤ c ∧ c < 20 then sib (c - 10) else if c = 23 then (0x41531005 : M) else 0

def wDigestAbs (d : StateM) : StateM :=
  fun c => if c < 10 then d c else 0

def wMerkleHash : ℕ → StateM
  | 0 => wOut2
  | m + 1 => blockState (wNodeInit 0) (wDigestAbs (wMerkleHash m)) 11

def wEmptyState (level : ℕ) : StateM :=
  fun c => if c < 10 then (((Payment.emptyRoots[level]?.getD [])[c]?.getD 0 : ℕ) : M) else 0

def wAfter0 : StateM := blockState (wNodeInit 0) (wDigestAbs wOut31) 11

def wAppHash : ℕ → StateM
  | 0 => wAfter0
  | level + 1 => blockState (wNodeInit (wEmptyState level)) (wDigestAbs (wAppHash level)) 11

def wBlockInit (b : ℕ) : StateM :=
  if b = 0 then wInit0
  else if b = 1 then wInit1
  else if b = 2 then wOut1
  else if 4 ≤ b ∧ b < 25 then wNodeInit 0
  else if b = 25 then wInit25
  else if b = 26 then wOut25
  else if b = 30 then wInit1
  else if b = 31 then wOut30
  else if b = 33 then wNodeInit 0
  else if 34 ≤ b ∧ b < 54 then wNodeInit (wEmptyState (b - 34))
  else if 54 ≤ b ∧ b < 57 then wNodeInit 0
  else 0

def wBlockAbs (b : ℕ) : StateM :=
  if b = 0 then wSk
  else if b = 1 then wAbs1
  else if b = 2 then wAbs2
  else if 4 ≤ b ∧ b < 25 then wDigestAbs (wMerkleHash (b - 4))
  else if b = 25 then wAbs25
  else if b = 26 then wAbs26
  else if b = 30 then wAbs30
  else if b = 31 then wAbs31
  else if b = 33 then wDigestAbs wOut31
  else if 34 ≤ b ∧ b < 54 then wDigestAbs (wAppHash (b - 34))
  else if 54 ≤ b ∧ b < 57 then wDigestAbs (wMerkleHash (b - 33))
  else 0

def wTraceRaw (r c : ℕ) : M :=
  if r / 16 < 57 then blockRowM (wBlockInit (r / 16)) (wBlockAbs (r / 16)) (r % 16) c
  else if r / 16 < 63 then
    let m := (r - 912) / 4
    if r % 4 = 1 then
      if 1 ≤ c ∧ c < 11 then wMerkleHash m (c - 1) else 0
    else if r % 4 = 2 then
      if c < 10 then wMerkleHash m c else 0
    else 0
  else if r = 1008 then if c < 10 then bitM 187 c else if c = 10 then 187 else 0
  else if r = 1009 then if c < 10 then bitM 187 (10 + c) else 0
  else if r = 1020 then if c < 10 then bitM 187 (20 + c) else 0
  else if r = 1010 then if c < 10 then bitM 100 c else if c = 10 then 100 else 0
  else if r = 1011 then if c < 10 then bitM 100 (10 + c) else 0
  else if r = 1022 then if c < 10 then bitM 100 (20 + c) else 0
  else if r = 1012 then if c < 10 then bitM 50 c else if c = 10 then 50 else 0
  else if r = 1013 then if c < 10 then bitM 50 (10 + c) else 0
  else if r = 1016 then if c < 10 then bitM 50 (20 + c) else 0
  else if r = 1014 then
    if c = 0 then 187 else if c = 1 then 100 else if c = 2 then 87
    else if c < 19 then bitM 87 (c - 3) else 0
  else if r = 1015 then
    if c = 0 then 87 else if c = 1 then 50
    else if c < 16 then bitM 87 (c + 14) else 0
  else 0

def wTraceLog : IOP.Witness M := fun c i =>
  if (Payment.number i).val = 1023 then
    -(∑ r ∈ Finset.univ.erase (⟨1023, by decide⟩ : Fin 1024),
      if Concrete.inactive (Payment.swapDigits r).val then wTraceRaw r.val c.val else 0)
  else wTraceRaw (Payment.number i).val c.val

def wAddrOne : Payment.Address := fun _ => ⟨1, by decide⟩

def wData : Payment.Public where
  transfer := false
  asset := 1
  fee := 37
  amount := 100
  anchor := fun k => wMerkleHash 24 k.val
  nullifier := fun k => wOut26 k.val
  recipient := fun _ => 0
  change := fun k => wOut31 k.val
  nextRoot := fun k => wAppHash 20 k.val
  appendIndex := 0
  frontier := Payment.emptyAt
  after := fun j => if j = 0 then (fun k => wAfter0 k.val) else Payment.emptyAt j
  pool := wAddrOne
  domain := wAddrOne
  payout := wAddrOne
  destination := wAddrOne
  livePool := wAddrOne
  liveDomain := wAddrOne
  sequenceNumber := 0
  next := 1
  current := Payment.emptyAt 20

theorem wAddrOne_ne_zero : wAddrOne ≠ 0 := by
  intro h
  have h0 : wAddrOne 0 = 0 := congrFun h 0
  exact absurd (congrArg Fin.val h0) (by decide)

theorem wData_validPublic : Payment.validPublic wData := by
  have hcarry : Payment.carry wData.toStatement = 0 := by
    unfold Payment.carry wData; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨wAddrOne_ne_zero, wAddrOne_ne_zero, by decide, ?_, ?_⟩
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h wAddrOne_ne_zero
    · intro _; exact ⟨by decide, by decide, wAddrOne_ne_zero⟩
  · refine ⟨rfl, rfl, rfl, by decide, rfl, fun j hj hne => ?_⟩
    rw [hcarry] at hne ⊢
    simp [wData, hne]
  · refine ⟨by decide, fun _ => rfl, fun j _ _ => rfl⟩
  · refine ⟨by decide, ?_, fun j hj hbit => ?_⟩
    · intro h; exact absurd h (by decide)
    · have hj0 : j ≠ 0 := by
        intro h0; subst h0; exact absurd hbit (by decide)
      simp [wData, hj0]

def wPublic : PublicPayment where
  data := wData
  valid := wData_validPublic
  envelope := ⟨⟨0, by decide⟩, wAddrOne, ⟨0, by decide⟩⟩
  fingerprints := fun _ => 0

abbrev wStmt : Payment.Statement := wData.toStatement

/-! ### 3. Validity of `wTraceLog` under `Payment.relation wStmt probeGeometry` and normality -/

private theorem wCell_eq (r c : ℕ) (hr : r < 1023) (hc : c < 27) :
    Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r c =
      algebraMap M F (wTraceRaw r c) := by
  have hr1024 : r % 1024 = r := Nat.mod_eq_of_lt (by omega)
  have hc27 : c % 27 = c := Nat.mod_eq_of_lt hc
  unfold Payment.cell Payment.ordered wTraceLog
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, hr1024, hc27,
    Nat.ne_of_lt hr, ↓reduceIte]
  rfl

private theorem wCell_block_eq (b lr c : ℕ) (hb : b < 57) (hlr : lr < 16) (hc : c < 27) :
    Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (16 * b + lr) c =
      algebraMap M F (blockRowM (wBlockInit b) (wBlockAbs b) lr c) := by
  rw [wCell_eq (16 * b + lr) c (by omega) hc]
  unfold wTraceRaw
  have hdiv : (16 * b + lr) / 16 = b := by omega
  have hmod : (16 * b + lr) % 16 = lr := by omega
  rw [hdiv, hmod, if_pos hb]

private theorem xor12_fin : ∀ b : Fin 64, ∀ lr : Fin 16,
    (16 * b.val + lr.val) ^^^ 12 = 16 * b.val + (lr.val ^^^ 12) := by
  decide

private theorem xor12_lt16 : ∀ lr : Fin 16, lr.val ^^^ 12 < 16 := by
  decide

private theorem poseidon_zero (r g : ℕ) (_hr : r < 1024) :
    Payment.poseidon r
      (Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r)
      (Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (r + 1))
      (Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (r ^^^ 12)) g = 0 := by
  by_cases hcond : r / 16 < 57 ∧ r % 16 < 11
  · rcases hcond with ⟨hb, hlr⟩
    let b := r / 16
    let lr := r % 16
    have hr_eq : r = 16 * b + lr := by omega
    have hr1_eq : r + 1 = 16 * b + (lr + 1) := by omega
    have hrx_eq : r ^^^ 12 = 16 * b + (lr ^^^ 12) := by
      conv_lhs => rw [hr_eq]
      exact xor12_fin ⟨b, by omega⟩ ⟨lr, by omega⟩
    have hxr_lt : lr ^^^ 12 < 16 := xor12_lt16 ⟨lr, by omega⟩
    rw [poseidon_state_congr r g
      (z₂ := liftState (blockRowM (wBlockInit b) (wBlockAbs b) lr))
      (y₂ := liftState (blockRowM (wBlockInit b) (wBlockAbs b) (lr + 1)))
      (x₂ := liftState (blockRowM (wBlockInit b) (wBlockAbs b) (lr ^^^ 12)))
      (fun c hc => by rw [hr_eq, wCell_block_eq b lr c hb (by omega) hc]; rfl)
      (fun c hc => by rw [hr1_eq, wCell_block_eq b (lr + 1) c hb (by omega) (by omega)]; rfl)
      (fun c hc => by rw [hrx_eq, wCell_block_eq b (lr ^^^ 12) c hb hxr_lt (by omega)]; rfl)]
    rw [hr_eq]
    exact blockRowM_poseidon _ _ b lr g hb hlr
  · unfold Payment.poseidon; rw [if_neg hcond]

private theorem bitM_sq_sub (n j : ℕ) :
    (algebraMap M F (bitM n j)) ^ 2 - algebraMap M F (bitM n j) = 0 := by
  unfold bitM
  split_ifs <;> simp

private theorem binaryValue_bitM (n : ℕ) (hM : ∑ j : Fin 30, (2 : M) ^ j.val * bitM n j.val = (n : M)) :
    Payment.binaryValue (fun j => algebraMap M F (bitM n j)) = algebraMap M F (n : M) := by
  have h := congrArg (algebraMap M F) hM
  rw [map_sum] at h
  unfold Payment.binaryValue
  convert h using 1
  exact Finset.sum_congr rfl fun j _ => by simp only [map_mul, map_pow, map_ofNat]

private theorem binaryValue_187 :
    Payment.binaryValue (fun j => algebraMap M F (bitM 187 j)) = algebraMap M F (187 : M) :=
  binaryValue_bitM 187 (by decide)

private theorem binaryValue_100 :
    Payment.binaryValue (fun j => algebraMap M F (bitM 100 j)) = algebraMap M F (100 : M) :=
  binaryValue_bitM 100 (by decide)

private theorem binaryValue_50 :
    Payment.binaryValue (fun j => algebraMap M F (bitM 50 j)) = algebraMap M F (50 : M) :=
  binaryValue_bitM 50 (by decide)

private theorem binaryValue_87 :
    Payment.binaryValue (fun j => algebraMap M F (bitM 87 j)) = algebraMap M F (87 : M) :=
  binaryValue_bitM 87 (by decide)

private theorem payment_zero (r i : ℕ) (hr : r < 1024) :
    Payment.payment wStmt r
      (Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r)
      (Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (r + 1))
      (Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (r ^^^ 12)) i = 0 := by
  have hcarry : Payment.carry wStmt = 0 := by unfold Payment.carry wStmt wData; decide
  unfold Payment.payment
  by_cases hi24 : i < 24
  · rw [if_pos hi24]
    by_cases hocc : r = 1017 ∨ r = 1018
    · rw [if_pos hocc]
      unfold Payment.occupancy
      have hz0 : ∀ c < 27, Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r c = 0 := by
        intro c hc
        rcases hocc with rfl | rfl <;> rw [wCell_eq _ _ (by decide) hc] <;> simp [wTraceRaw]
      dsimp only
      rw [hz0 0 (by decide)]
      by_cases h0 : i = 0
      · rw [if_pos h0]; ring
      · rw [if_neg h0]
        by_cases h1 : i = 1
        · rw [if_pos h1, hz0 11 (by decide), hz0 1 (by decide)]; ring
        · rw [if_neg h1]
          by_cases h13 : i < 13
          · rw [if_pos h13, hz0 (i - 1) (by omega)]; ring
          · rw [if_neg h13]
            by_cases heq13 : i = 13
            · rw [if_pos heq13]
              rcases hocc with rfl | rfl
              · rw [if_pos rfl, hz0 12 (by decide)]; ring
              · rw [if_neg (by decide : (1018 : ℕ) ≠ 1017)]; simp [wStmt, wData]
            · rw [if_neg heq13]
    · rw [if_neg hocc]
      by_cases hm0 : r % 16 = 0
      · rw [if_pos hm0]
        unfold Payment.initial
        by_cases hnode : Payment.node (r / 16)
        · rw [if_pos hnode]
          by_cases hmid : 10 ≤ i ∧ i < 20
          · rw [if_pos hmid]
          · rw [if_neg hmid]
            have hb57 : r / 16 < 57 := by unfold Payment.node at hnode; omega
            have hr_eq : r = 16 * (r / 16) + 0 := by omega
            rw [hr_eq, wCell_block_eq _ _ _ hb57 (by decide) (by omega),
              blockRowM_lt24 _ _ 0 (by decide) i hi24, blockState_zero]
            have hbi : wBlockInit (r / 16) i = if i = 23 then (0x41531005 : M) else 0 := by
              unfold wBlockInit wNodeInit
              unfold Payment.node at hnode
              rcases hnode with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
                simp [hmid]
              · by_cases h33 : r / 16 = 33
                · rw [h33]; simp [hmid]
                · by_cases h54 : r / 16 < 54
                  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg h33, if_pos ⟨by omega, h54⟩]
                    simp [hmid]
                  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg h33, if_neg (by omega), if_pos ⟨by omega, h2⟩]
                    simp [hmid]
            rw [hbi]
            by_cases h23 : i = 23
            · rw [if_pos h23, if_pos h23, map_ofNat, sub_self]
            · rw [if_neg h23, if_neg h23, map_zero, sub_self]
        · rw [if_neg hnode]
          by_cases hfn : Payment.fixed wStmt (r / 16) ∨ Payment.note wStmt (r / 16) ∨ r / 16 = 0 ∨ r / 16 = 25
          · rw [if_pos hfn]
            have hb57 : r / 16 < 57 := by unfold Payment.fixed Payment.note at hfn; omega
            have hr_eq : r = 16 * (r / 16) + 0 := by omega
            rw [hr_eq, wCell_block_eq _ _ _ hb57 (by decide) (by omega),
              blockRowM_lt24 _ _ 0 (by decide) i hi24, blockState_zero]
            have hcases : r / 16 = 0 ∨ r / 16 = 1 ∨ r / 16 = 3 ∨ r / 16 = 25 ∨ r / 16 = 27 ∨
                r / 16 = 28 ∨ r / 16 = 29 ∨ r / 16 = 30 ∨ r / 16 = 32 := by
              unfold Payment.fixed Payment.note wStmt wData at hfn; dsimp only at hfn; omega
            rcases hcases with h | h | h | h | h | h | h | h | h <;> rw [h] <;>
              simp only [wBlockInit, wInit0, wInit1, wInit25, Payment.note, wStmt, wData,
                Pi.zero_apply, ↓reduceIte, Bool.false_eq_true, false_and, or_false, or_true,
                show (1 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
                show (25 : ℕ) ≠ 0 by decide, show (25 : ℕ) ≠ 1 by decide, show (25 : ℕ) ≠ 2 by decide,
                show (27 : ℕ) ≠ 0 by decide, show (27 : ℕ) ≠ 1 by decide, show (27 : ℕ) ≠ 2 by decide,
                show (28 : ℕ) ≠ 0 by decide, show (28 : ℕ) ≠ 1 by decide, show (28 : ℕ) ≠ 2 by decide,
                show (29 : ℕ) ≠ 0 by decide, show (29 : ℕ) ≠ 1 by decide, show (29 : ℕ) ≠ 2 by decide,
                show (30 : ℕ) ≠ 0 by decide, show (30 : ℕ) ≠ 1 by decide, show (30 : ℕ) ≠ 2 by decide,
                show (32 : ℕ) ≠ 0 by decide, show (32 : ℕ) ≠ 1 by decide, show (32 : ℕ) ≠ 2 by decide,
                show ¬(4 ≤ 3 ∧ 3 < 25) by decide, show ¬(4 ≤ 25 ∧ 25 < 25) by decide,
                show ¬(4 ≤ 27 ∧ 27 < 25) by decide, show ¬(4 ≤ 28 ∧ 28 < 25) by decide,
                show ¬(4 ≤ 29 ∧ 29 < 25) by decide, show ¬(4 ≤ 30 ∧ 30 < 25) by decide,
                show ¬(4 ≤ 32 ∧ 32 < 25) by decide, show (27 : ℕ) ≠ 25 by decide, show (27 : ℕ) ≠ 26 by decide,
                show (27 : ℕ) ≠ 30 by decide, show (27 : ℕ) ≠ 31 by decide, show (27 : ℕ) ≠ 33 by decide,
                show (28 : ℕ) ≠ 25 by decide, show (28 : ℕ) ≠ 26 by decide, show (28 : ℕ) ≠ 30 by decide,
                show (28 : ℕ) ≠ 31 by decide, show (28 : ℕ) ≠ 33 by decide, show (29 : ℕ) ≠ 25 by decide,
                show (29 : ℕ) ≠ 26 by decide, show (29 : ℕ) ≠ 30 by decide, show (29 : ℕ) ≠ 31 by decide,
                show (29 : ℕ) ≠ 33 by decide, show (30 : ℕ) ≠ 25 by decide, show (30 : ℕ) ≠ 26 by decide,
                show (32 : ℕ) ≠ 25 by decide, show (32 : ℕ) ≠ 26 by decide, show (32 : ℕ) ≠ 30 by decide,
                show (32 : ℕ) ≠ 31 by decide, show (32 : ℕ) ≠ 33 by decide, show (3 : ℕ) ≠ 2 by decide,
                show (3 : ℕ) ≠ 25 by decide, show (3 : ℕ) ≠ 26 by decide, show (3 : ℕ) ≠ 30 by decide,
                show (3 : ℕ) ≠ 31 by decide, show (3 : ℕ) ≠ 33 by decide,
                show ¬(34 ≤ 3 ∧ 3 < 54) by decide, show ¬(54 ≤ 3 ∧ 3 < 57) by decide,
                show ¬(34 ≤ 27 ∧ 27 < 54) by decide, show ¬(54 ≤ 27 ∧ 27 < 57) by decide,
                show ¬(34 ≤ 28 ∧ 28 < 54) by decide, show ¬(54 ≤ 28 ∧ 28 < 57) by decide,
                show ¬(34 ≤ 29 ∧ 29 < 54) by decide, show ¬(54 ≤ 29 ∧ 29 < 57) by decide,
                show ¬(34 ≤ 32 ∧ 32 < 54) by decide, show ¬(54 ≤ 32 ∧ 32 < 57) by decide] <;>
              (by_cases h14 : i = 14
               · subst h14; simp [map_ofNat]
               · by_cases h15 : i = 15
                 · subst h15; simp [map_ofNat]
                 · simp only [h14, h15, ↓reduceIte, map_zero, sub_self])
          · rw [if_neg hfn]
      · rw [if_neg hm0]
  · rw [if_neg hi24]
    by_cases hi48 : i < 48
    · rw [if_pos hi48]
      by_cases hch : r / 16 < 57 ∧ r % 16 = 12 ∧ Payment.chunk wStmt (r / 16) ≤ i - 24
      · rw [if_pos hch]
        rcases hch with ⟨hb57, h12, hge⟩
        have hr_eq : r = 16 * (r / 16) + 12 := by omega
        rw [hr_eq, wCell_block_eq _ _ _ hb57 (by decide) (by omega)]
        unfold blockRowM
        rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
        simp only [show i - 24 < 24 by omega, ↓reduceIte]
        have habs : wBlockAbs (r / 16) (i - 24) = 0 := by
          have hge' : Payment.chunk wStmt (r / 16) ≤ i - 24 := hge
          unfold Payment.chunk Payment.fixed Payment.node wStmt wData at hge'
          dsimp only at hge'
          unfold wBlockAbs wSk wAbs1 wAbs2 wAbs25 wAbs26 wAbs30 wAbs31 wDigestAbs
          by_cases h0 : r / 16 = 0
          · rw [h0] at hge' ⊢; simp at hge'; simp [show ¬(i - 24 < 10) by omega]
          · by_cases h1 : r / 16 = 1
            · rw [h1] at hge' ⊢; simp at hge'; simp [show ¬(i - 24 < 10) by omega, show ¬(i - 24 < 14) by omega]
            · by_cases h2 : r / 16 = 2
              · rw [h2] at hge' ⊢; simp at hge'
                simp [show ¬(i - 24 < 6) by omega, show i - 24 ≠ 6 by omega, show i - 24 ≠ 7 by omega]
              · by_cases h4 : 4 ≤ r / 16 ∧ r / 16 < 25
                · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h4]
                  simp [h0, h2, h4, show ¬(r / 16 = 3) by omega, show ¬(r / 16 = 29) by omega,
                    show ¬(r / 16 = 32) by omega, show ¬(r / 16 = 27) by omega, show ¬(r / 16 = 28) by omega,
                    show ¬(r / 16 = 26) by omega, show ¬(r / 16 = 31) by omega] at hge'
                  simp [show ¬(i - 24 < 10) by omega]
                · by_cases h25 : r / 16 = 25
                  · rw [h25] at hge' ⊢; simp at hge'; simp [show ¬(i - 24 < 10) by omega, show ¬(i - 24 < 14) by omega]
                  · by_cases h26 : r / 16 = 26
                    · rw [h26] at hge' ⊢; simp at hge'; simp [show ¬(i - 24 < 6) by omega]
                    · by_cases h30 : r / 16 = 30
                      · rw [h30] at hge' ⊢; simp at hge'; simp [show ¬(i - 24 < 10) by omega, show ¬(i - 24 < 14) by omega]
                      · by_cases h31 : r / 16 = 31
                        · rw [h31] at hge' ⊢; simp at hge'
                          simp [show ¬(i - 24 < 6) by omega, show i - 24 ≠ 6 by omega, show i - 24 ≠ 7 by omega]
                        · by_cases h33 : r / 16 = 33
                          · rw [h33] at hge' ⊢; simp at hge'; simp [show ¬(i - 24 < 10) by omega]
                          · by_cases h34 : 34 ≤ r / 16 ∧ r / 16 < 54
                            · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h4, if_neg h25, if_neg h26,
                                if_neg h30, if_neg h31, if_neg h33, if_pos h34]
                              have hn : (4 ≤ r / 16 ∧ r / 16 < 25) ∨ (33 ≤ r / 16 ∧ r / 16 < 57) := Or.inr ⟨by omega, by omega⟩
                              simp [h0, h2, h26, h31, hn, show ¬(r / 16 = 3) by omega, show ¬(r / 16 = 29) by omega,
                                show ¬(r / 16 = 32) by omega, show ¬(r / 16 = 27) by omega, show ¬(r / 16 = 28) by omega] at hge'
                              simp [show ¬(i - 24 < 10) by omega]
                            · by_cases h54 : 54 ≤ r / 16 ∧ r / 16 < 57
                              · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h4, if_neg h25, if_neg h26,
                                  if_neg h30, if_neg h31, if_neg h33, if_neg h34, if_pos h54]
                                have hn : (4 ≤ r / 16 ∧ r / 16 < 25) ∨ (33 ≤ r / 16 ∧ r / 16 < 57) := Or.inr ⟨by omega, by omega⟩
                                simp [h0, h2, h26, h31, hn, show ¬(r / 16 = 3) by omega, show ¬(r / 16 = 29) by omega,
                                  show ¬(r / 16 = 32) by omega, show ¬(r / 16 = 27) by omega, show ¬(r / 16 = 28) by omega] at hge'
                                simp [show ¬(i - 24 < 10) by omega]
                              · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h4, if_neg h25, if_neg h26,
                                  if_neg h30, if_neg h31, if_neg h33, if_neg h34, if_neg h54]
                                rfl
        rw [habs, map_zero]
      · rw [if_neg hch]
        by_cases hpath : 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1
        · rw [if_pos hpath]
          unfold Payment.path
          have hzr0 : Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r 0 = 0 := by
            rw [wCell_eq r 0 (by omega) (by decide)]
            unfold wTraceRaw
            rw [if_neg (by omega), if_pos hpath.2.1, if_pos hpath.2.2]
            simp
          rw [hzr0]
          by_cases h0 : i - 24 = 0
          · rw [if_pos h0]; ring
          · rw [if_neg h0]
            by_cases h10 : i - 24 ≤ 10
            · rw [if_pos h10]
              have h1 : (r + 1) / 16 = r / 16 := by omega
              have h2 : (r + 1) % 4 = 2 := by omega
              have hm : (r + 1 - 912) / 4 = (r - 912) / 4 := by omega
              have hy : Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (r + 1) (i - 24 - 1) =
                  algebraMap M F (wMerkleHash ((r - 912) / 4) (i - 24 - 1)) := by
                rw [wCell_eq (r + 1) (i - 24 - 1) (by omega) (by omega)]
                unfold wTraceRaw
                rw [h1, if_neg (by omega), if_pos hpath.2.1, if_neg (by omega), if_pos h2, hm,
                  if_pos (by omega)]
              have hz : Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r (i - 24) =
                  algebraMap M F (wMerkleHash ((r - 912) / 4) (i - 24 - 1)) := by
                rw [wCell_eq r (i - 24) (by omega) (by omega)]
                unfold wTraceRaw
                rw [if_neg (by omega), if_pos hpath.2.1, if_pos hpath.2.2, if_pos ⟨by omega, by omega⟩]
              rw [hy, hz]; ring
            · rw [if_neg h10]
              by_cases h20 : i - 24 ≤ 20
              · rw [if_pos h20]; ring
              · rw [if_neg h20]
        · rw [if_neg hpath]
    · rw [if_neg hi48]
      by_cases hi84 : i < 84
      · rw [if_pos hi84]
        by_cases hamt : r = 1008 ∨ r = 1010 ∨ r = 1012
        · rw [if_pos hamt]
          unfold Payment.amount Payment.bits
          dsimp only
          rcases hamt with rfl | rfl | rfl
          · have hv : ∀ j < 30,
                (if j < 10 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1008 j
                 else if j < 20 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1009 (j - 10)
                 else Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (1008 ^^^ 12) (j - 20)) =
                algebraMap M F (bitM 187 j) := by
              intro j hj
              by_cases h10 : j < 10
              · rw [if_pos h10, wCell_eq 1008 j (by decide) (by omega)]; simp [wTraceRaw, h10]
              · rw [if_neg h10]
                by_cases h20 : j < 20
                · rw [if_pos h20, wCell_eq 1009 (j - 10) (by decide) (by omega)]
                  simp [wTraceRaw, show j - 10 < 10 by omega, show 10 + (j - 10) = j by omega]
                · rw [if_neg h20, show (1008 : ℕ) ^^^ 12 = 1020 by decide, wCell_eq 1020 (j - 20) (by decide) (by omega)]
                  simp [wTraceRaw, show j - 20 < 10 by omega, show 20 + (j - 20) = j by omega]
            by_cases h30 : i - 48 = 30
            · rw [if_pos h30, wCell_eq 1008 10 (by decide) (by decide)]
              have hbv : Payment.binaryValue (fun j =>
                  if j < 10 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1008 j
                  else if j < 20 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1009 (j - 10)
                  else Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (1008 ^^^ 12) (j - 20)) =
                  algebraMap M F (187 : M) := by
                rw [← binaryValue_187]; unfold Payment.binaryValue
                exact Finset.sum_congr rfl fun j _ => congrArg _ (hv j.val j.isLt)
              rw [hbv]; simp [wTraceRaw]
            · rw [if_neg h30]
              by_cases h31 : i - 48 = 31
              · rw [if_pos h31, wCell_eq 1009 10 (by decide) (by decide)]; simp [wTraceRaw]
              · rw [if_neg h31]
                by_cases h32 : i - 48 = 32
                · rw [if_pos h32, show (1008 : ℕ) ^^^ 12 = 1020 by decide, wCell_eq 1020 10 (by decide) (by decide)]; simp [wTraceRaw]
                · rw [if_neg h32]
                  by_cases hlt : i - 48 < 30
                  · rw [if_pos hlt, hv (i - 48) hlt]; exact bitM_sq_sub 187 (i - 48)
                  · rw [if_neg hlt]
          · have hv : ∀ j < 30,
                (if j < 10 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1010 j
                 else if j < 20 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1011 (j - 10)
                 else Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (1010 ^^^ 12) (j - 20)) =
                algebraMap M F (bitM 100 j) := by
              intro j hj
              by_cases h10 : j < 10
              · rw [if_pos h10, wCell_eq 1010 j (by decide) (by omega)]; simp [wTraceRaw, h10]
              · rw [if_neg h10]
                by_cases h20 : j < 20
                · rw [if_pos h20, wCell_eq 1011 (j - 10) (by decide) (by omega)]
                  simp [wTraceRaw, show j - 10 < 10 by omega, show 10 + (j - 10) = j by omega]
                · rw [if_neg h20, show (1010 : ℕ) ^^^ 12 = 1022 by decide, wCell_eq 1022 (j - 20) (by decide) (by omega)]
                  simp [wTraceRaw, show j - 20 < 10 by omega, show 20 + (j - 20) = j by omega]
            by_cases h30 : i - 48 = 30
            · rw [if_pos h30, wCell_eq 1010 10 (by decide) (by decide)]
              have hbv : Payment.binaryValue (fun j =>
                  if j < 10 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1010 j
                  else if j < 20 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1011 (j - 10)
                  else Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (1010 ^^^ 12) (j - 20)) =
                  algebraMap M F (100 : M) := by
                rw [← binaryValue_100]; unfold Payment.binaryValue
                exact Finset.sum_congr rfl fun j _ => congrArg _ (hv j.val j.isLt)
              rw [hbv]; simp [wTraceRaw]
            · rw [if_neg h30]
              by_cases h31 : i - 48 = 31
              · rw [if_pos h31, wCell_eq 1011 10 (by decide) (by decide)]; simp [wTraceRaw]
              · rw [if_neg h31]
                by_cases h32 : i - 48 = 32
                · rw [if_pos h32, show (1010 : ℕ) ^^^ 12 = 1022 by decide, wCell_eq 1022 10 (by decide) (by decide)]; simp [wTraceRaw]
                · rw [if_neg h32]
                  by_cases hlt : i - 48 < 30
                  · rw [if_pos hlt, hv (i - 48) hlt]; exact bitM_sq_sub 100 (i - 48)
                  · rw [if_neg hlt]
          · have hv : ∀ j < 30,
                (if j < 10 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1012 j
                 else if j < 20 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1013 (j - 10)
                 else Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (1012 ^^^ 12) (j - 20)) =
                algebraMap M F (bitM 50 j) := by
              intro j hj
              by_cases h10 : j < 10
              · rw [if_pos h10, wCell_eq 1012 j (by decide) (by omega)]; simp [wTraceRaw, h10]
              · rw [if_neg h10]
                by_cases h20 : j < 20
                · rw [if_pos h20, wCell_eq 1013 (j - 10) (by decide) (by omega)]
                  simp [wTraceRaw, show j - 10 < 10 by omega, show 10 + (j - 10) = j by omega]
                · rw [if_neg h20, show (1012 : ℕ) ^^^ 12 = 1016 by decide, wCell_eq 1016 (j - 20) (by decide) (by omega)]
                  simp [wTraceRaw, show j - 20 < 10 by omega, show 20 + (j - 20) = j by omega]
            by_cases h30 : i - 48 = 30
            · rw [if_pos h30, wCell_eq 1012 10 (by decide) (by decide)]
              have hbv : Payment.binaryValue (fun j =>
                  if j < 10 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1012 j
                  else if j < 20 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1013 (j - 10)
                  else Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (1012 ^^^ 12) (j - 20)) =
                  algebraMap M F (50 : M) := by
                rw [← binaryValue_50]; unfold Payment.binaryValue
                exact Finset.sum_congr rfl fun j _ => congrArg _ (hv j.val j.isLt)
              rw [hbv]; simp [wTraceRaw]
            · rw [if_neg h30]
              by_cases h31 : i - 48 = 31
              · rw [if_pos h31, wCell_eq 1013 10 (by decide) (by decide)]; simp [wTraceRaw]
              · rw [if_neg h31]
                by_cases h32 : i - 48 = 32
                · rw [if_pos h32, show (1012 : ℕ) ^^^ 12 = 1016 by decide, wCell_eq 1016 10 (by decide) (by decide)]; simp [wTraceRaw]
                · rw [if_neg h32]
                  by_cases hlt : i - 48 < 30
                  · rw [if_pos hlt, hv (i - 48) hlt]; exact bitM_sq_sub 50 (i - 48)
                  · rw [if_neg hlt]
        · rw [if_neg hamt]
          by_cases h1014 : r = 1014
          · subst h1014
            rw [if_pos rfl]
            unfold Payment.conservation Payment.bits
            dsimp only
            have hv : ∀ j < 30,
                (if j < 16 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1014 (3 + j)
                 else Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1015 (j - 14)) =
                algebraMap M F (bitM 87 j) := by
              intro j hj
              by_cases h16 : j < 16
              · rw [if_pos h16, wCell_eq 1014 (3 + j) (by decide) (by omega)]
                simp [wTraceRaw, show 3 + j ≠ 1 by omega, show 3 + j ≠ 2 by omega, show 3 + j < 19 by omega]
              · rw [if_neg h16, wCell_eq 1015 (j - 14) (by decide) (by omega)]
                simp [wTraceRaw, show j - 14 ≠ 0 by omega, show j - 14 ≠ 1 by omega,
                  show j - 14 < 16 by omega, show j - 14 + 14 = j by omega]
            by_cases h30 : i - 48 = 30
            · rw [if_pos h30, wCell_eq 1014 2 (by decide) (by decide)]
              have hbv : Payment.binaryValue (fun j =>
                  if j < 16 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1014 (3 + j)
                  else Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) 1015 (j - 14)) =
                  algebraMap M F (87 : M) := by
                rw [← binaryValue_87]; unfold Payment.binaryValue
                exact Finset.sum_congr rfl fun j _ => congrArg _ (hv j.val j.isLt)
              rw [hbv]; simp [wTraceRaw]
            · rw [if_neg h30]
              by_cases h33 : i - 48 = 33
              · rw [if_pos h33, wCell_eq 1014 0 (by decide) (by decide), wCell_eq 1014 1 (by decide) (by decide),
                  wCell_eq 1014 2 (by decide) (by decide)]
                simp only [wTraceRaw, show ¬(1014 / 16 < 57) by decide, show ¬(1014 / 16 < 63) by decide,
                  show (1014 : ℕ) ≠ 1008 by decide, show (1014 : ℕ) ≠ 1009 by decide, show (1014 : ℕ) ≠ 1020 by decide,
                  show (1014 : ℕ) ≠ 1010 by decide, show (1014 : ℕ) ≠ 1011 by decide, show (1014 : ℕ) ≠ 1022 by decide,
                  show (1014 : ℕ) ≠ 1012 by decide, show (1014 : ℕ) ≠ 1013 by decide, show (1014 : ℕ) ≠ 1016 by decide,
                  ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
                rw [← map_sub, ← map_sub, show (187 : M) - 100 - 87 = 0 by decide, map_zero]
              · rw [if_neg h33]
                by_cases h34 : i - 48 = 34
                · rw [if_pos h34, wCell_eq 1015 0 (by decide) (by decide), wCell_eq 1015 1 (by decide) (by decide)]
                  simp only [wTraceRaw, wStmt, wData, show ¬(1015 / 16 < 57) by decide, show ¬(1015 / 16 < 63) by decide,
                    show (1015 : ℕ) ≠ 1008 by decide, show (1015 : ℕ) ≠ 1009 by decide, show (1015 : ℕ) ≠ 1020 by decide,
                    show (1015 : ℕ) ≠ 1010 by decide, show (1015 : ℕ) ≠ 1011 by decide, show (1015 : ℕ) ≠ 1022 by decide,
                    show (1015 : ℕ) ≠ 1012 by decide, show (1015 : ℕ) ≠ 1013 by decide, show (1015 : ℕ) ≠ 1016 by decide,
                    show (1015 : ℕ) ≠ 1014 by decide, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
                  rw [← map_sub, ← map_sub, show (87 : M) - 50 - 37 = 0 by decide, map_zero]
                · rw [if_neg h34]
                  by_cases hlt : i - 48 < 30
                  · rw [if_pos hlt, hv (i - 48) hlt]; exact bitM_sq_sub 87 (i - 48)
                  · rw [if_neg hlt]
          · rw [if_neg h1014]
      · rw [if_neg hi84]
        by_cases hi94 : i < 94
        · rw [dif_pos hi94]
          unfold Payment.digests
          dsimp only
          by_cases h11 : r % 16 = 11
          · rw [if_pos h11]
            have hdig (b : ℕ) (hb : b < 57) (heq : r / 16 = b) :
                Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r (i - 84) =
                  algebraMap M F (blockState (wBlockInit b) (wBlockAbs b) 11 (i - 84)) := by
              have hr_eq : r = 16 * b + 11 := by omega
              rw [hr_eq, wCell_block_eq b 11 (i - 84) hb (by decide) (by omega),
                blockRowM_lt24 _ _ 11 (by decide) (i - 84) (by omega)]
            have h56 : (if r / 16 = 56 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r (i - 84) -
                algebraMap M F (wStmt.anchor ⟨i - 84, by omega⟩) else 0) = 0 := by
              by_cases h : r / 16 = 56
              · rw [if_pos h, hdig 56 (by decide) h]; simp [wBlockInit, wBlockAbs, wStmt, wData, wMerkleHash]
              · rw [if_neg h]
            have h26 : (if r / 16 = 26 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r (i - 84) -
                algebraMap M F (wStmt.nullifier ⟨i - 84, by omega⟩) else 0) = 0 := by
              by_cases h : r / 16 = 26
              · rw [if_pos h, hdig 26 (by decide) h]; simp [wBlockInit, wBlockAbs, wStmt, wData, wOut26]
              · rw [if_neg h]
            have h28 : (if r / 16 = 28 ∧ wStmt.transfer = true then
                Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r (i - 84) -
                algebraMap M F (wStmt.recipient ⟨i - 84, by omega⟩) else 0) = 0 := by
              simp [wStmt, wData]
            have h31 : (if r / 16 = 31 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r (i - 84) -
                algebraMap M F (wStmt.change ⟨i - 84, by omega⟩) else 0) = 0 := by
              by_cases h : r / 16 = 31
              · rw [if_pos h, hdig 31 (by decide) h]; simp [wBlockInit, wBlockAbs, wStmt, wData, wOut31]
              · rw [if_neg h]
            have h53 : (if r / 16 = 53 then Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r (i - 84) -
                algebraMap M F (wStmt.nextRoot ⟨i - 84, by omega⟩) else 0) = 0 := by
              by_cases h : r / 16 = 53
              · rw [if_pos h, hdig 53 (by decide) h]; simp [wBlockInit, wBlockAbs, wStmt, wData, wAppHash]
              · rw [if_neg h]
            have h33 : (if Payment.carry wStmt < 20 ∧ r / 16 = 33 + Payment.carry wStmt then
                Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) r (i - 84) -
                algebraMap M F (wStmt.after (Payment.carry wStmt) ⟨i - 84, by omega⟩) else 0) = 0 := by
              rw [hcarry]
              by_cases h : 0 < 20 ∧ r / 16 = 33 + 0
              · rw [if_pos h, hdig 33 (by decide) h.2]; simp [wBlockInit, wBlockAbs, wStmt, wData, wAfter0]
              · rw [if_neg h]
            rw [h56, h26, h28, h31, h53, h33]; ring
          · rw [if_neg h11]
            by_cases h34 : 34 ≤ r / 16 ∧ r / 16 < 54
            · rw [if_pos h34]
              have htb : wStmt.appendIndex.testBit (r / 16 - 34) = false := by
                change (0 : ℕ).testBit _ = false; simp
              rw [htb]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases h0 : r % 16 = 0
              · rw [if_pos h0]
                have hr_eq : r = 16 * (r / 16) + 0 := by omega
                rw [hr_eq, wCell_block_eq (r / 16) 0 (10 + (i - 84)) (by omega) (by decide) (by omega),
                  blockRowM_lt24 _ _ 0 (by decide) (10 + (i - 84)) (by omega), blockState_zero]
                have hbi : wBlockInit (r / 16) (10 + (i - 84)) =
                    (((Payment.emptyRoots[r / 16 - 34]?.getD [])[i - 84]?.getD 0 : ℕ) : M) := by
                  unfold wBlockInit wNodeInit wEmptyState
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg (by omega), if_pos h34]
                  simp [show 10 ≤ 10 + (i - 84) ∧ 10 + (i - 84) < 20 by omega,
                    show i - 84 < 10 by omega]
                rw [hbi, show (16 * (r / 16) + 0) / 16 = r / 16 by omega, map_natCast, sub_self]
              · rw [if_neg h0]
            · rw [if_neg h34]
        · rw [dif_neg hi94]
          unfold Payment.scalar
          by_cases h94 : i = 94
          · rw [if_pos h94]
            by_cases h44 : r = 44
            · subst h44; rw [if_pos rfl, wCell_block_eq 2 12 7 (by decide) (by decide) (by decide)]
              simp [blockRowM, wBlockAbs, wAbs2, wStmt, wData]
            · rw [if_neg h44]
          · rw [if_neg h94]
            by_cases h508 : r = 508 ∨ wStmt.transfer = true ∧ r = 460
            · rw [if_pos h508]
              rcases h508 with rfl | ⟨htr, _⟩
              · change Payment.cell (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) (16 * 31 + 12) 7 -
                  algebraMap M F wStmt.asset = 0
                rw [wCell_block_eq 31 12 7 (by decide) (by decide) (by decide)]
                simp [blockRowM, wBlockAbs, wAbs31, wStmt, wData]
              · exact absurd htr (by simp [wStmt, wData])
            · rw [if_neg h508]
              by_cases h1010 : wStmt.transfer = false ∧ r = 1010
              · rw [if_pos h1010, h1010.2, wCell_eq 1010 10 (by decide) (by decide)]
                simp [wTraceRaw, wStmt, wData]
              · rw [if_neg h1010]

private theorem wTraceLog_lanes (i : IOP.Row) (j : Fin 31) :
    (Payment.relation wStmt V2.Referee.Sound.probeGeometry).lanes wTraceLog i j = 0 := by
  unfold Payment.relation Payment.lanes
  dsimp only
  have hr : (Payment.number i).val < 1024 := (Payment.number i).isLt
  by_cases hj : j.val < 7
  · rw [if_pos hj]
    exact poseidon_zero (Payment.number i).val j.val hr
  · rw [if_neg hj]
    unfold Payment.pack
    apply Finset.sum_eq_zero
    intro k _
    rw [payment_zero (Payment.number i).val (4 * (j.val - 7) + k.val) hr, mul_zero]

private def merkleBlk (m : ℕ) : ℕ := if m < 21 then 4 + m else 54 + (m - 21)
private def prevBlk (m : ℕ) : ℕ := if m = 0 then 2 else merkleBlk (m - 1)

private theorem append_edges_spec :
    (List.range 20).all (fun l =>
      let e1 := Payment.edges.getD (21 + 2 * l) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
      let e2 := Payment.edges.getD (22 + 2 * l) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
      decide (e1.kind = 3 ∧ e1.level = l ∧
              e1.src.r = 539 + 16 * l ∧ e1.src.start = 0 ∧ e1.src.width = 10 ∧
              e1.dst.r = 556 + 16 * l ∧ e1.dst.start = 0 ∧ e1.dst.width = 10 ∧
              e2.kind = 4 ∧ e2.level = l)) = true := by
  decide

private theorem merkle_edges_spec :
    (List.range 24).all (fun m =>
      let e0 := Payment.edges.getD (61 + 3 * m) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
      let e1 := Payment.edges.getD (62 + 3 * m) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
      let e2 := Payment.edges.getD (63 + 3 * m) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
      decide (e0.kind = 0 ∧
              e0.src.r = 16 * prevBlk m + 11 ∧ e0.src.start = 0 ∧ e0.src.width = 10 ∧
              e0.dst.r = 913 + 4 * m ∧ e0.dst.start = 1 ∧ e0.dst.width = 10 ∧
              e1.kind = 0 ∧
              e1.src.r = 914 + 4 * m ∧ e1.src.start = 0 ∧ e1.src.width = 10 ∧
              e1.dst.r = 16 * merkleBlk m + 12 ∧ e1.dst.start = 0 ∧ e1.dst.width = 10 ∧
              e2.kind = 0 ∧
              e2.src.r = 914 + 4 * m ∧ e2.src.start = 10 ∧ e2.src.width = 10 ∧
              e2.dst.r = 16 * merkleBlk m ∧ e2.dst.start = 10 ∧ e2.dst.width = 10)) = true := by
  decide

private theorem wTraceRaw_block_out (b c : ℕ) (hb : b < 57) (hc : c < 24) :
    wTraceRaw (16 * b + 11) c = blockState (wBlockInit b) (wBlockAbs b) 11 c := by
  unfold wTraceRaw
  rw [show (16 * b + 11) / 16 = b by omega, show (16 * b + 11) % 16 = 11 by omega, if_pos hb,
    blockRowM_lt24 _ _ 11 (by decide) c hc]

private theorem wTraceRaw_block_init (b c : ℕ) (hb : b < 57) (hc : c < 24) :
    wTraceRaw (16 * b) c = wBlockInit b c := by
  unfold wTraceRaw
  rw [show (16 * b) / 16 = b by omega, show (16 * b) % 16 = 0 by omega, if_pos hb,
    blockRowM_lt24 _ _ 0 (by decide) c hc, blockState_zero]

private theorem wTraceRaw_block_abs (b c : ℕ) (hb : b < 57) (hc : c < 24) :
    wTraceRaw (16 * b + 12) c = wBlockAbs b c := by
  unfold wTraceRaw
  rw [show (16 * b + 12) / 16 = b by omega, show (16 * b + 12) % 16 = 12 by omega, if_pos hb]
  simp [blockRowM, hc]

private theorem wTraceRaw_prevBlk_out (m c : ℕ) (hm : m < 24) (hc : c < 10) :
    wTraceRaw (16 * prevBlk m + 11) c = wMerkleHash m c := by
  by_cases hm0 : m = 0
  · subst hm0
    have hp : prevBlk 0 = 2 := rfl
    rw [hp, wTraceRaw_block_out 2 c (by decide) (by omega)]
    rfl
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hp : prevBlk (m' + 1) = merkleBlk m' := by simp [prevBlk]
    rw [hp]
    unfold merkleBlk
    split_ifs with h21
    · rw [wTraceRaw_block_out (4 + m') c (by omega) (by omega)]
      have hbi : wBlockInit (4 + m') = wNodeInit 0 := by
        unfold wBlockInit
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
      have hba : wBlockAbs (4 + m') = wDigestAbs (wMerkleHash m') := by
        unfold wBlockAbs
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        simp
      rw [hbi, hba]; rfl
    · rw [wTraceRaw_block_out (54 + (m' - 21)) c (by omega) (by omega)]
      have hbi : wBlockInit (54 + (m' - 21)) = wNodeInit 0 := by
        unfold wBlockInit
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
      have hba : wBlockAbs (54 + (m' - 21)) = wDigestAbs (wMerkleHash m') := by
        unfold wBlockAbs
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        simp [show 54 + (m' - 21) - 33 = m' by omega]
      rw [hbi, hba]; rfl

private theorem difference_zero_of_cells (k : Link)
    (h : Payment.enabled wStmt k = true →
      (Payment.edge k).src.width = (Payment.edge k).dst.width ∧
      (Payment.edge k).src.r < 1023 ∧ (Payment.edge k).dst.r < 1023 ∧
      ∀ j < (Payment.edge k).src.width,
        (Payment.edge k).src.start + j < 27 ∧ (Payment.edge k).dst.start + j < 27 ∧
        wTraceRaw (Payment.edge k).src.r ((Payment.edge k).src.start + j) =
        wTraceRaw (Payment.edge k).dst.r ((Payment.edge k).dst.start + j)) :
    Payment.difference wStmt (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog) k = 0 := by
  unfold Payment.difference
  by_cases hen : Payment.enabled wStmt k = true
  · have hmem : k ∈ (Payment.links wStmt (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog)).enabled := by
      simp [Payment.links, hen]
    rw [if_pos hmem, sub_eq_zero]
    obtain ⟨hw, hsr, hdr, hcells⟩ := h hen
    unfold Payment.links Payment.pattern
    dsimp only
    rw [hw]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < (Payment.edge k).src.width := by rw [hw]; exact Finset.mem_range.mp hj
    obtain ⟨hs27, hd27, hraw⟩ := hcells j hjlt
    rw [wCell_eq _ _ hsr hs27, wCell_eq _ _ hdr hd27, hraw]
  · have hmem : k ∉ (Payment.links wStmt (Payment.ordered V2.Referee.Sound.probeGeometry wTraceLog)).enabled := by
      simp [Payment.links, hen]
    rw [if_neg hmem]

private theorem wBlockInit_merkleBlk (m : ℕ) (hm : m < 24) :
    wBlockInit (merkleBlk m) = wNodeInit 0 := by
  unfold merkleBlk
  split_ifs with h21
  · unfold wBlockInit
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  · unfold wBlockInit
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]

private theorem wBlockAbs_merkleBlk (m : ℕ) (hm : m < 24) :
    wBlockAbs (merkleBlk m) = wDigestAbs (wMerkleHash m) := by
  unfold merkleBlk
  split_ifs with h21
  · unfold wBlockAbs
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    simp
  · unfold wBlockAbs
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    simp [show 54 + (m - 21) - 33 = m by omega]

private theorem edges_length_eq : Payment.edges.length = 133 := by decide

private theorem wTraceLog_copies (k : Link) :
    (Payment.relation wStmt V2.Referee.Sound.probeGeometry).copies wTraceLog k = 0 := by
  apply difference_zero_of_cells
  intro hen
  by_cases hk21 : k.val < 21
  · obtain ⟨kf, hkf⟩ : ∃ j : Fin 21, k = ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ :=
      ⟨⟨k.val, hk21⟩, Fin.ext rfl⟩
    subst hkf
    fin_cases kf <;> simp only [Payment.edge, Payment.edges, List.getElem_cons_zero, List.getElem_cons_succ] at hen ⊢
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16 * 1 + 11) (0 + j) = wTraceRaw (16 * 2) (0 + j)
      rw [zero_add, wTraceRaw_block_out 1 j (by decide) hj, wTraceRaw_block_init 2 j (by decide) hj]
      rfl
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16 * 25 + 11) (0 + j) = wTraceRaw (16 * 26) (0 + j)
      rw [zero_add, wTraceRaw_block_out 25 j (by decide) hj, wTraceRaw_block_init 26 j (by decide) hj]
      rfl
    · exact absurd hen (by decide)
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16 * 30 + 11) (0 + j) = wTraceRaw (16 * 31) (0 + j)
      rw [zero_add, wTraceRaw_block_out 30 j (by decide) hj, wTraceRaw_block_init 31 j (by decide) hj]
      rfl
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16 * 0 + 11) (0 + j) = wTraceRaw (16 * 1 + 12) (0 + j)
      rw [zero_add, wTraceRaw_block_out 0 j (by decide) (by omega), wTraceRaw_block_abs 1 j (by decide) (by omega)]
      simp [wBlockInit, wBlockAbs, wAbs1, wPk, hj]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16 * 0 + 12) (0 + j) = wTraceRaw (16 * 25 + 12) (0 + j)
      rw [zero_add, wTraceRaw_block_abs 0 j (by decide) (by omega), wTraceRaw_block_abs 25 j (by decide) (by omega)]
      simp [wBlockAbs, wAbs25, hj]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16 * 1 + 12) (10 + j) = wTraceRaw (16 * 25 + 12) (10 + j)
      rw [wTraceRaw_block_abs 1 (10 + j) (by decide) (by omega), wTraceRaw_block_abs 25 (10 + j) (by decide) (by omega)]
      simp [wBlockAbs, wAbs1, wAbs25, show ¬(10 + j < 10) by omega, show 10 + j < 14 by omega]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16 * 2 + 12) (0 + j) = wTraceRaw (16 * 26 + 12) (0 + j)
      rw [zero_add, wTraceRaw_block_abs 2 j (by decide) (by omega), wTraceRaw_block_abs 26 j (by decide) (by omega)]
      simp [wBlockAbs, wAbs2, wAbs26, hj]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0
      change wTraceRaw (16 * 2 + 12) 6 = wTraceRaw 1008 10
      rw [wTraceRaw_block_abs 2 6 (by decide) (by decide)]
      simp [wBlockAbs, wAbs2, wTraceRaw]
    · exact absurd hen (by decide)
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0
      change wTraceRaw (16 * 31 + 12) 6 = wTraceRaw 1012 10
      rw [wTraceRaw_block_abs 31 6 (by decide) (by decide)]
      simp [wBlockAbs, wAbs31, wTraceRaw]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0; simp [wTraceRaw]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0; simp [wTraceRaw]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0; simp [wTraceRaw]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0; simp [wTraceRaw]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16 * 4) (10 + j) = wTraceRaw 1017 (2 + j)
      rw [wTraceRaw_block_init 4 (10 + j) (by decide) (by omega)]
      simp [wBlockInit, wNodeInit, wTraceRaw, show ¬(20 ≤ 10 + j) by omega]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0; simp [wTraceRaw]
    · exact absurd hen (by decide)
    · exact absurd hen (by decide)
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16 * 31 + 11) (0 + j) = wTraceRaw (16 * 33 + 12) (0 + j)
      rw [zero_add, wTraceRaw_block_out 31 j (by decide) (by omega), wTraceRaw_block_abs 33 j (by decide) (by omega)]
      simp [wBlockInit, wBlockAbs, wDigestAbs, wOut31, hj]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw 1018 (2 + j) = wTraceRaw (16 * 33) (10 + j)
      rw [wTraceRaw_block_init 33 (10 + j) (by decide) (by omega)]
      simp [wBlockInit, wNodeInit, wTraceRaw, show ¬(20 ≤ 10 + j) by omega]
  · by_cases hk61 : k.val < 61
    · let l := (k.val - 21) / 2
      have hl : l < 20 := by omega
      have hspec := of_decide_eq_true (List.all_eq_true.mp append_edges_spec l (List.mem_range.mpr hl))
      by_cases hpar : (k.val - 21) % 2 = 0
      · have hk_eq : k.val = 21 + 2 * l := by omega
        have he_eq : Payment.edge k = Payment.edges.getD (21 + 2 * l) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
          unfold Payment.edge; simp [List.getD, hk_eq, show 21 + 2 * l < Payment.edges.length by rw [edges_length_eq]; omega]
        rw [he_eq]
        obtain ⟨_, _, hsr, hss, hsw, hdr, hds, hdw, _, _⟩ := hspec
        rw [hsr, hss, hsw, hdr, hds, hdw]
        refine ⟨rfl, by omega, by omega, fun j hj => ⟨by omega, by omega, ?_⟩⟩
        rw [zero_add]
        have hs_eq : 539 + 16 * l = 16 * (33 + l) + 11 := by omega
        have hd_eq : 556 + 16 * l = 16 * (34 + l) + 12 := by omega
        rw [hs_eq, hd_eq, wTraceRaw_block_out (33 + l) j (by omega) (by omega),
          wTraceRaw_block_abs (34 + l) j (by omega) (by omega)]
        have hba_dst : wBlockAbs (34 + l) j = wAppHash l j := by
          unfold wBlockAbs wDigestAbs
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos ⟨by omega, by omega⟩]
          simp [hj, show 34 + l - 34 = l by omega]
        rw [hba_dst]
        cases hle : l with
        | zero =>
          simp [wBlockInit, wBlockAbs, wAppHash, wAfter0]
        | succ l' =>
          have hl' : l' < 19 := by omega
          have hbi : wBlockInit (33 + (l' + 1)) = wNodeInit (wEmptyState l') := by
            unfold wBlockInit
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_pos ⟨by omega, by omega⟩]
            simp [show 33 + (l' + 1) - 34 = l' by omega]
          have hba : wBlockAbs (33 + (l' + 1)) = wDigestAbs (wAppHash l') := by
            unfold wBlockAbs
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_pos ⟨by omega, by omega⟩]
            simp [show 33 + (l' + 1) - 34 = l' by omega]
          rw [hbi, hba]; rfl
      · have hk_eq : k.val = 22 + 2 * l := by omega
        have he_eq : Payment.edge k = Payment.edges.getD (22 + 2 * l) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
          unfold Payment.edge; simp [List.getD, hk_eq, show 22 + 2 * l < Payment.edges.length by rw [edges_length_eq]; omega]
        unfold Payment.enabled at hen
        rw [he_eq] at hen
        dsimp only at hen
        rw [hspec.2.2.2.2.2.2.2.2.1] at hen
        change (0 : ℕ).testBit _ = true at hen
        simp at hen
    · let m := (k.val - 61) / 3
      have hm : m < 24 := by have := k.isLt; omega
      have hspec := of_decide_eq_true (List.all_eq_true.mp merkle_edges_spec m (List.mem_range.mpr hm))
      have hrem : (k.val - 61) % 3 = 0 ∨ (k.val - 61) % 3 = 1 ∨ (k.val - 61) % 3 = 2 := by omega
      rcases hrem with hr0 | hr1 | hr2
      · have hk_eq : k.val = 61 + 3 * m := by omega
        have he_eq : Payment.edge k = Payment.edges.getD (61 + 3 * m) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
          unfold Payment.edge; simp [List.getD, hk_eq, show 61 + 3 * m < Payment.edges.length by rw [edges_length_eq]; omega]
        rw [he_eq]
        obtain ⟨_, hsr, hss, hsw, hdr, hds, hdw, _⟩ := hspec
        rw [hsr, hss, hsw, hdr, hds, hdw]
        have hpb : prevBlk m < 57 := by unfold prevBlk merkleBlk; split_ifs <;> omega
        refine ⟨rfl, by omega, by omega, fun j hj => ⟨by omega, by omega, ?_⟩⟩
        rw [zero_add, wTraceRaw_prevBlk_out m j hm hj]
        unfold wTraceRaw
        rw [if_neg (by omega), if_pos (by omega), if_pos (by omega),
          if_pos ⟨by omega, by omega⟩, show (913 + 4 * m - 912) / 4 = m by omega,
          show 1 + j - 1 = j by omega]
      · have hk_eq : k.val = 62 + 3 * m := by omega
        have he_eq : Payment.edge k = Payment.edges.getD (62 + 3 * m) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
          unfold Payment.edge; simp [List.getD, hk_eq, show 62 + 3 * m < Payment.edges.length by rw [edges_length_eq]; omega]
        rw [he_eq]
        obtain ⟨_, _, _, _, _, _, _, _, hsr, hss, hsw, hdr, hds, hdw, _⟩ := hspec
        rw [hsr, hss, hsw, hdr, hds, hdw]
        have hmb : merkleBlk m < 57 := by unfold merkleBlk; split_ifs <;> omega
        refine ⟨rfl, by omega, by omega, fun j hj => ⟨by omega, by omega, ?_⟩⟩
        rw [zero_add, wTraceRaw_block_abs (merkleBlk m) j hmb (by omega), wBlockAbs_merkleBlk m hm]
        have hsrc : wTraceRaw (914 + 4 * m) j = wMerkleHash m j := by
          unfold wTraceRaw
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
            if_pos hj, show (914 + 4 * m - 912) / 4 = m by omega]
        rw [hsrc]; simp [wDigestAbs, hj]
      · have hk_eq : k.val = 63 + 3 * m := by omega
        have he_eq : Payment.edge k = Payment.edges.getD (63 + 3 * m) ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
          unfold Payment.edge; simp [List.getD, hk_eq, show 63 + 3 * m < Payment.edges.length by rw [edges_length_eq]; omega]
        rw [he_eq]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsr, hss, hsw, hdr, hds, hdw⟩ := hspec
        rw [hsr, hss, hsw, hdr, hds, hdw]
        have hmb : merkleBlk m < 57 := by unfold merkleBlk; split_ifs <;> omega
        refine ⟨rfl, by omega, by omega, fun j hj => ⟨by omega, by omega, ?_⟩⟩
        rw [wTraceRaw_block_init (merkleBlk m) (10 + j) hmb (by omega), wBlockInit_merkleBlk m hm]
        have hsrc : wTraceRaw (914 + 4 * m) (10 + j) = 0 := by
          unfold wTraceRaw
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega)]
        rw [hsrc]; simp [wNodeInit, show 10 ≤ 10 + j ∧ 10 + j < 20 by omega]

theorem wTraceLog_valid :
    Valid (Payment.relation wStmt V2.Referee.Sound.probeGeometry) wTraceLog :=
  ⟨wTraceLog_lanes, wTraceLog_copies⟩

theorem wTraceCoeff_normal : normal (coeffWitness wTraceLog) := by
  funext c
  unfold Concrete.observe
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply, smul_eq_mul]
  let r1023 : Fin 1024 := ⟨1023, by decide⟩
  let π : Equiv.Perm (Fin 1024) := Payment.involution.toPerm Payment.swapDigits
  have h1023 : Concrete.inactive (1023 : ℕ) = true := by decide
  rw [← Equiv.sum_comp π]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1023)]
  have hterm : ∀ r : Fin 1024,
      (if Concrete.inactive (π r).val = true then (1 : M) else 0) *
        coeffWitness wTraceLog c (Payment.number.symm (π r)) =
      if Concrete.inactive (Payment.swapDigits r).val = true then
        wTraceLog c (Payment.number.symm r) else 0 := by
    intro r
    have hpi : π r = Payment.swapDigits r := rfl
    have hcw : coeffWitness wTraceLog c (Payment.number.symm (π r)) =
        wTraceLog c (Payment.number.symm r) := by
      rw [hpi]
      unfold coeffWitness IOP.unpermute
      rw [perm_number_symm, Payment.involution]
    rw [hcw]
    by_cases h : Concrete.inactive (Payment.swapDigits r).val = true
    · rw [if_pos (by rwa [hpi]), if_pos h, one_mul]
    · rw [if_neg (by rwa [hpi]), if_neg h, zero_mul]
  rw [hterm r1023]
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  have hsw : Payment.swapDigits r1023 = r1023 := swapDigits_1023
  rw [hsw, if_pos h1023]
  have h1023_val : wTraceLog c (Payment.number.symm r1023) =
      -(∑ r ∈ Finset.univ.erase r1023,
        if Concrete.inactive (Payment.swapDigits r).val then wTraceRaw r.val c.val else 0) := by
    unfold wTraceLog; simp [r1023]
  rw [h1023_val]
  have hrest : (∑ r ∈ Finset.univ.erase r1023,
      if Concrete.inactive (Payment.swapDigits r).val = true then wTraceLog c (Payment.number.symm r) else 0) =
      ∑ r ∈ Finset.univ.erase r1023,
        if Concrete.inactive (Payment.swapDigits r).val = true then wTraceRaw r.val c.val else 0 := by
    apply Finset.sum_congr rfl
    intro r hr
    have hne : r.val ≠ 1023 := fun h => (Finset.ne_of_mem_erase hr) (Fin.ext h)
    unfold wTraceLog; simp [hne]
  rw [hrest, neg_add_cancel]

/-! ### 4. Concrete witness family, `RealWitnesses` proof, and headline instantiations -/

attribute [local irreducible] wTraceLog realArith

def wFamily : Unit → PublicPayment := fun _ => wPublic

def wActOf : ∀ _ : Unit, ActiveFn :=
  fun _ => honestActOf (statement wPublic).statement (coeffWitness wTraceLog)

theorem wPublic_stmt_eq : (statement wPublic).statement = wStmt := by
  unfold statement; rfl

def wWitness (e : Fin orderF ≃ F) : ∀ _ : Unit, V2.ZK.Campaign.Seeded.Online.Witness (statement (wFamily ())) :=
  fun _ =>
    ⟨V2.Referee.Sound.probeGeometry,
     ⟨wTraceLog, by rw [show (statement (wFamily ())).statement = wStmt from wPublic_stmt_eq]; exact wTraceLog_valid⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     realArith e (statement wPublic) (coeffWitness wTraceLog) (wActOf ())⟩

theorem wRealWitnesses (e : Fin orderF ≃ F) :
    RealWitnesses e wFamily (wWitness e) wActOf := by
  intro i
  cases i
  refine ⟨⟨wTraceCoeff_normal, rfl⟩, ?_⟩
  exact validPayment_of_valid (statement wPublic) V2.Referee.Sound.probeGeometry
    ⟨wTraceLog, by rw [wPublic_stmt_eq]; exact wTraceLog_valid⟩

/-- Non-trivial single-payment adaptive client: issues one random-oracle query, then
requests one real masked withdrawal payment and returns the serialised result. -/
def onePaymentClient : Client Unit Result 1 1 :=
  .ask [0x01, 0x02, 0x03, 0x04] fun _ =>
    .pay () fun res => .done (PMF.pure res)

/-- Concrete `n`-payment campaign client requesting `n` sequential withdrawal proofs. -/
def repeatPayClient : (n : ℕ) → Client Unit Bool n 0
  | 0 => .done (PMF.pure true)
  | n + 1 => .pay () fun _ => repeatPayClient n

/-- Concrete non-vacuous instantiation of `campaignPrivacy` at a real masked withdrawal
(`n = 1`, `r = 1`, `q = 1`, `k = p = 0`), with `Codes probeGeometry` also satisfied. -/
theorem nonvacuous_campaignPrivacy_one (e : Fin orderF ≃ F) :
    Close (real e wFamily (wWitness e) onePaymentClient)
      (interact e wFamily onePaymentClient start)
      (campaignBound 1 1 0 0) :=
  campaignPrivacy e wFamily (wWitness e) wActOf onePaymentClient 1 0 0 (by omega)
    (wRealWitnesses e)

/-- Concrete non-vacuous instantiation of `ownerPrivacy130` at `n = k = p = 2^20`, `q = 2^96`. -/
theorem nonvacuous_ownerPrivacy130 (e : Fin orderF ≃ F) :
    Close (real e wFamily (wWitness e) (repeatPayClient (2 ^ 20)))
      (interact e wFamily (repeatPayClient (2 ^ 20)) start)
      (dy 130) :=
  ownerPrivacy130 e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20)) (by omega)
    (wRealWitnesses e)

/-- Concrete non-vacuous instantiation of `ownerPrivacy` at `n = k = p = 2^20`, `q = 2^96`. -/
theorem nonvacuous_ownerPrivacy (e : Fin orderF ≃ F) :
    Close (real e wFamily (wWitness e) (repeatPayClient (2 ^ 20)))
      (interact e wFamily (repeatPayClient (2 ^ 20)) start)
      (dy 128) :=
  ownerPrivacy e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20)) (by omega)
    (wRealWitnesses e)

/-- Concrete non-vacuous instantiation of `ownerPrivacyMaxN` at `n = 4,962,934`. -/
theorem nonvacuous_ownerPrivacyMaxN (e : Fin orderF ≃ F) :
    Close (real e wFamily (wWitness e) (repeatPayClient 4962934))
      (interact e wFamily (repeatPayClient 4962934) start)
      (dy 128) :=
  ownerPrivacyMaxN e wFamily (wWitness e) wActOf (repeatPayClient 4962934) le_rfl (by omega)
    (wRealWitnesses e)

/-- Summary satisfiability witness: `wData` is a valid nontrivial withdrawal (`transfer = false`,
`amount = 100`, `fee = 37`, `asset = 1`), `probeGeometry` satisfies `Codes`, `wTraceLog` is a
valid trace of `Payment.relation`, `coeffWitness wTraceLog` is normal, and `RealWitnesses` holds. -/
theorem nonvacuous_summary (e : Fin orderF ≃ F) :
    wData.transfer = false ∧ wData.amount = 100 ∧ wData.fee = 37 ∧ wData.asset = 1 ∧
    Payment.validPublic wData ∧ Codes V2.Referee.Sound.probeGeometry ∧
    RealWitnesses e wFamily (wWitness e) wActOf :=
  ⟨rfl, rfl, rfl, rfl, wData_validPublic, V2.Referee.Sound.probeCodes, wRealWitnesses e⟩

#print axioms wData_validPublic
#print axioms wTraceLog_valid
#print axioms wTraceCoeff_normal
#print axioms wRealWitnesses
#print axioms nonvacuous_campaignPrivacy_one
#print axioms nonvacuous_ownerPrivacy130
#print axioms nonvacuous_ownerPrivacy
#print axioms nonvacuous_ownerPrivacyMaxN
#print axioms nonvacuous_summary
end V2.ZK.P15
