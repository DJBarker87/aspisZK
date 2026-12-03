import MultiCarrier
import MultiProvider
import CampaignBound

/-! Provider-independent randomized own-prover coin law and helper lemmas
(`expectation_dist_le`, `average_extend_mono`, `pscheduled_congr_mode_bounded`,
`ownSeedOf`, `ownAt`, `restOf`, `randLaw`, `randLaw_mass`). Split from `Own3Rand`
so `Own3Rand` does not import `Own2Rand`/`Own2Core` and stays below `-M5000`. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical
open scoped BigOperators

namespace ManySpend.Own3

open ManySpend.OnePayment ManySpend.Multi V1Close
open ManySpend.FiniteLaw ManySpend.FiniteTree ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

section Helpers

private theorem listExpect_add {T : Type} (xs : List (T × ℚ)) (f g : T → ℚ) :
    listExpect xs (fun t => f t + g t) = listExpect xs f + listExpect xs g := by
  induction xs with
  | nil => simp only [listExpect, List.map_nil, List.sum_nil, add_zero]
  | cons z xs ih =>
    simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem listExpect_mul_const {T : Type} (xs : List (T × ℚ)) (a : ℚ) (f : T → ℚ) :
    listExpect xs (fun t => a * f t) = a * listExpect xs f := by
  induction xs with
  | nil => simp only [listExpect, List.map_nil, List.sum_nil, mul_zero]
  | cons z xs ih =>
    simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem listExpect_zero {T : Type} (xs : List (T × ℚ)) :
    listExpect xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [listExpect, List.map_cons, List.sum_cons, mul_zero, zero_add] at ih ⊢
    exact ih

private theorem listExpect_comm {A B : Type} (xs : List (A × ℚ)) (ys : List (B × ℚ))
    (f : A → B → ℚ) :
    listExpect xs (fun a => listExpect ys (fun b => f a b)) =
    listExpect ys (fun b => listExpect xs (fun a => f a b)) := by
  induction xs with
  | nil =>
    simp only [listExpect, List.map_nil, List.sum_nil]
    exact (listExpect_zero ys).symm
  | cons x xs ih =>
    change x.2 * listExpect ys (fun b => f x.1 b) +
      listExpect xs (fun a => listExpect ys (fun b => f a b)) =
      listExpect ys (fun b => x.2 * f x.1 b + listExpect xs (fun a => f a b))
    rw [ih, ← listExpect_mul_const, ← listExpect_add]

theorem expectation_comm {A B : Type} (LA : Law A) (LB : Law B) (f : A → B → ℚ) :
    expectation LA (fun a => expectation LB (fun b => f a b)) =
    expectation LB (fun b => expectation LA (fun a => f a b)) :=
  listExpect_comm LA.weights LB.weights f

private theorem listExpect_sub {T : Type} (xs : List (T × ℚ)) (f g : T → ℚ) :
    listExpect xs (fun t => f t - g t) = listExpect xs f - listExpect xs g := by
  induction xs with
  | nil => simp only [listExpect, List.map_nil, List.sum_nil, sub_self]
  | cons z xs ih =>
    simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem listExpect_abs_le {T : Type} (xs : List (T × ℚ))
    (hnn : ∀ z ∈ xs, 0 ≤ z.2) (f : T → ℚ) :
    |listExpect xs f| ≤ listExpect xs (fun t => |f t|) := by
  induction xs with
  | nil => simp only [listExpect, List.map_nil, List.sum_nil, abs_zero, le_refl]
  | cons z xs ih =>
    simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
    have hz : 0 ≤ z.2 := hnn z List.mem_cons_self
    have hrest : |listExpect xs f| ≤ listExpect xs (fun t => |f t|) :=
      ih (fun w hw => hnn w (List.mem_cons_of_mem z hw))
    calc |z.2 * f z.1 + listExpect xs f|
        ≤ |z.2 * f z.1| + |listExpect xs f| := abs_add_le _ _
      _ = z.2 * |f z.1| + |listExpect xs f| := by rw [abs_mul, abs_of_nonneg hz]
      _ ≤ z.2 * |f z.1| + listExpect xs (fun t => |f t|) := by linarith

private theorem listExpect_mono {T : Type} (xs : List (T × ℚ))
    (hnn : ∀ z ∈ xs, 0 ≤ z.2) (f g : T → ℚ) (hle : ∀ z ∈ xs, f z.1 ≤ g z.1) :
    listExpect xs f ≤ listExpect xs g := by
  induction xs with
  | nil => simp only [listExpect, List.map_nil, List.sum_nil, le_refl]
  | cons z xs ih =>
    simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
    have hz : 0 ≤ z.2 := hnn z List.mem_cons_self
    have hf : f z.1 ≤ g z.1 := hle z List.mem_cons_self
    have h1 : z.2 * f z.1 ≤ z.2 * g z.1 := mul_le_mul_of_nonneg_left hf hz
    have h2 := ih (fun w hw => hnn w (List.mem_cons_of_mem z hw))
      (fun w hw => hle w (List.mem_cons_of_mem z hw))
    linarith

theorem expectation_dist_le {T : Type} (L : Law T) (f g : T → ℚ) (B : ℚ)
    (h : ∀ x ∈ support L, distributionDistance (f x) (g x) ≤ B) :
    distributionDistance (expectation L f) (expectation L g) ≤ B := by
  have habs : ∀ a b : ℚ, distributionDistance a b = |a - b| := by
    intro a b
    unfold distributionDistance
    rw [abs_eq_max_neg, neg_sub]
  simp only [habs] at h ⊢
  rw [show expectation L f - expectation L g = expectation L (fun x => f x - g x) from
    (listExpect_sub L.weights f g).symm]
  have h1 : |expectation L (fun x => f x - g x)| ≤ expectation L (fun x => |f x - g x|) :=
    listExpect_abs_le L.weights L.nonnegative (fun x => f x - g x)
  have h2 : expectation L (fun x => |f x - g x|) ≤ expectation L (fun _ => B) := by
    apply listExpect_mono L.weights L.nonnegative
    intro z hz
    exact h z.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩))
  rw [expectation_const] at h2
  linarith

private theorem average_const_of_nonempty {α : Type} [Fintype α] [Nonempty α] (c : ℚ) :
    average (fun _ : α => c) = c := by
  unfold average
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

theorem average_extend_mono (D₁ D₂ : Finset Bytes) (hsub : D₁ ⊆ D₂) (fixed : Bytes → State)
    (f : (Bytes → State) → ℚ)
    (hdep : ∀ H₁ H₂ : Bytes → State, (∀ q ∈ D₁, H₁ q = H₂ q) → f H₁ = f H₂) :
    average (fun table : ↥D₂ → State => f (extendTable D₂ fixed table)) =
      average (fun table : ↥D₁ → State => f (extendTable D₁ fixed table)) := by
  have core := average_extend_split D₂ D₁ hsub fixed f
  haveI : Nonempty (Outside D₂ D₁ → State) := ⟨fun q => fixed q.1.1⟩
  refine (average_congr_enum _ _ _ _ (fun _ => rfl)).trans (core.trans ?_)
  refine (average_congr_enum _ _ _ _ (fun outside => ?_)).trans (average_const_of_nonempty _)
  apply average_congr_enum
  intro inside
  apply hdep
  intro q hq
  rw [extendTable_inside D₁ (outsideTable D₂ D₁ fixed outside) inside ⟨q, hq⟩,
      extendTable_inside D₁ fixed inside ⟨q, hq⟩]

theorem pscheduled_congr_mode_bounded
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (mode₁ mode₂ : Nat → World) (r s c p : Nat) (ctx : Ctx) (st : Store) (ss : SimStore)
      (i0 j0 o0 : Nat),
      ManySpend.CampaignBound.CBounded C r s c p →
      (∀ i, i < i0 + c → mode₁ i = mode₂ i) →
      pscheduled RP E mode₁ d C ctx st ss i0 j0 o0 =
        pscheduled RP E mode₂ d C ctx st ss i0 j0 o0 := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro mode₁ mode₂ r s c p ctx st ss i0 j0 o0 hB hmode
    have h : ∀ a c' st' ss' j' o', pscheduled RP E mode₁ d (next a) c' st' ss' i0 j' o' =
        pscheduled RP E mode₂ d (next a) c' st' ss' i0 j' o' :=
      fun a c' st' ss' j' o' => ih a mode₁ mode₂ (r - 1) s c p c' st' ss' i0 j' o' (hB.2 a) hmode
    simp only [pscheduled, h]
  | call req deliver next ih =>
    intro mode₁ mode₂ r s c p ctx st ss i0 j0 o0 hB hmode
    have hlt : i0 < i0 + c := by have := hB.1; omega
    have hmi : mode₁ i0 = mode₂ i0 := hmode i0 hlt
    have h : ∀ res c' st' ss' j' o', pscheduled RP E mode₁ d (next res) c' st' ss' (i0 + 1) j' o' =
        pscheduled RP E mode₂ d (next res) c' st' ss' (i0 + 1) j' o' :=
      fun res c' st' ss' j' o' => ih res mode₁ mode₂ r s (c - 1) p c' st' ss' (i0 + 1) j' o' (hB.2 res)
        (fun i hi => hmode i (by have := hB.1; omega))
    simp only [pscheduled, hmi, h]
  | prove x w next ih =>
    intro mode₁ mode₂ r s c p ctx st ss i0 j0 o0 hB hmode
    have h : ∀ rep c' st' ss' j' o', pscheduled RP E mode₁ d (next rep) c' st' ss' i0 j' o' =
        pscheduled RP E mode₂ d (next rep) c' st' ss' i0 j' o' :=
      fun rep c' st' ss' j' o' => ih rep mode₁ mode₂ r s c (p - 1) c' st' ss' i0 j' o' (hB.2 rep) hmode
    simp only [pscheduled, h]
  | submit code next ih =>
    intro mode₁ mode₂ r s c p ctx st ss i0 j0 o0 hB hmode
    obtain ⟨_, k, _, _, hnext⟩ := hB
    have h : ∀ v c' st' ss' j' o', pscheduled RP E mode₁ d (next v) c' st' ss' i0 j' o' =
        pscheduled RP E mode₂ d (next v) c' st' ss' i0 j' o' :=
      fun v c' st' ss' j' o' => ih v mode₁ mode₂ (r - k) (s - 1) c p c' st' ss' i0 j' o' (hnext v) hmode
    simp only [pscheduled, h]
  | advance proposed next ih =>
    intro mode₁ mode₂ r s c p ctx st ss i0 j0 o0 hB hmode
    simp only [pscheduled, ih mode₁ mode₂ r s c p (E.contextStep ctx proposed) st ss i0 j0 o0 hB hmode]

end Helpers

section Own3RandBase

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

def ownSeedOf (P : Fin m → PublicProtocol pivot F E)
    (tail : MultiCampaign.Seed P) (pc : PC50) : MultiCampaign.Seed P :=
  { tail with realCoins := pc }

def ownAt (P : Fin m → PublicProtocol pivot F E) {p : Nat}
    (tail : MultiCampaign.Seed P) (ownCoins : Fin p → PC50) (i : Nat) : MultiCampaign.Seed P :=
  if hi : i < p then ownSeedOf P tail (ownCoins ⟨i, hi⟩) else tail

def restOf (P : Fin m → PublicProtocol pivot F E) {p : Nat}
    (outside : Bytes → State) (tail : MultiCampaign.Seed P)
    (ownCoins : Fin p → PC50) : MultiCampaign.Rest P where
  outside := outside
  own := ownAt P tail ownCoins
  tailSeed := tail

def randLaw (P : Fin m → PublicProtocol pivot F E) (D : Finset Bytes) (n p : Nat)
    (outside : Bytes → State) (tailSeed : MultiCampaign.Seed P)
    (wallet : Law PC50) (ownLaw : Law (Fin p → PC50)) :
    Law (Draw Unit Bytes State (MultiCampaign.Seed P)) :=
  ManySpend.FiniteLaw.bind (ManySpend.FiniteLaw.uniformLaw (↥D → State)) (fun table =>
    ManySpend.FiniteLaw.bind (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun seeds =>
      ManySpend.FiniteLaw.push ownLaw (fun ownCoins =>
        MultiCampaign.drawOf P D n (restOf P outside tailSeed ownCoins) table seeds)))

theorem randLaw_mass (P : Fin m → PublicProtocol pivot F E) (D : Finset Bytes) (n p : Nat)
    (outside : Bytes → State) (tailSeed : MultiCampaign.Seed P)
    (wallet : Law PC50) (ownLaw : Law (Fin p → PC50))
    (event : Draw Unit Bytes State (MultiCampaign.Seed P) → Prop) :
    (randLaw P D n p outside tailSeed wallet ownLaw).mass event =
      expectation ownLaw (fun ownCoins =>
        (MultiCampaign.law P D n (restOf P outside tailSeed ownCoins) wallet).mass event) := by
  rw [randLaw, mass_expectation, expectation_bind]
  have h1 : ∀ table : ↥D → State,
      expectation (ManySpend.FiniteLaw.bind (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun seeds =>
        push ownLaw (fun ownCoins =>
          MultiCampaign.drawOf P D n (restOf P outside tailSeed ownCoins) table seeds)))
        (fun d => indicator (event d)) =
      expectation ownLaw (fun ownCoins =>
        expectation (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun seeds =>
          indicator (event (MultiCampaign.drawOf P D n (restOf P outside tailSeed ownCoins) table seeds)))) := by
    intro table
    rw [expectation_bind]
    simp only [expectation_push]
    exact expectation_comm (tapeLaw (Multi.tableSeedLaw P wallet) n) ownLaw _
  simp only [h1]
  rw [expectation_comm (uniformLaw (↥D → State)) ownLaw]
  congr 1; funext ownCoins
  rw [MultiCampaign.law, mass_expectation, expectation_bind]
  congr 1; funext table
  rw [expectation_push]

end Own3RandBase

end ManySpend.Own3
end
#print axioms ManySpend.Own3.expectation_dist_le
#print axioms ManySpend.Own3.average_extend_mono
#print axioms ManySpend.Own3.randLaw_mass
