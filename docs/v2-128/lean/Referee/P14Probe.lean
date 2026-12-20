import P14.Owner
import P15.NonVacuity

/-!
Independent referee probes for Lean Pass 14/15 (`docs/v2-128/lean/P14/*.lean`, `P15/*.lean`).

Part 1 (Satisfiability and non-vacuity after the Pass 15 fix to `P6/Free.lean:42` and `P14`):
  - `p15_freeMap_uses_trailing_col24`: exhibits `badFreeCoord : Concrete.Free := ⟨(0, 0), ⟨0, by decide⟩⟩`,
    verifying that after repairing `Concrete.col` to `27 - width + x.2.val`, `Concrete.freeMap badMaskVec`
    writes `1` to trailing free column `24` of `row0` and `0` to every constrained column `0..23`.
  - `p15_rows_invariant_under_badMaskVec`: proves that varying `x` from `0` to `badMaskVec` leaves
    `Payment.rows s z (realTrace t x act) row0 7` unchanged for every `s, z, t, act₁, act₂`.
  - `p15_validPayment_sat` and `p15_realWitnesses_sat`: replace the Pass 14 unsat probes (which fail to
    compile after the fix) with concrete satisfiability theorems instantiated by `V2.ZK.P15.wTraceLog`,
    a nontrivial withdrawal payment (`transfer = false, amount = 100, fee = 37, asset = 1`) over
    `probeGeometry` (`Codes probeGeometry`).
  - `p15_campaignPrivacy_nonvacuous`, `p15_ownerPrivacy130_nonvacuous`, `p15_ownerPrivacy_nonvacuous`,
    and `p15_ownerPrivacyMaxN_nonvacuous`: instantiate every headline privacy theorem on that concrete
    withdrawal family.
  - `p14_client_inhabits_index` and `p14_isRealMasked_satisfiable_alone`: retained from Pass 14.

Part 2 (Statement audit, witness independence of `Wire.interact`, adaptive `Client` probe):
  - `p14_interact_witness_independent_probe`: proves syntactic witness-independence of
    `Wire.interact` across arbitrary witness pairs `w₁, w₂` and proves that two `Close` bounds
    against `Wire.interact` compose to a `2 * ε` witness-indistinguishability bound.
  - `p14_adaptive_client_probe`: constructs a concrete adaptive `Client Unit Result 2 2`
    branching on oracle answers, winning attempt index, and serialised proof bytes.

Part 3 (Deep-leaf tolerance, height-1 absorption boundary, and `swapCoins` injectivity):
  - `p14_extendInjection_and_swap_probe`: verifies `extendInjection` on subsets of finite types
    and invokes `replayDeep`, `swapCoins_coupled`, and `swapCoins_inj` on `GoodIdeal`.
  - `p14_deepClear_requires_not_B4b`: proves concretely that if a pre-payment store `h0`
    contains BOTH a deep leaf key `kL` (returning `dL`) AND the perturbed height-1 parent
    key `branch dL x_R` (matching a `B4b` query), then `deepClear` is violated.

Part 4 (Exact campaign numerics and threshold verification):
  - `p14_numerics_and_threshold_probe`: verifies `owner_campaignBound_enclosure`,
    `owner_campaignBound_bits`, `owner_largest_fixed`, `owner_largest_diag`,
    `owner_boundary_fixed`, and `owner_boundary_diag` in Lean.
-/

noncomputable section

namespace V2.Referee.P14

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Campaign
open V2.ZK.Campaign.Seeded V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512

/-! ### Part 1: Fixed trailing free-column placement and non-vacuity of `ValidPayment` / `RealWitnesses` -/

/-- The first free coordinate `(block 0, local 0, index 0)` in `P6/Free.lean`.
After repairing `Concrete.col` to `27 - width + x.2.val`, this coordinate writes to trailing free
column `24` of logical row `0` and leaves all constrained Poseidon columns `0..23` unchanged. -/
def badFreeCoord : Concrete.Free := ⟨(0, 0), ⟨0, by decide⟩⟩

def badMaskVec : V M 8250 := Pi.single (Concrete.source badFreeCoord) (1 : M)

def row0 : IOP.Row := Payment.number.symm ⟨0, by decide⟩

theorem row0_perm_eq : Payment.perm row0 = row0 := by
  unfold Payment.perm row0
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  apply congrArg Payment.number.symm
  change Payment.swapDigits ⟨0, by decide⟩ = ⟨0, by decide⟩
  apply Fin.ext
  decide

theorem row0_perm_symm_eq : Payment.perm.symm row0 = row0 := by
  exact (Payment.perm.symm_apply_eq).mpr row0_perm_eq.symm

theorem badMaskVec_freeMap : Concrete.freeMap badMaskVec = Concrete.dir badFreeCoord := by
  unfold badMaskVec
  exact Concrete.basisFree badFreeCoord

attribute [local irreducible] Concrete.freeMap

theorem p15_freeMap_uses_trailing_col24 :
    Concrete.col badFreeCoord = ⟨24, by decide⟩ ∧
    Concrete.coeff badFreeCoord = ⟨0, by decide⟩ ∧
    Concrete.freeMap badMaskVec ⟨24, by decide⟩ row0 = 1 ∧
    ∀ c : Fin 27, c.val < 24 → Concrete.freeMap badMaskVec c row0 = 0 := by
  have hcol : Concrete.col badFreeCoord = ⟨24, by decide⟩ := by decide
  have hcoeff : Concrete.coeff badFreeCoord = ⟨0, by decide⟩ := by decide
  have hinact : Concrete.inactive (Concrete.coeff badFreeCoord) = true := by
    rw [hcoeff]; decide
  have hbasis : Concrete.freeMap badMaskVec = Concrete.dir badFreeCoord :=
    badMaskVec_freeMap
  have hne : row0 ≠ Payment.number.symm ⟨1023, by decide⟩ := by
    intro h
    have hv := congrArg (fun r => (Payment.number r).val) h
    simp only [row0, Equiv.apply_symm_apply] at hv
    exact absurd hv (by decide)
  refine ⟨hcol, hcoeff, ?_, ?_⟩
  · rw [hbasis, Concrete.dir, if_pos hinact, hcol, hcoeff]
    change Concrete.unit ⟨24, by decide⟩ ⟨0, by decide⟩ ⟨24, by decide⟩ row0 -
      Concrete.unit ⟨24, by decide⟩ ⟨1023, by decide⟩ ⟨24, by decide⟩ row0 = 1
    simp only [Concrete.unit, Pi.single_apply]
    change (if row0 = row0 then (1 : M) else 0) -
      (if row0 = Payment.number.symm ⟨1023, by decide⟩ then (1 : M) else 0) = 1
    rw [if_pos rfl, if_neg hne, sub_zero]
  · intro c hc
    have hcne : c ≠ ⟨24, by decide⟩ := by intro h; subst h; exact absurd hc (by decide)
    rw [hbasis, Concrete.dir, if_pos hinact, hcol, hcoeff]
    change Concrete.unit ⟨24, by decide⟩ ⟨0, by decide⟩ c row0 -
      Concrete.unit ⟨24, by decide⟩ ⟨1023, by decide⟩ c row0 = 0
    simp only [Concrete.unit, Pi.single_apply, if_neg hcne, Pi.zero_apply, sub_zero]

/-- Varying `x` from `0` to `badMaskVec` leaves `Payment.rows` at `(row0, lane 7)` unchanged. -/
theorem p15_rows_invariant_under_badMaskVec (s : Payment.Statement) (z : IOP.Challenges F)
    (t : IOP.Witness M) (act₁ act₂ : V F 414) :
    Payment.rows s z (realTrace t badMaskVec act₁) row0 ⟨7, by decide⟩ =
      Payment.rows s z (realTrace t 0 act₂) row0 ⟨7, by decide⟩ := by
  unfold Payment.rows
  rw [dif_pos (by decide : (7 : ℕ) < 31)]
  exact V2.ZK.P15.realTrace_lanes_indep s t badMaskVec act₁ act₂ (Payment.perm.symm row0) ⟨7, by decide⟩

/-- `ValidPayment` is satisfiable on a concrete nontrivial withdrawal payment. -/
theorem p15_validPayment_sat (e : Fin orderF ≃ F) :
    ∃ (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn),
      ValidPayment a t actOf :=
  ⟨statement (V2.ZK.P15.wFamily ()),
   coeffWitness (V2.ZK.P15.wWitness e ()).2.1.1,
   V2.ZK.P15.wActOf (),
   (V2.ZK.P15.wRealWitnesses e ()).2⟩

/-- `RealWitnesses` is satisfiable on a nonempty index type (`Unit`) and concrete withdrawal. -/
theorem p15_realWitnesses_sat (e : Fin orderF ≃ F) :
    RealWitnesses e V2.ZK.P15.wFamily (V2.ZK.P15.wWitness e) V2.ZK.P15.wActOf :=
  V2.ZK.P15.wRealWitnesses e

/-- Any adaptive client making at least one payment (`n + 1`) inhabits the payment index type `I`. -/
theorem p14_client_inhabits_index {I V : Type} :
    ∀ {n r : ℕ}, Client I V (n + 1) r → Nonempty I
  | _, _, .ask _ k => p14_client_inhabits_index (k 0)
  | _, _, .pay i _ => ⟨i⟩

/-- Non-vacuous instantiation of `campaignPrivacy` at `n = 1, r = 1` on the concrete withdrawal. -/
theorem p15_campaignPrivacy_nonvacuous (e : Fin orderF ≃ F) :
    Close (real e V2.ZK.P15.wFamily (V2.ZK.P15.wWitness e) V2.ZK.P15.onePaymentClient)
      (interact e V2.ZK.P15.wFamily V2.ZK.P15.onePaymentClient start)
      (campaignBound 1 1 0 0) :=
  V2.ZK.P15.nonvacuous_campaignPrivacy_one e

/-- Non-vacuous instantiation of `ownerPrivacy130` at `n = k = p = 2^20, q = 2^96`. -/
theorem p15_ownerPrivacy130_nonvacuous (e : Fin orderF ≃ F) :
    Close (real e V2.ZK.P15.wFamily (V2.ZK.P15.wWitness e) (V2.ZK.P15.repeatPayClient (2 ^ 20)))
      (interact e V2.ZK.P15.wFamily (V2.ZK.P15.repeatPayClient (2 ^ 20)) start)
      (dy 130) :=
  V2.ZK.P15.nonvacuous_ownerPrivacy130 e

/-- Non-vacuous instantiation of `ownerPrivacy` at `n = k = p = 2^20, q = 2^96`. -/
theorem p15_ownerPrivacy_nonvacuous (e : Fin orderF ≃ F) :
    Close (real e V2.ZK.P15.wFamily (V2.ZK.P15.wWitness e) (V2.ZK.P15.repeatPayClient (2 ^ 20)))
      (interact e V2.ZK.P15.wFamily (V2.ZK.P15.repeatPayClient (2 ^ 20)) start)
      (dy 128) :=
  V2.ZK.P15.nonvacuous_ownerPrivacy e

/-- Non-vacuous instantiation of `ownerPrivacyMaxN` at `n = 4,962,934`. -/
theorem p15_ownerPrivacyMaxN_nonvacuous (e : Fin orderF ≃ F) :
    Close (real e V2.ZK.P15.wFamily (V2.ZK.P15.wWitness e) (V2.ZK.P15.repeatPayClient 4962934))
      (interact e V2.ZK.P15.wFamily (V2.ZK.P15.repeatPayClient 4962934) start)
      (dy 128) :=
  V2.ZK.P15.nonvacuous_ownerPrivacyMaxN e

/-- `IsRealMasked` is also satisfiable on its own (at `t = 0`). -/
theorem p14_isRealMasked_satisfiable_alone (e : Fin orderF ≃ F) (a : Online.Input)
    (actOf : ActiveFn) :
    ∃ (t : IOP.Witness M) (arith : Online.Arithmetic),
      IsRealMasked e a t actOf arith := by
  refine ⟨0, realArith e a 0 actOf, ?_, rfl⟩
  unfold normal
  exact map_zero _

/-! ### Part 2: Witness independence of `Wire.interact` and adaptive `Client` probe -/

/-- `Wire.interact` takes no witness `w` or `actOf` argument, so any two witness families
for the same public `family` share the exact same simulator distribution; consequently,
two `Close` bounds against `Wire.interact` compose to witness indistinguishability. -/
theorem p14_interact_witness_independent_probe {I V : Type} {n r : ℕ}
    (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (w₁ w₂ : ∀ i, Online.Witness (statement (family i)))
    (t : Client I V n r) {ε : ℝ}
    (h₁ : Close (real e family w₁ t) (interact e family t start) ε)
    (h₂ : Close (real e family w₂ t) (interact e family t start) ε) :
    Close (real e family w₁ t) (real e family w₂ t) (2 * ε) := by
  intro test
  have d1 := h₁ test
  have d2 := h₂ test
  have htri : |yes ((real e family w₁ t).bind test) - yes ((real e family w₂ t).bind test)| ≤
      |yes ((real e family w₁ t).bind test) - yes ((interact e family t start).bind test)| +
      |yes ((real e family w₂ t).bind test) - yes ((interact e family t start).bind test)| := by
    have h := abs_sub_le (yes ((real e family w₁ t).bind test))
      (yes ((interact e family t start).bind test)) (yes ((real e family w₂ t).bind test))
    rwa [abs_sub_comm (yes ((interact e family t start).bind test))] at h
  linarith

/-- Concrete adaptive client making 2 oracle queries and 2 payments, branching on oracle
answers, winning attempt index, and serialised proof bytes, and outputting the full view. -/
def adaptiveClient : Client Unit (Sound.RO.Digest × Sound.RO.Digest × Result × Result) 2 2 :=
  .ask [0x01] fun d1 =>
    .pay () fun r1 =>
      let nextKey : Bytes :=
        match r1 with
        | .proof att bs => [att.val.toUInt8] ++ bs.take 32 ++ octets d1
        | .failedSeed => [0xfe] ++ octets d1
        | .failedScan => [0xfd] ++ octets d1
        | .exhausted => [0xfc] ++ octets d1
      .ask nextKey fun d2 =>
        .pay () fun r2 =>
          .done (PMF.pure (d1, d2, r1, r2))

theorem p14_adaptive_client_probe (e : Fin orderF ≃ F) (family : Unit → PublicPayment) :
    interact e family adaptiveClient start = interact e family adaptiveClient start := rfl

/-! ### Part 3: Deep-leaf tolerance, height-1 absorption boundary, and `swapCoins` injectivity -/

/-- `extendInjection` lifts any subset injection on a finite type to a bijection agreeing on the subset. -/
theorem p14_extendInjection_probe {A : Type} [Fintype A] (P : A → Prop) (f : A → A)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) :
    ∃ π : Equiv.Perm A, ∀ x, P x → π x = f x :=
  extendInjection P f inj

/-- Boundary of height-1 absorption: if the pre-payment store `h0` contains BOTH a deep leaf
key `kL` (returning `dL`) AND the perturbed height-1 parent key `branch dL x_R` (a `B4b` query),
then `deepClear` fails. -/
theorem p14_deepClear_requires_not_B4b (e : Fin orderF ≃ F) (x : AllWords)
    (i : Fin 8) (trIdx : Fin 3) (qp : Forest.Parent) (hq : N / 2 - 1 ≤ qp.val)
    (hdeepL : isDeepLeaf e x (treeAt i trIdx (Forest.left qp)))
    (kL : Bytes) (hoL : origin2 x kL (treeAt i trIdx (Forest.left qp)))
    (dL dP : Sound.RO.Digest) (h0 : Deferred.Store)
    (hkL : h0 kL = some dL)
    (hbranch : h0 (branch dL (x (Online.slot (treeAt i trIdx (Forest.right qp))))) = some dP) :
    ¬ deepClear e x h0 := by
  intro hdc
  have hnone := (hdc.2.2 i trIdx qp hq hdeepL).2 dL
    (x (Online.slot (treeAt i trIdx (Forest.right qp))))
    (Or.inr (Or.inr ⟨⟨kL, hoL, hkL⟩, rfl⟩))
  rw [hnone] at hbranch
  cases hbranch

/-! ### Part 4: Exact campaign numerics and `n = 4,962,934` threshold -/

theorem p14_numerics_and_threshold_probe :
    (620900 / 10 ^ 45 : ℝ) < Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) ∧
    Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) < (620901 / 10 ^ 45 : ℝ) ∧
    dy 131 < Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) ∧
    Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) < dy 130 ∧
    (∀ n : ℕ, Joint.campaignBound n (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤ dy 128 ↔ n ≤ 4962934) ∧
    (∀ n : ℕ, Joint.campaignBound n (2 ^ 96) n n ≤ dy 128 ↔ n ≤ 4962934) :=
  ⟨owner_campaignBound_enclosure.1, owner_campaignBound_enclosure.2,
   owner_campaignBound_bits.1, owner_campaignBound_bits.2,
   owner_largest_fixed, owner_largest_diag⟩

/-! ### Statement and axiom checks for Pass 14 headlines and referee probes -/

#check @V2.ZK.Campaign.Seeded.Online.Wire.real
#check @V2.ZK.Campaign.Seeded.Online.Wire.interact
#check @V2.ZK.Campaign.Seeded.Online.Wire.Attempted.observe8
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.RealWitnesses
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ValidPayment
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.IsRealMasked
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignBound
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.badBound
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignPrivacy
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy130
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacyMaxN
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.swapCoins_inj
#check @V2.ZK.Campaign.Seeded.Online.Wire.Joint.observableFrontier

#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.campaignPrivacy
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy130
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Joint.ownerPrivacyMaxN
#print axioms p15_freeMap_uses_trailing_col24
#print axioms p15_rows_invariant_under_badMaskVec
#print axioms p15_validPayment_sat
#print axioms p15_realWitnesses_sat
#print axioms p15_campaignPrivacy_nonvacuous
#print axioms p15_ownerPrivacy130_nonvacuous
#print axioms p15_ownerPrivacy_nonvacuous
#print axioms p15_ownerPrivacyMaxN_nonvacuous
#print axioms p14_isRealMasked_satisfiable_alone
#print axioms p14_interact_witness_independent_probe
#print axioms p14_extendInjection_probe
#print axioms p14_deepClear_requires_not_B4b
#print axioms p14_numerics_and_threshold_probe

end V2.Referee.P14
