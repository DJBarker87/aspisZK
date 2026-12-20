import Witness
import Enclosure
import Priv.P16.Binding

noncomputable section
namespace V2.Redirect2.Joint

open V2.Redirect2 V2.Redirect V2.Campaign V2.Cost2 V2.Cost2.Security V2.Sound.Geom V2.ZK.GeomLink
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK.P15 V2.SimSound V2.SimSound.NonVacuity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

private theorem pubPayment_stmt (pk serial : Key) :
    (statement (pubPayment pk serial)).statement = (pubPayment pk serial).data.toStatement := rfl

attribute [local irreducible] keyTrace realArith pubData pubPayment

/-- Concrete schedule with 2^20 independent uniformly sampled owner keys and fixed public salt. -/
def demoSchedule : Schedule (2^20) (2^20) where
  idx j := j
  salt _ := demoSalt

def redirectData (pk serial : Key) : Payment.Public :=
  { pubData pk serial with destination := wAddrTwo }

/-- For every owner key, changing the withdrawal destination alters the Fiat-Shamir public bytes
while leaving the algebraic spend witness valid. -/
theorem redirectWithWitness (sk : Key) :
    Payment.validPublic (redirectData (owner sk) (nf (keyInput sk))) ∧
    publicBytes (redirectData (owner sk) (nf (keyInput sk)))
        (pubPayment (owner sk) (nf (keyInput sk))).envelope ≠
      publicBytes (pubData (owner sk) (nf (keyInput sk)))
        (pubPayment (owner sk) (nf (keyInput sk))).envelope ∧
    Valid (Payment.relation (redirectData (owner sk) (nf (keyInput sk))).toStatement v2Geometry)
      (keyTrace sk) := by
  obtain ⟨⟨p, d, f, fp, wd⟩, tr, ct, ct'⟩ := pubData_valid (owner sk) (nf (keyInput sk))
  have nz : wAddrTwo ≠ 0 := by
    intro h
    exact absurd (congrArg Fin.val (congrFun h 0)) (by decide)
  have hne : wAddrTwo ≠ (pubData (owner sk) (nf (keyInput sk))).destination := by
    intro h
    have h0 : wAddrTwo 0 = wAddrOne 0 := by
      have := congrFun h 0
      unfold pubData at this
      exact this
    exact absurd (congrArg Fin.val h0) (by decide)
  have ht : (redirectData (owner sk) (nf (keyInput sk))).transfer = false := by
    unfold redirectData pubData; rfl
  refine ⟨⟨⟨p, d, f, fp, fun hf => ⟨(wd hf).1, (wd hf).2.1, nz⟩⟩, tr, ct, ct'⟩, ?_, ?_⟩
  · exact publicBytes_ne_of_destination_ne ht hne
  · have hst : (redirectData (owner sk) (nf (keyInput sk))).toStatement =
        (pubPayment (owner sk) (nf (keyInput sk))).data.toStatement := by
      unfold redirectData pubPayment; rfl
    rw [hst]
    exact keyTrace_valid sk

/-- Genuinely adaptive client constructed purely from the public challenge:
observes the first honest proof, slices its commitment root, queries the redirected
initial absorption key, requests a second honest proof, repeats the query, and continues. -/
def adaptive (p : Public (2^20) (2^20)) (r : ℕ)
    (more : Exchange.Bytes → Client (Fin (2^20)) Bool (2^20 - 2) r) :
    Client (Fin (2^20)) Bool (2^20) (r + 4) :=
  let i0 : Fin (2^20) := ⟨0, by decide⟩
  let i1 : Fin (2^20) := ⟨1, by decide⟩
  .ask [0xaa] fun d =>
    .pay i0 fun result =>
      let root := match result with
        | .proof _ bs => Strict.Sequential.slice bs 16 32
        | _ => octets d
      let env := (pubPayment (p.pk i0) (p.serial i0)).envelope
      let key := Exchange.header ++ publicBytes (redirectData (p.pk i0) (p.serial i0)) env ++ root
      .ask key fun y => .pay i1 fun _ => .ask key fun _ => .ask (octets y ++ [1]) fun z => more (octets z)

def plan (more : Exchange.Bytes → Client (Fin (2^20)) Bool (2^20 - 2) (2^96 - 4))
    (submit : View (Fin (2^20)) → Fin (2^20) → Offer)
    (p : Public (2^20) (2^20)) : Plan (Fin (2^20)) Bool (2^20) (2^96) (2^20) where
  family j := pubPayment (p.pk j) (p.serial j)
  client := adaptive p (2^96 - 4) more
  submit := submit

private theorem input_demo (x : Keys (2^20)) (j : Fin (2^20)) :
    input demoSchedule x j = keyInput (x j) := by
  funext i; rfl

def actOf (x : Keys (2^20)) (j : Fin (2^20)) : ActiveFn :=
  honestActOf (statement (pubPayment (owner (x j)) (nf (input demoSchedule x j)))).statement
    (coeffWitness (keyTrace (x j)))

private theorem keyTrace_valid_demo (x : Keys (2^20)) (j : Fin (2^20)) :
    Valid (Payment.relation (statement (pubPayment (owner (x j)) (nf (input demoSchedule x j)))).statement v2Geometry)
      (keyTrace (x j)) := by
  rw [pubPayment_stmt, input_demo]
  exact keyTrace_valid (x j)

def witness (more : Exchange.Bytes → Client (Fin (2^20)) Bool (2^20 - 2) (2^96 - 4))
    (submit : View (Fin (2^20)) → Fin (2^20) → Offer)
    (x : Keys (2^20)) : HonestData (plan more submit (publish demoSchedule x)).family :=
  fun j =>
    ⟨v2Geometry,
     ⟨keyTrace (x j), keyTrace_valid_demo x j⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     realArith v2EquivF_comp
       (statement (pubPayment (owner (x j)) (nf (input demoSchedule x j))))
       (coeffWitness (keyTrace (x j))) (actOf x j)⟩

theorem honest (more : Exchange.Bytes → Client (Fin (2^20)) Bool (2^20 - 2) (2^96 - 4))
    (submit : View (Fin (2^20)) → Fin (2^20) → Offer) (x : Keys (2^20)) :
    RealWitnesses v2EquivF_comp (plan more submit (publish demoSchedule x)).family
      (witness more submit x) (actOf x) := by
  intro j
  refine ⟨⟨keyTrace_normal (x j), rfl⟩, ?_⟩
  exact validPayment_of_valid _ v2Geometry ⟨keyTrace (x j), keyTrace_valid_demo x j⟩

theorem link (more : Exchange.Bytes → Client (Fin (2^20)) Bool (2^20 - 2) (2^96 - 4))
    (submit : View (Fin (2^20)) → Fin (2^20) → Offer) (x : Keys (2^20)) (j : Fin (2^20)) :
    ∃ l, Redirect.opening (witness more submit x j).2.1.val = input demoSchedule x l :=
  ⟨j, (keyTrace_opening (x j)).trans (input_demo x j).symm⟩

/-- Non-vacuous joint instantiation of `WalletKeysIndependentUniform`,
`V2.Redirect2.sound`, `destination`, `no_remainder`, and `total96` over 2^20
independent uniformly sampled owner keys at Q = 2^96, k = 2^20, U = 3840 * 2^96. -/
theorem joint
    (more : Exchange.Bytes → Client (Fin (2^20)) Bool (2^20 - 2) (2^96 - 4))
    (submit : View (Fin (2^20)) → Fin (2^20) → Offer)
    (meter : Meter (2^20) (2^20) (2^20) (V2.Campaign.Tape (2^20) (2^96)))
    (paid : accounted demoSchedule (plan more submit) meter (3840 * 2^96))
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    let build := plan more submit
    let keyLaw := V2.ZK.uniformOfFintype (Keys (2^20))
    WalletKeysIndependentUniform keyLaw ∧
    charged (2^96) (2^96 - 1369 * 2^20) (fun _ : Fin (2^20) => 1369) ∧
    (∀ x, remainder (build (publish demoSchedule x)).family
      (build (publish demoSchedule x)).client
      (build (publish demoSchedule x)).submit
      (target (build (publish demoSchedule x)).family)
      (wins demoSchedule build x) = 0) ∧
    jointMass keyLaw (fun x => realView (build (publish demoSchedule x)).family
        (build (publish demoSchedule x)).client (witness more submit x))
      (fun x => lossEvent (build (publish demoSchedule x)).family
        (build (publish demoSchedule x)).client (build (publish demoSchedule x)).submit
        (target (build (publish demoSchedule x)).family) (witness more submit x)) < dy 37 ∧
    jointMass keyLaw (fun x => realView (build (publish demoSchedule x)).family
        (build (publish demoSchedule x)).client (witness more submit x))
      (fun x => attempt (build (publish demoSchedule x)).family
        (build (publish demoSchedule x)).submit (2^96)) < dy 37 := by
  intro build keyLaw
  have hkeys : WalletKeysIndependentUniform keyLaw := rfl
  have hlinks := covers_of_openings demoSchedule build (witness more submit) (link more submit)
  have hs := V2.Redirect2.sound demoSchedule build meter (3840 * 2^96)
    keyLaw hkeys (witness more submit) actOf (honest more submit) (fun _ _ => rfl)
    (link more submit) paid pre cr
  have hd := V2.Redirect2.destination demoSchedule build meter (3840 * 2^96)
    keyLaw hkeys (witness more submit) actOf (honest more submit) (fun _ _ => rfl)
    (link more submit) paid pre cr
  exact ⟨hkeys,
    charge_prefixes _ (fun _ => le_rfl) (by decide),
    fun x => no_remainder demoSchedule build hlinks x,
    lt_of_le_of_lt (hs.1.trans (min_le_right _ _)) total96,
    lt_of_le_of_lt (hd.trans (min_le_right _ _)) total96⟩

private def dummyClient : (n Q : ℕ) → Client Unit Unit n Q
  | 0, 0 => .done (PMF.pure ())
  | n + 1, Q => .pay () fun _ => dummyClient n Q
  | 0, Q + 1 => .ask [] fun _ => dummyClient 0 Q

private theorem openingBound_nonneg (t h m : ℕ) : 0 ≤ openingBound t h m := by
  unfold openingBound
  refine le_min zero_le_one (add_nonneg ?_ ?_)
  · unfold ownerBound
    split_ifs with hc
    · have h1 : (0 : ℚ) ≤ pM^10 - t := by linarith [hc.2]
      have h2 : (0 : ℚ) ≤ pM^14 - t := by
        have : (pM : ℚ)^10 ≤ (pM : ℚ)^14 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
        linarith [hc.2]
      have h3 : (0 : ℚ) ≤ pM^24 - t - h - 2*m := by
        have : (pM : ℚ)^10 * 2 ≤ (pM : ℚ)^24 := by norm_num [pM]
        have hm : ((h : ℚ) + 2*(m : ℚ)) ≤ (t : ℚ) := by exact_mod_cast hc.1
        linarith [hc.2]
      have h4 : (0 : ℚ) ≤ pM^24 - t := by
        have : (pM : ℚ)^10 ≤ (pM : ℚ)^24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
        linarith [hc.2]
      exact Rat.cast_nonneg.mpr (le_min zero_le_one (by positivity))
    · norm_num
  · unfold crBound
    split_ifs with hc
    · have h4 : (0 : ℚ) ≤ pM^24 - t := by
        have : (pM : ℚ)^10 ≤ (pM : ℚ)^24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
        linarith [hc]
      exact Rat.cast_nonneg.mpr (le_min zero_le_one (by positivity))
    · norm_num

set_option exponentiation.threshold 512 in
/-- At Q = 2^128, the SHA-256 birthday term in `overhead` already exceeds 1,
so `total > 1` and the capped bound `min 1 total` equals 1. -/
theorem total128_gt_one :
    (1 : ℝ) < total (2^20) (2^128) 1 (3840 * 2^128) (2^20) (2^20) := by
  unfold total
  have hopen := openingBound_nonneg (work (2^20) (2^128) 1 (3840 * 2^128)) (2^20) (2^20)
  have hover : (1 : ℝ) < overhead (2^20) (2^128) := by
    unfold overhead oracleCost
    have hcl := Joint.campaignPrivacy v2EquivF_comp wFamily V2.Campaign.Checks.data wActOf
      (dummyClient (2^20) (2^128)) (2^128) 0 0 (by omega) V2.Campaign.Checks.honest
    have hpriv : (0 : ℝ) ≤ Joint.campaignBound (2^20) (2^128) 0 0 :=
      le_trans (abs_nonneg _) (hcl (fun _ => PMF.pure true))
    have hcoup : (0 : ℝ) ≤ 1369 * ((2^20 : ℕ) : ℝ) *
        (((2^128 : ℕ) : ℝ) + 1124 * ((2^20 : ℕ) : ℝ)) / (radix : ℝ) := by positivity
    have hstark : (0 : ℝ) ≤ (((2^128 + 1124 * 2^20 : ℕ) : ℝ) *
        ((factor * readLimit : ℚ) : ℝ)) := by
      have hf : (0 : ℚ) ≤ factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
      have hr : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
      exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr))
    have hJ : (1 : ℚ) < J (2^128 + 1124 * 2^20) := by
      unfold J
      have hs : (2 : ℚ)^128 ≤ ((2^128 + 1124 * 2^20 : ℕ) : ℚ) := by
        push_cast; linarith [show (0 : ℚ) ≤ 1124 * 2^20 by positivity]
      have hsq : ((2 : ℚ)^256) <
          ((2^128 + 1124 * 2^20 : ℕ) : ℚ) * (((2^128 + 1124 * 2^20 : ℕ) : ℚ) + 1) := by
        have h256 : (2 : ℚ)^256 = (2 : ℚ)^128 * (2 : ℚ)^128 := by rw [← pow_add]
        rw [h256]
        nlinarith [show (0 : ℚ) < (2 : ℚ)^128 by positivity]
      rw [one_lt_div (by positivity)]
      have hch : (0 : ℚ) ≤ (((2^128 + 1124 * 2^20).choose 2 : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
    have hJR : (1 : ℝ) < ((J (2^128 + 1124 * 2^20) : ℚ) : ℝ) := by exact_mod_cast hJ
    exact lt_add_of_nonneg_of_lt (add_nonneg hpriv hcoup) (lt_add_of_nonneg_of_lt hstark hJR)
  linarith

#print axioms redirectWithWitness
#print axioms joint
#print axioms total128_gt_one
end V2.Redirect2.Joint
