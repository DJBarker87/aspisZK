import model5.Translated
import model5.ParametricTestKeys
import model5.ReplayAccept

/-!
# Real `n = 1, Q = 1287` Non-Vacuity Instance for `V2Model.Model5`

Constructs a genuine `n = 1, Q = 1287, k = 1, h = 1, m = 1` PIN-3 campaign anchored
at the frozen `65,372`-byte withdrawal `5406a314`:
1. `build5 : PublicPin3 1 1 → Live.Plan Unit Wire.Result 1 1287 1` uses the parametric
   PIN-3 withdrawal family `ParametricWithdrawal.familyOf`, the `1,287`-query frozen
   observer `Withdrawal.observer`, and submits `Withdrawal.offer` on `Withdrawal.view`
   (and `emptyOffer` otherwise).
2. `setting5 : Setting5 withdrawalSchedule (sentinelGood withdrawalSchedule) build5`
   guards honest witnesses by `sentinelGood withdrawalSchedule` (`inCommitment 0 9 ≠ 0 ∧
   change 0 9 ≠ 0`), supplies the symbolic 57-block Poseidon2 witness `symWitness x` for
   every good key `x`, and sets `acceptedSpends Withdrawal.testKeys Withdrawal.view = [0]`
   (non-empty), validated inside the Lean kernel by `Replay.withdrawal_accepts_proved`.
3. `runningPremises5`, `sourcePremises5`, `faerieInputs5`, and `faerieMasked5`
   discharge all modelling and translated-helper input premises constructively for every
   good key `x`, with `Faerie.LocalSteps` already unconditionally discharged against
   frozen `FGProver.Funs` (`54792cd6`).
4. `instOwnerMeter`, `instNfMeter`, `instSaltMeter` discharge BOTH `WorkAccounting5`
   (at `U = 1`, `work 1 1287 1 1 = 99,028,673,188`) and `CryptoAssumptions5` using the
   proved upper bound `mass (simWorldLaw _ 1 1287) (seen ... = Withdrawal.view) ≤ 2^-512`,
   yielding zero-uninstantiated-hypothesis instantiations of ALL THREE headlines
   `V2Model.Model5.secure`, `secure_source`, and `secure_translated`.
5. Proves the exact numerical enclosure for this instance:
   `1588 / 2^133 < Live.modelBound 1 1287 1 1 1 1 < 1597 / 2^133` (`≈ 2^-122.366`),
   `pin3PrivacyBound 1 1287 0 0 < 1 / 2^130`, and
   `0 ≤ sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule) ≤ 1 - 1 / p^10 < 1`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.Instance

open Aeneas Aeneas.Std FGProver
open FGProver.aspis_core.field FGProver.aspis_core.field.quintic
open V2 V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Run
open V2.Redirect V2.Redirect2 V2.Campaign V2.Cost V2.Cost2 V2.Cost2.Security
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.SimSound3 V2.Helper3 V2.MultiRho3
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open V2Model V2Model.Withdrawal V2Model.Model5 V2Model.Model5.ParametricWithdrawal
open V2Model.Model5.Replay
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512

attribute [local irreducible] Withdrawal.view Withdrawal.testKeys Withdrawal.observer Withdrawal.frozenLog
  symWitness withdrawalSchedule publishPin3 sentinelGood

/-! ## 1. Campaign Plan, Guarded Setting, and Non-Empty `acceptedSpends` -/

/-- Empty-proof fallback offer submitted on views other than `Withdrawal.view`. -/
def emptyOffer : Offer where
  pay := Withdrawal.pay
  env := Withdrawal.envelope
  proof := []
  claims := []
  order := Withdrawal.order
  counters := Withdrawal.counters

private theorem runBatch_emptyOffer_none (z : Exchange.Trace) (i : Fin 1) :
    (V2.Campaign.runBatch z (fun _ : Fin 1 => emptyOffer)).val i = none := by
  unfold V2.Campaign.runBatch
  rw [V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val]
  dsimp only
  unfold emptyOffer V2.Cost3.extractFromByteIndexV3M V2.Cost3.replayByteTranscriptM
  rw [V2.Cost.CostM.bind_val, V2.Cost.CostM.bind_val]
  have hfmt : (V2.Cost3.checkFormatM (publicBytes Withdrawal.pay Withdrawal.envelope) []).val = false := by
    unfold V2.Cost3.checkFormatM
    simp [V2.Cost.CostM.bind_val]
  rw [hfmt]
  simp

/-- Real `n = 1, Q = 1287, k = 1` PIN-3 campaign plan over `PublicPin3 1 1`:
uses the parametric withdrawal family, the `1,287`-query frozen observer, and submits
the real `65,372`-byte frozen withdrawal `5406a314` on `Withdrawal.view`. -/
def build5 (p : PublicPin3 1 1) : Live.Plan Unit Wire.Result 1 1287 1 where
  family := familyOf p
  client := Withdrawal.observer
  submit v _ := if v = Withdrawal.view then Withdrawal.offer else emptyOffer

/-- Symbolic `GoodKey`-guarded honest witness for every key satisfying `sentinelGood`. -/
def honestData5 (x : Keys 1) (hx : sentinelGood withdrawalSchedule x) :
    Live.HonestData (build5 (publishPin3 withdrawalSchedule x)).family :=
  fun _ =>
    ⟨v2Geometry,
     ⟨symWitness x, symWitness_valid x hx⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     realArith v2EquivF_comp
       (statement (requestOf (publishPin3 withdrawalSchedule x)))
       (coeffWitness (symWitness x))
       (rustActOf (statement (requestOf (publishPin3 withdrawalSchedule x))).statement
         (coeffWitness (symWitness x)))⟩

/-- Complete `Setting5` for the frozen withdrawal campaign with non-empty
`acceptedSpends Withdrawal.testKeys Withdrawal.view = [0]`. -/
def setting5 : Setting5 withdrawalSchedule (sentinelGood withdrawalSchedule) build5 where
  redirectTarget x _ a :=
    a.pay.nullifier = (familyOf (publishPin3 withdrawalSchedule x) ()).data.nullifier
  redirectTarget_same_nullifier _ _ _ _ h := h
  honestData := honestData5
  honestGeom _ _ _ := rfl
  honestLink x _ _ := ⟨0, symWitness_opening x⟩
  poolDeposits _ _ := []
  poolDepositsValid _ _ := ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  priorSpends _ _ := []
  priorSpendsValid _ _ := ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  acceptedSpends x v := if x = Withdrawal.testKeys ∧ v = Withdrawal.view then [(0 : Fin 1)] else []
  acceptedSpendsValid x v i hi := by
    by_cases h : x = Withdrawal.testKeys ∧ v = Withdrawal.view
    · rw [ite_eq_left h] at hi
      have hi0 : i = 0 := List.mem_singleton.mp hi
      rcases h with ⟨rfl, rfl⟩
      subst hi0
      change V2.Campaign.Pin3.accepts 1287 Withdrawal.view.1
        (if Withdrawal.view = Withdrawal.view then Withdrawal.offer else emptyOffer)
      rw [ite_eq_left rfl]
      exact withdrawal_accepts_proved
    · rw [ite_eq_right h] at hi
      cases hi
  acceptedSpendsDistinctNf x v a b ha hb hne := by
    have hlen : (if x = Withdrawal.testKeys ∧ v = Withdrawal.view then [(0 : Fin 1)] else []).length ≤ 1 := by
      split_ifs <;> decide
    omega
  acceptedSpendsDisjointPrior _ _ _ he _ _ := by cases he
  dupClaim _ := none

theorem setting5_acceptedSpends_nonempty :
    setting5.acceptedSpends Withdrawal.testKeys Withdrawal.view = [0] := by
  change (if Withdrawal.testKeys = Withdrawal.testKeys ∧ Withdrawal.view = Withdrawal.view
    then [(0 : Fin 1)] else []) = [0]
  rw [ite_eq_left ⟨rfl, rfl⟩]

theorem setting5_at_testKeys_family :
    (build5 (publishPin3 withdrawalSchedule Withdrawal.testKeys)).family = Withdrawal.family :=
  familyOf_publishPin3_testKeys

theorem setting5_at_testKeys_submit :
    (build5 (publishPin3 withdrawalSchedule Withdrawal.testKeys)).submit Withdrawal.view 0 = Withdrawal.offer := by
  change (if Withdrawal.view = Withdrawal.view then Withdrawal.offer else emptyOffer) = _
  rw [ite_eq_left rfl]

/-! ## 2. Uniform Key Law, Running/Source Modelling Premises, and `Faerie.Inputs` -/

def keyLaw5 : PMF (Keys 1) := V2.ZK.uniformOfFintype (Keys 1)

theorem keyLaw5_uniform : WalletKeysIndependentUniform keyLaw5 := rfl

def runningPremises5 :
    RunningModellingPremises5 withdrawalSchedule (sentinelGood withdrawalSchedule)
      build5 setting5.honestData keyLaw5 where
  keysUniform := keyLaw5_uniform
  seedLaw _ _ := productLaw _ 1
  seedEntropy _ _ := rfl
  rustMasked x _ _ :=
    V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realArith_isRealMasked v2EquivF_comp
      (statement (requestOf (publishPin3 withdrawalSchedule x)))
      (coeffWitness (symWitness x)) (symWitness_normal x)
      (rustActOf (statement (requestOf (publishPin3 withdrawalSchedule x))).statement
        (coeffWitness (symWitness x)))

def sourcePremises5 :
    SourceModellingPremises5 withdrawalSchedule (sentinelGood withdrawalSchedule)
      build5 setting5.honestData keyLaw5 where
  keysUniform := keyLaw5_uniform
  srcLaw _ _ := productLaw _ 1
  srcEntropy _ _ := rfl
  actual x hx z :=
    executeWith traceOrder v2EquivF_comp
      (V2.ZK3.Campaign.Deferred.oracle _ start z.1)
      (calls (build5 (publishPin3 withdrawalSchedule x)).family
        (setting5.honestData x hx)
        (record (build5 (publishPin3 withdrawalSchedule x)).client [] []))
      z.2
  refines _ _ z := monitoredRuns v2EquivF_comp _ _ _ _ z.2 False
  rustMasked x _ _ :=
    V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realArith_isRealMasked v2EquivF_comp
      (statement (requestOf (publishPin3 withdrawalSchedule x)))
      (coeffWitness (symWitness x)) (symWitness_normal x)
      (rustActOf (statement (requestOf (publishPin3 withdrawalSchedule x))).statement
        (coeffWitness (symWitness x)))

private theorem m_val_lt_u32 (a : M) : a.val < 2 ^ UScalarTy.U32.numBits := by
  have hlt : a.val < p := a.val_lt
  have hp : p = 2147483647 := rfl
  have hu : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl
  omega

private def toM31 (a : M) : M31 := UScalar.ofNatCore a.val (m_val_lt_u32 a)

private theorem toM31_val (a : M) : (toM31 a).val = a.val := by
  unfold toM31; exact UScalar.ofNatCore_val_eq _

private theorem toM31_canon (a : M) : FGArith.CanonM31 (toM31 a) := by
  unfold FGArith.CanonM31; rw [toM31_val]; exact a.val_lt

private def encodeF (z : F) : Quintic :=
  let v := F5.fromF z
  FGArith.five (toM31 v.c0) (toM31 v.c1) (toM31 v.c2) (toM31 v.c3) (toM31 v.c4)

private theorem encodeF_canon (z : F) : Faerie.canonical (encodeF z) := by
  rw [← FGArith.canonF_iff_canonical]
  unfold encodeF FGArith.CanonF FGArith.five FGArith.limb
  exact ⟨toM31_canon _, toM31_canon _, toM31_canon _, toM31_canon _, toM31_canon _⟩

private theorem encodeF_decode (z : F) : Faerie.decode (encodeF z) = z := by
  rw [← FGArith.absF_eq_decode]
  unfold encodeF FGArith.absF FGArith.eval5 FGArith.absM31 FGArith.five FGArith.limb
  have hcast (a : M) : ((toM31 a).val : M) = a := by rw [toM31_val, ZMod.natCast_zmod_val]
  dsimp only
  simp only [Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hcast]
  have hf := F5.toF_fromF z
  unfold F5.toF at hf
  exact hf

private theorem usize_1024_le : 1024 ≤ Usize.max := by
  scalar_tac

private def mkColVec (f : Fin 1024 → M31) : alloc.vec.Vec M31 :=
  ⟨⟨1024, (Array.make 1024#usize (List.ofFn f) (by rw [List.length_ofFn]; rfl)).list, usize_1024_le⟩⟩

private theorem mkColVec_val (f : Fin 1024 → M31) : (mkColVec f).val = List.ofFn f := by
  change (Array.make 1024#usize (List.ofFn f) (by rw [List.length_ofFn]; rfl)).val = List.ofFn f
  exact Array.make_val _ _ _

/-- Constructive `Faerie.Inputs` for any statement with `appendIndex = 5` and any witness `t`. -/
def mkFaerieInputs {s : Payment.Statement} (hidx : s.appendIndex = 5) (t : IOP.Witness M) :
    Faerie.Inputs s t where
  trace x :=
    Array.make 24#usize
      (List.ofFn fun c : Fin 24 =>
        mkColVec fun r : Fin 1024 =>
          toM31 ((V2.ZK3.Concrete.freeMap x + t) ⟨c.val, by omega⟩ (Payment.perm (Payment.number.symm r))))
      (by rw [List.length_ofFn]; rfl)
  cells x c := by
    have hval : ((Array.make 24#usize (List.ofFn fun c : Fin 24 =>
          mkColVec fun r : Fin 1024 =>
            toM31 ((V2.ZK3.Concrete.freeMap x + t) ⟨c.val, by omega⟩ (Payment.perm (Payment.number.symm r))))
          (by rw [List.length_ofFn]; rfl)).val[c.val]'(by rw [Array.make_val, List.length_ofFn]; exact c.isLt)).val =
        List.ofFn fun r : Fin 1024 =>
          toM31 ((V2.ZK3.Concrete.freeMap x + t) ⟨c.val, by omega⟩ (Payment.perm (Payment.number.symm r))) := by
      simp only [Array.make_val, List.getElem_ofFn, mkColVec_val]
    refine ⟨by rw [hval, List.length_ofFn], fun r => ?_⟩
    have hget : (((Array.make 24#usize (List.ofFn fun c : Fin 24 =>
          mkColVec fun r : Fin 1024 =>
            toM31 ((V2.ZK3.Concrete.freeMap x + t) ⟨c.val, by omega⟩ (Payment.perm (Payment.number.symm r))))
          (by rw [List.length_ofFn]; rfl)).val[c.val]'(by rw [Array.make_val, List.length_ofFn]; exact c.isLt)).val[r.val]'(by rw [hval, List.length_ofFn]; exact r.isLt)) =
        toM31 ((V2.ZK3.Concrete.freeMap x + t) ⟨c.val, by omega⟩ (Payment.perm (Payment.number.symm r))) := by
      simp only [hval, List.getElem_ofFn]
    dsimp only
    rw [hget, toM31_val, ZMod.natCast_zmod_val]
    refine ⟨((V2.ZK3.Concrete.freeMap x + t) ⟨c.val, by omega⟩ (Payment.perm (Payment.number.symm r))).val_lt, ?_⟩
    unfold Payment.cell Payment.base baseCol realTrace
    have hc27 : c.val < 27 := by omega
    simp only [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt hc27, hc27, ↓reduceDIte]
  index := 5#u64
  indexEq := hidx
  encode := encodeF
  canon := encodeF_canon
  decodes := encodeF_decode

def faerieInputs5 (x : Keys 1) (hx : sentinelGood withdrawalSchedule x) (_ : Unit) :
    Faerie.Inputs
      (statement ((build5 (publishPin3 withdrawalSchedule x)).family ())).statement
      (coeffWitness (setting5.honestData x hx ()).2.1.1) :=
  mkFaerieInputs rfl _

theorem faerieMasked5 (x : Keys 1) (hx : sentinelGood withdrawalSchedule x) (j : Unit) :
    IsRealMasked v2EquivF_comp
      (statement ((build5 (publishPin3 withdrawalSchedule x)).family j))
      (coeffWitness (setting5.honestData x hx j).2.1.1)
      (Faerie.translated (faerieInputs5 x hx j))
      (setting5.honestData x hx j).2.2.2 := by
  rw [translatedEq_proved (faerieInputs5 x hx j)]
  exact sourcePremises5.rustMasked x hx j

/-! ## 3. Parametric Instantiations (Any External Work Accounting and Crypto Assumptions) -/

/-- Running-counter theorem instantiated on the real frozen withdrawal campaign `setting5`,
requiring only external `WorkAccounting5` and `CryptoAssumptions5`. -/
theorem withdrawal_secure_parametric {U : ℕ}
    {ownerMeter : MeterPin3 1 1 1 (Live.Tape 1 1287)}
    {nfMeter : WorkMeter (Keys 1 × Live.Tape 1 1287) NullifierPair}
    {saltMeter : WorkMeter (Keys 1 × Live.Tape 1 1287) SaltCollisionPair}
    (W : WorkAccounting5 withdrawalSchedule build5 (derivedLedgerOfTape5 setting5) setting5.dupClaim
      ownerMeter nfMeter saltMeter U)
    (C : CryptoAssumptions5 v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_run := runningCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule)
      build5 setting5.honestData runningPremises5.seedLaw
    let μ_sim := simCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule) build5
    let μ_sim_noAbort := simCampaign5NoAbort keyLaw5 withdrawalSchedule build5
    let q := sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule)
    let t := work 1 1287 1 U
    (V2.Campaign.mass μ_run (badSoundEvent5 setting5) ≤ min 1 (Live.overhead 1 1287) ∧
      V2.Campaign.mass μ_run (fun p => badSoundEvent5 setting5 p ∨ isAbort p) ≤ min 1 (Live.overhead 1 1287 + q)) ∧
    (V2.Campaign.mass μ_run (badRedirectEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ)) ∧
      V2.Campaign.mass μ_run (fun p => badRedirectEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ) + q)) ∧
    (Close μ_run μ_sim (pin3PrivacyBound 1 1287 0 0) ∧
      Close μ_run μ_sim_noAbort (pin3PrivacyBound 1 1287 0 0 + q)) ∧
    (V2.Campaign.mass μ_run (badDupNoteEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ)) ∧
      V2.Campaign.mass μ_run (fun p => badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ) + q)) ∧
    (V2.Campaign.mass μ_run (fun p => badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p) ≤
        min 1 (Live.modelBound 1 1287 1 U 1 1) ∧
      V2.Campaign.mass μ_run (fun p =>
          badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.modelBound 1 1287 1 U 1 1 + q) ∧
      V2.Campaign.mass μ_run isAbort = q) :=
  V2Model.Model5.secure setting5 W keyLaw5 runningPremises5 C

/-- Translated PIN-3 theorem instantiated on the real frozen withdrawal campaign `setting5`
with ZERO `Faerie.LocalSteps`, ZERO `ArrayIntoIterSpec`, and ZERO `Pin2ToPin3RelationBridge`. -/
theorem withdrawal_secure_translated_parametric {U : ℕ}
    {ownerMeter : MeterPin3 1 1 1 (Live.Tape 1 1287)}
    {nfMeter : WorkMeter (Keys 1 × Live.Tape 1 1287) NullifierPair}
    {saltMeter : WorkMeter (Keys 1 × Live.Tape 1 1287) SaltCollisionPair}
    (W : WorkAccounting5 withdrawalSchedule build5 (derivedLedgerOfTape5 setting5) setting5.dupClaim
      ownerMeter nfMeter saltMeter U)
    (C : CryptoAssumptions5 v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_src := sourceCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule)
      build5 setting5.honestData sourcePremises5.srcLaw sourcePremises5.actual
    let μ_sim := simCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule) build5
    let μ_sim_noAbort := simCampaign5NoAbort keyLaw5 withdrawalSchedule build5
    let q := sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule)
    let t := work 1 1287 1 U
    (V2.Campaign.mass μ_src (badSoundEvent5 setting5) ≤ min 1 (Live.overhead 1 1287) ∧
      V2.Campaign.mass μ_src (fun p => badSoundEvent5 setting5 p ∨ isAbort p) ≤ min 1 (Live.overhead 1 1287 + q)) ∧
    (V2.Campaign.mass μ_src (badRedirectEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ)) ∧
      V2.Campaign.mass μ_src (fun p => badRedirectEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ) + q)) ∧
    (Close μ_src μ_sim (pin3PrivacyBound 1 1287 0 0) ∧
      Close μ_src μ_sim_noAbort (pin3PrivacyBound 1 1287 0 0 + q)) ∧
    (V2.Campaign.mass μ_src (badDupNoteEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ)) ∧
      V2.Campaign.mass μ_src (fun p => badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ) + q)) ∧
    (V2.Campaign.mass μ_src (fun p => badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p) ≤
        min 1 (Live.modelBound 1 1287 1 U 1 1) ∧
      V2.Campaign.mass μ_src (fun p =>
          badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.modelBound 1 1287 1 U 1 1 + q) ∧
      V2.Campaign.mass μ_src isAbort = q) :=
  V2Model.Model5.secure_translated setting5 W keyLaw5 keyLaw5_uniform
    sourcePremises5.srcLaw sourcePremises5.srcEntropy sourcePremises5.actual
    sourcePremises5.refines faerieInputs5 faerieMasked5 C

/-! ## 4. Hit Probability Bound `≤ 2^-512` and Concrete Meters (`U = 1`) -/

private theorem execSim_tr_ask_suffix {I V : Type} (family : I → PublicPayment) :
    ∀ {n r : ℕ} (c : Client I V n r) (ω : Fin n → SimStep) (Q : ℕ) (hQ : r + 1124 * n ≤ Q)
      (w : Words Q) (tr_pure : Exchange.Trace) (P_tx : V2.ZK3.Campaign.Deferred.Store) (tr_ask : Exchange.Trace)
      (qs : List I) (txParents : List RO.Digest),
      ∃ pfx, (execSim v2EquivF_comp family c ω Q hQ w tr_pure P_tx tr_ask qs txParents).tr_ask =
        pfx ++ tr_ask
  | _, _, .done _, _, _, _, _, _, _, tr_ask, _, _ => ⟨[], rfl⟩
  | _, _, .ask b k, ω, Q, hQ, w, tr_pure, P_tx, tr_ask, qs, txParents => by
    unfold execSim
    cases hP : P_tx b with
    | some d =>
      obtain ⟨pfx, hp⟩ := execSim_tr_ask_suffix family (k d) ω Q (by omega) w tr_pure P_tx
        ((b, d) :: tr_ask) qs txParents
      exact ⟨pfx ++ [(b, d)], by rw [hp, List.append_assoc]; rfl⟩
    | none =>
      let tw := tailWords (by omega) w
      let y := (tr_pure.lookup b).getD tw.1
      obtain ⟨pfx, hp⟩ := execSim_tr_ask_suffix family (k y) ω (Q - 1) (by omega) tw.2
        ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents
      exact ⟨pfx ++ [(b, y)], by rw [hp, List.append_assoc]; rfl⟩
  | _, _, .pay i k, ω, Q, hQ, w, tr_pure, P_tx, tr_ask, qs, txParents => by
    unfold execSim
    dsimp only
    cases hst : (ω 0).1 with
    | inr isScan =>
      exact execSim_tr_ask_suffix family _ _ _ _ _ _ _ tr_ask _ _
    | inl sc =>
      dsimp only
      split
      · exact execSim_tr_ask_suffix family _ _ _ _ _ _ _ tr_ask _ _
      · exact execSim_tr_ask_suffix family _ _ _ _ _ _ _ tr_ask _ _

private theorem frozenLog_head2 :
    ∃ q₀ d₀ q₁ d₁ rest,
      Withdrawal.frozenLog.data = (q₀, d₀) :: (q₁, d₁) :: rest ∧ q₀ ≠ q₁ := by
  have hlen : Withdrawal.frozenLog.data.length = 1287 := Withdrawal.frozenLog.size
  match h : Withdrawal.frozenLog.data with
  | (q₀, d₀) :: (q₁, d₁) :: rest =>
    refine ⟨q₀, d₀, q₁, d₁, rest, rfl, ?_⟩
    have h01 := frozenLog_keys_nodup ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have h0 : Withdrawal.frozenLog.data[0]'(by rw [Withdrawal.frozenLog.size]; decide) = (q₀, d₀) := by
      simp [h]
    have h1 : Withdrawal.frozenLog.data[1]'(by rw [Withdrawal.frozenLog.size]; decide) = (q₁, d₁) := by
      simp [h]
    simpa [h0, h1] using h01
  | [] | [_] => simp [h] at hlen

private theorem cast_execSim_tr_ask {I V : Type} {n r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (family : I → PublicPayment) (c : Client I V n r₁) (ω : Fin n → SimStep)
    (Q : ℕ) (hQ₁ : r₁ + 1124 * n ≤ Q) (hQ₂ : r₂ + 1124 * n ≤ Q)
    (w : Words Q) (tr_pure : Exchange.Trace) (P_tx : V2.ZK3.Campaign.Deferred.Store) (tr_ask : Exchange.Trace)
    (qs : List I) (txParents : List RO.Digest) :
    (execSim v2EquivF_comp family (hr ▸ c) ω Q hQ₂ w tr_pure P_tx tr_ask qs txParents).tr_ask =
      (execSim v2EquivF_comp family c ω Q hQ₁ w tr_pure P_tx tr_ask qs txParents).tr_ask := by
  subst hr; rfl

private theorem askAll_execSim_congr (family : Unit → PublicPayment) {l₁ l₂ : Exchange.Trace}
    (hl : l₁ = l₂) (ω : Fin 1 → SimStep) (Q : ℕ)
    (hQ₁ : l₁.length + 1124 * 1 ≤ Q) (hQ₂ : l₂.length + 1124 * 1 ≤ Q)
    (w : Words Q) (tr_pure : Exchange.Trace) (P_tx : V2.ZK3.Campaign.Deferred.Store) (tr_ask : Exchange.Trace)
    (qs : List Unit) (txParents : List RO.Digest) :
    (execSim v2EquivF_comp family (Withdrawal.askAll l₁) ω Q hQ₁ w tr_pure P_tx tr_ask qs txParents).tr_ask =
      (execSim v2EquivF_comp family (Withdrawal.askAll l₂) ω Q hQ₂ w tr_pure P_tx tr_ask qs txParents).tr_ask := by
  subst hl; rfl

private theorem seen_eq_view_implies_words (family : Unit → PublicPayment)
    (q₀ q₁ : Bytes) (d₀ d₁ : RO.Digest) (rest : Exchange.Trace)
    (hlog : Withdrawal.frozenLog.data = (q₀, d₀) :: (q₁, d₁) :: rest) (hne : q₀ ≠ q₁)
    (ω : Fin 1 → SimStep) (w : Words (1287 + 1124 * 1))
    (hseen : Live.seen family Withdrawal.observer (ω, w) = Withdrawal.view) :
    w ⟨0, by decide⟩ = d₀ ∧ w ⟨1, by decide⟩ = d₁ := by
  have hvfst : Withdrawal.view.1 = Withdrawal.frozenLog.data.reverse := by
    unfold Withdrawal.view; rfl
  have htr : (Live.sim family Withdrawal.observer (ω, w)).tr_ask = Withdrawal.frozenLog.data.reverse := by
    have h := congrArg Prod.fst hseen
    rw [hvfst] at h; exact h
  unfold Live.sim Withdrawal.observer at htr
  rw [cast_execSim_tr_ask Withdrawal.frozenLog.size family (Withdrawal.askAll Withdrawal.frozenLog.data)
    ω (1287 + 1124 * 1) (by rw [Withdrawal.frozenLog.size]) le_rfl w [] start [] [] []] at htr
  have htr2 : (execSim v2EquivF_comp family (Withdrawal.askAll ((q₀, d₀) :: (q₁, d₁) :: rest))
      ω (1287 + 1124 * 1) (by rw [← hlog, Withdrawal.frozenLog.size]) w [] start [] [] []).tr_ask =
      ((q₀, d₀) :: (q₁, d₁) :: rest).reverse := by
    rw [← askAll_execSim_congr family hlog ω (1287 + 1124 * 1) (by rw [Withdrawal.frozenLog.size])
      (by rw [← hlog, Withdrawal.frozenLog.size]) w [] start [] [] [], htr, hlog]
  have hst0 : start q₀ = none := rfl
  have hst1 : start q₁ = none := rfl
  have hlu0 : ([].lookup q₀ : Option RO.Digest) = none := rfl
  have hlu1 : ([(q₀, (tailWords (by omega) w).1)].lookup q₁ : Option RO.Digest) = none := by
    simp [List.lookup, beq_false_of_ne hne.symm]
  unfold Withdrawal.askAll at htr2
  unfold execSim at htr2
  simp only [hst0, hlu0, Option.getD_none] at htr2
  unfold Withdrawal.askAll at htr2
  unfold execSim at htr2
  simp only [hst1, hlu1, Option.getD_none] at htr2
  obtain ⟨pfx, hpfx⟩ := execSim_tr_ask_suffix family (Withdrawal.askAll rest) ω _ _ _ _ _ _ _ _
  rw [hpfx] at htr2
  have hrev := congrArg List.reverse htr2
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.cons_append, List.reverse_reverse] at hrev
  have h0 : (q₀, (tailWords (by omega) w).1) = (q₀, d₀) := by
    injection hrev with hhead _
  have h1 : (q₁, (tailWords (by omega) (tailWords (by omega) w).2).1) = (q₁, d₁) := by
    injection hrev with _ htl
    injection htl with hhead2 _
  have hw0 : (tailWords (by omega) w).1 = w ⟨0, by decide⟩ := rfl
  have hw1 : (tailWords (by omega) (tailWords (by omega) w).2).1 = w ⟨1, by decide⟩ := rfl
  rw [hw0] at h0; rw [hw1] at h1
  exact ⟨(Prod.mk.inj h0).2, (Prod.mk.inj h1).2⟩

private theorem mass_words_two_eq (T : ℕ) (hT : 2 ≤ T) (d₀ d₁ : RO.Digest) :
    mass (V2.ZK3.uniformOfFintype (Words T))
      (fun w => w ⟨0, by omega⟩ = d₀ ∧ w ⟨1, by omega⟩ = d₁) = (1 : ℝ) / (2 : ℝ) ^ 512 := by
  unfold V2.Campaign.mass V2.ZK.yes
  rw [PMF.map_apply, tsum_fintype]
  let S : Finset (Words T) := Finset.univ.filter (fun w => w ⟨0, by omega⟩ = d₀ ∧ w ⟨1, by omega⟩ = d₁)
  have hsum : (∑ b : Words T,
      @ite ENNReal (true = @decide ((fun w : Words T => w ⟨0, by omega⟩ = d₀ ∧ w ⟨1, by omega⟩ = d₁) b)
          (Classical.propDecidable _)) (Classical.propDecidable _)
        ((V2.ZK3.uniformOfFintype (Words T)) b) 0) =
      (S.card : ENNReal) * (Fintype.card (Words T) : ENNReal)⁻¹ := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro w _
    by_cases h : w ⟨0, by omega⟩ = d₀ ∧ w ⟨1, by omega⟩ = d₁
    · simp [h, V2.ZK3.uniformOfFintype_apply]
    · simp [h]
  refine (congrArg ENNReal.toReal hsum).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hcardW : Fintype.card (Words T) = (2 ^ 256) ^ T := by
    simp [Words, V2.Sound.RO.radix]
  have hcardS : S.card = (2 ^ 256) ^ (T - 2) := by
    let e : {w : Words T // w ∈ S} ≃ Words (T - 2) :=
      { toFun := fun w i => w.val ⟨i.val + 2, by have := i.isLt; omega⟩
        invFun := fun v =>
          ⟨fun i => if h0 : i.val = 0 then d₀ else if h1 : i.val = 1 then d₁ else v ⟨i.val - 2, by have := i.isLt; omega⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        left_inv := fun w => by
          apply Subtype.ext; funext i
          have hw := (Finset.mem_filter.mp w.property).2
          by_cases h0 : i.val = 0
          · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; dsimp only; rw [hi]; simp [hw.1]
          · by_cases h1 : i.val = 1
            · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; dsimp only; rw [hi]; simp [hw.2]
            · simp only [h0, h1, ↓reduceDIte]
              exact congrArg w.val (Fin.ext (by dsimp only; omega))
        right_inv := fun v => by
          funext i; simp only [show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega, ↓reduceDIte]
          exact congrArg v (Fin.ext (by dsimp only; omega)) }
    rw [← Fintype.card_coe, Fintype.card_congr e]
    simp [Words, V2.Sound.RO.radix]
  rw [hcardS, hcardW]
  have hpow : (2 ^ 256) ^ T = (2 ^ 256) ^ (T - 2) * 2 ^ 512 := by
    rw [show (2 : ℕ) ^ 512 = (2 ^ 256) ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hT]
  rw [hpow, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  push_cast; ring

theorem mass_simWorldLaw_seen_view_le (p : PublicPin3 1 1) :
    mass (simWorldLaw v2EquivF_comp 1 1287)
      (fun sw => Live.seen (build5 p).family Withdrawal.observer sw = Withdrawal.view) ≤
      (1 : ℝ) / (2 : ℝ) ^ 512 := by
  obtain ⟨q₀, d₀, q₁, d₁, rest, hlog, hne⟩ := frozenLog_head2
  have hsub : ∀ sw : Live.Tape 1 1287,
      Live.seen (build5 p).family Withdrawal.observer sw = Withdrawal.view →
      sw.2 ⟨0, by decide⟩ = d₀ ∧ sw.2 ⟨1, by decide⟩ = d₁ := fun ⟨ω, w⟩ h =>
    seen_eq_view_implies_words (build5 p).family q₀ q₁ d₀ d₁ rest hlog hne ω w h
  have hmono : mass (simWorldLaw v2EquivF_comp 1 1287)
      (fun sw => Live.seen (build5 p).family Withdrawal.observer sw = Withdrawal.view) ≤
      mass (simWorldLaw v2EquivF_comp 1 1287)
        (fun sw => sw.2 ⟨0, by decide⟩ = d₀ ∧ sw.2 ⟨1, by decide⟩ = d₁) := by
    unfold V2.Campaign.mass V2.ZK.yes
    apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    rw [PMF.map_apply, PMF.map_apply]
    apply tsum_le_tsum; intro sw
    by_cases h : Live.seen (build5 p).family Withdrawal.observer sw = Withdrawal.view
    · have h2 := hsub sw h
      simp only [h, h2, and_self, decide_true, ↓reduceIte, le_rfl]
    · simp only [h, decide_false, Bool.true_eq_false, ↓reduceIte, zero_le]
  refine hmono.trans_eq ?_
  have hproj : (simWorldLaw v2EquivF_comp 1 1287).map Prod.snd =
      V2.ZK3.uniformOfFintype (Words (1287 + 1124 * 1)) := by
    unfold simWorldLaw
    rw [PMF.map_bind]
    ext w
    simp only [PMF.bind_apply, PMF.map_comp, Function.comp_def,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    change (PMF.map id (V2.ZK3.uniformOfFintype (Words (1287 + 1124 * 1)))) w = _
    rw [PMF.map_id]
  have heq : mass (simWorldLaw v2EquivF_comp 1 1287)
      (fun sw => sw.2 ⟨0, by decide⟩ = d₀ ∧ sw.2 ⟨1, by decide⟩ = d₁) =
      mass ((simWorldLaw v2EquivF_comp 1 1287).map Prod.snd)
        (fun w => w ⟨0, by decide⟩ = d₀ ∧ w ⟨1, by decide⟩ = d₁) := by
    unfold V2.Campaign.mass V2.ZK.yes
    rw [PMF.map_comp]; rfl
  rw [heq, hproj]
  exact mass_words_two_eq (1287 + 1124 * 1) (by decide) d₀ d₁

private theorem algorithm5_build5_ne_none_implies_view (p : PublicPin3 1 1)
    (sw : Live.Tape 1 1287) (i : Fin 1) (hne : algorithm5 build5 p sw i ≠ none) :
    Live.seen (build5 p).family Withdrawal.observer sw = Withdrawal.view := by
  by_contra hnv
  apply hne
  unfold algorithm5 Live.candidates
  have hsub : (build5 p).submit (Live.seen (build5 p).family Withdrawal.observer sw) =
      fun _ : Fin 1 => emptyOffer := by
    funext _; unfold build5; dsimp only; exact ite_eq_right hnv
  change Option.map V2.Redirect.opening
    ((V2.Campaign.runBatch (Live.sim (build5 p).family Withdrawal.observer sw).tr_pure_final
      ((build5 p).submit (Live.seen (build5 p).family Withdrawal.observer sw))).val i) = none
  rw [hsub, runBatch_emptyOffer_none]
  rfl

private theorem inv_2pow512_le_ownerBound (t : ℕ) (ht : 1 ≤ t) :
    (1 : ℝ) / (2 : ℝ) ^ 512 ≤ (ownerBound t 1 1 : ℝ) := by
  have hq : (1 : ℚ) / (2 : ℚ) ^ 512 ≤ ownerBound t 1 1 := by
    unfold ownerBound
    split_ifs with hc
    · have h1 : (0 : ℚ) ≤ (pM : ℚ) ^ 10 - t := by linarith [hc.2]
      have h2 : (0 : ℚ) ≤ (pM : ℚ) ^ 14 - t := by
        have : (pM : ℚ) ^ 10 ≤ pM ^ 14 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
        linarith [hc.2]
      have h3 : (0 : ℚ) ≤ (pM : ℚ) ^ 24 - t - 1 - 2 * 1 := by
        have : (pM : ℚ) ^ 10 * 2 ≤ pM ^ 24 := by norm_num [pM]
        have hm : ((1 : ℚ) + 2 * (1 : ℚ)) ≤ (t : ℚ) := by exact_mod_cast hc.1
        linarith [hc.2]
      have h4 : (0 : ℚ) ≤ (pM : ℚ) ^ 24 - t := by
        have : (pM : ℚ) ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
        linarith [hc.2]
      refine le_min (by norm_num) ?_
      have hterm : (1 : ℚ) / (pM : ℚ) ^ 10 ≤ (t : ℚ) * ((1 : ℚ) / ((pM : ℚ) ^ 10 - t)) := by
        have ht1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
        have hpos : (0 : ℚ) < (pM : ℚ) ^ 10 - t := by linarith [hc.2]
        have hle : (pM : ℚ) ^ 10 - t ≤ (pM : ℚ) ^ 10 := by linarith
        have hdiv : (1 : ℚ) / (pM : ℚ) ^ 10 ≤ 1 / ((pM : ℚ) ^ 10 - t) :=
          one_div_le_one_div_of_le hpos hle
        have hmul := mul_le_mul ht1 hdiv (by unfold pM; positivity) (by positivity)
        simpa only [one_mul] using hmul
      have hrest : (0 : ℚ) ≤ (t : ℚ) * ((1 + 1 : ℚ) / ((pM : ℚ) ^ 14 - t) +
          (2 * 1 : ℚ) / ((pM : ℚ) ^ 24 - t - 1 - 2 * 1) +
          (1 + 1 : ℚ) * (pM : ℚ) ^ 14 / ((pM : ℚ) ^ 24 - t)) := by
        unfold pM at h2 h3 h4 ⊢; positivity
      have h512 : (1 : ℚ) / (2 : ℚ) ^ 512 ≤ 1 / (pM : ℚ) ^ 10 := by norm_num [pM]
      simp only [Nat.cast_one]
      have hdist : (t : ℚ) * (1 / ((pM : ℚ) ^ 10 - t) + (1 + 1 : ℚ) / ((pM : ℚ) ^ 14 - t) +
          2 * 1 / ((pM : ℚ) ^ 24 - t - 1 - 2 * 1) +
          (1 + 1 : ℚ) * (pM : ℚ) ^ 14 / ((pM : ℚ) ^ 24 - t)) =
          (t : ℚ) * (1 / ((pM : ℚ) ^ 10 - t)) +
          (t : ℚ) * ((1 + 1 : ℚ) / ((pM : ℚ) ^ 14 - t) + (2 * 1 : ℚ) / ((pM : ℚ) ^ 24 - t - 1 - 2 * 1) +
            (1 + 1 : ℚ) * (pM : ℚ) ^ 14 / ((pM : ℚ) ^ 24 - t)) := by ring
      rw [hdist]
      linarith
    · norm_num
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hq

private theorem inv_2pow512_le_crBound (t : ℕ) (ht : 1 ≤ t) :
    (1 : ℝ) / (2 : ℝ) ^ 512 ≤ (crBound t : ℝ) := by
  have hq : (1 : ℚ) / (2 : ℚ) ^ 512 ≤ crBound t := by
    unfold crBound
    split_ifs with hc
    · have hpos : (0 : ℚ) < (pM : ℚ) ^ 24 - t := by
        have : (pM : ℚ) ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
        linarith [hc]
      refine le_min (by norm_num) ?_
      have hge1 : (1 : ℚ) ≤ (2 * (t.choose 2 : ℚ) + (t : ℚ)) := by
        have : 1 ≤ 2 * t.choose 2 + t := by omega
        exact_mod_cast this
      have hdiv : (1 : ℚ) / (pM : ℚ) ^ 10 ≤ (pM : ℚ) ^ 14 / ((pM : ℚ) ^ 24 - t) := by
        have hp10 : (0 : ℚ) < (pM : ℚ) ^ 10 := by unfold pM; positivity
        rw [div_le_div_iff₀ hp10 hpos]
        have hpow : (pM : ℚ) ^ 24 = (pM : ℚ) ^ 14 * (pM : ℚ) ^ 10 := by ring
        nlinarith
      have h512 : (1 : ℚ) / (2 : ℚ) ^ 512 ≤ 1 / (pM : ℚ) ^ 10 := by norm_num [pM]
      have hmul : (pM : ℚ) ^ 14 / ((pM : ℚ) ^ 24 - t) ≤
          (2 * (t.choose 2 : ℚ) + (t : ℚ)) * ((pM : ℚ) ^ 14 / ((pM : ℚ) ^ 24 - t)) := by
        have hnn : (0 : ℚ) ≤ (pM : ℚ) ^ 14 / ((pM : ℚ) ^ 24 - t) := by
          have : (0 : ℚ) ≤ (pM : ℚ) ^ 14 := by unfold pM; positivity
          exact div_nonneg this hpos.le
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hge1 hnn
      linarith
    · norm_num
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hq

/-- Realistic owner-game meter for the frozen withdrawal campaign: admits every
algorithm at positive work that outputs a non-`none` candidate only on `Withdrawal.view`
under `simWorldLaw v2EquivF_comp 1 1287`. -/
def instOwnerMeter : MeterPin3 1 1 1 (Live.Tape 1 1287) :=
  fun _ μ a cost =>
    μ = simWorldLaw v2EquivF_comp 1 1287 ∧
    (∀ p sw i, a p sw i ≠ none → Live.seen (build5 p).family Withdrawal.observer sw = Withdrawal.view) ∧
    (∀ p sw, 1 ≤ cost p sw)

/-- Realistic nullifier-CR meter for the frozen withdrawal campaign. -/
def instNfMeter : WorkMeter (Keys 1 × Live.Tape 1 1287) NullifierPair :=
  fun μ a cost =>
    (∃ kl : PMF (Keys 1), μ = Live.simTapeJoint kl 1 1287) ∧
    (∀ x sw pr, a (x, sw) = some pr → pr.valid →
      Live.seen (build5 (publishPin3 withdrawalSchedule x)).family Withdrawal.observer sw = Withdrawal.view) ∧
    (∀ ω, 1 ≤ cost ω)

/-- Realistic Faerie-salt-CR meter for the frozen withdrawal campaign. -/
def instSaltMeter : WorkMeter (Keys 1 × Live.Tape 1 1287) SaltCollisionPair :=
  fun _ a cost =>
    (∀ ω pr, a ω = some pr → ¬ pr.valid v2FaerieSaltSpec) ∧
    (∀ ω, 1 ≤ cost ω)

theorem inst_workAccounting5 :
    WorkAccounting5 withdrawalSchedule build5 (derivedLedgerOfTape5 setting5) setting5.dupClaim
      instOwnerMeter instNfMeter instSaltMeter 1 where
  ownerAccounted :=
    ⟨rfl, algorithm5_build5_ne_none_implies_view, fun _ _ => Nat.le_add_right 1 _⟩
  nfAccounted kl := by
    have h1 : 1 ≤ work 1 1287 1 1 := by unfold V2.Campaign.work; decide
    refine ⟨fun _ => work 1 1287 1 1, ⟨⟨kl, rfl⟩, ?_, fun _ => h1⟩, fun _ => le_rfl⟩
    intro x sw pr hpr _
    by_contra hnv
    have hnone : algorithm5 build5 (publishPin3 withdrawalSchedule x) sw 0 = none := by
      by_contra hne
      exact hnv (algorithm5_build5_ne_none_implies_view _ sw 0 hne)
    simp [nfReduction5, List.finRange_succ, hnone, setting5] at hpr
  saltAccounted _ := by
    have h1 : 1 ≤ work 1 1287 1 1 := by unfold V2.Campaign.work; decide
    refine ⟨fun _ => work 1 1287 1 1, ⟨?_, fun _ => h1⟩, fun _ => le_rfl⟩
    intro ⟨x, sw⟩ pr hpr
    simp [saltReduction5, setting5] at hpr

theorem inst_cryptoAssumptions5 :
    CryptoAssumptions5 v2FaerieSaltSpec instOwnerMeter instNfMeter instSaltMeter where
  ownerNfPrePin3 d μ a t hmet := by
    obtain ⟨cost, ⟨rfl, hview, hpos⟩, hle⟩ := hmet
    obtain ⟨sw0, _⟩ := PMF.support_nonempty (simWorldLaw v2EquivF_comp 1 1287)
    have ht1 : 1 ≤ t := (hpos (publishPin3 d (fun _ _ => 0)) sw0).trans (hle _ _)
    have hper : ∀ x : Keys 1,
        mass (simWorldLaw v2EquivF_comp 1 1287) (fun sw => guessed x (a (publishPin3 d x) sw)) ≤
          (1 : ℝ) / (2 : ℝ) ^ 512 := fun x => by
      refine le_trans ?_ (mass_simWorldLaw_seen_view_le (publishPin3 d x))
      unfold V2.Campaign.mass V2.ZK.yes
      apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      rw [PMF.map_apply, PMF.map_apply]
      apply tsum_le_tsum; intro sw
      by_cases hg : guessed x (a (publishPin3 d x) sw)
      · rcases hg with ⟨i, y, hy, hkey⟩
        have hv : Live.seen (build5 (publishPin3 d x)).family Withdrawal.observer sw = Withdrawal.view :=
          hview (publishPin3 d x) sw i (by rw [hy]; simp)
        have hg' : guessed x (a (publishPin3 d x) sw) := ⟨i, y, hy, hkey⟩
        simp only [hg', hv, decide_true, ↓reduceIte, le_rfl]
      · simp only [hg, decide_false, Bool.true_eq_false, ↓reduceIte, zero_le]
    exact ((V2.Redirect2.avg_mono hper).trans_eq (V2.Redirect2.avg_const _)).trans
      (inv_2pow512_le_ownerBound t ht1)
  nullifierCR μ a t hmet := by
    obtain ⟨cost, ⟨⟨kl, rfl⟩, hview, hpos⟩, hle⟩ := hmet
    obtain ⟨sw0, _⟩ := PMF.support_nonempty (simWorldLaw v2EquivF_comp 1 1287)
    have ht1 : 1 ≤ t := (hpos ((fun _ _ => 0), sw0)).trans (hle _)
    have hmass : mass (Live.simTapeJoint kl 1 1287) (fun ω => ∃ pr, a ω = some pr ∧ pr.valid) ≤
        (1 : ℝ) / (2 : ℝ) ^ 512 := by
      have hstep : mass (Live.simTapeJoint kl 1 1287) (fun ω => ∃ pr, a ω = some pr ∧ pr.valid) ≤
          mass (Live.simTapeJoint kl 1 1287)
            (fun ω => Live.seen (build5 (publishPin3 withdrawalSchedule ω.1)).family Withdrawal.observer ω.2 = Withdrawal.view) := by
        unfold V2.Campaign.mass V2.ZK.yes
        apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        rw [PMF.map_apply, PMF.map_apply]
        apply tsum_le_tsum; intro ⟨x, sw⟩
        by_cases h : ∃ pr, a (x, sw) = some pr ∧ pr.valid
        · rcases h with ⟨pr, h1, h2⟩
          have hv := hview x sw pr h1 h2
          have h' : ∃ pr, a (x, sw) = some pr ∧ pr.valid := ⟨pr, h1, h2⟩
          simp only [h', hv, decide_true, ↓reduceIte, le_rfl]
        · simp only [h, decide_false, Bool.true_eq_false, ↓reduceIte, zero_le]
      refine hstep.trans ?_
      unfold Live.simTapeJoint V2.Campaign.mass V2.ZK.yes
      rw [PMF.map_bind, PMF.bind_apply]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal (by positivity))
      refine (tsum_le_tsum (fun x : Keys 1 => ?_)).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe kl, one_mul])
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.map_comp]
      have hm := mass_simWorldLaw_seen_view_le (publishPin3 withdrawalSchedule x)
      unfold V2.Campaign.mass V2.ZK.yes at hm
      have hle := ENNReal.ofReal_le_ofReal hm
      rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at hle
      exact hle
    exact hmass.trans (inv_2pow512_le_crBound t ht1)
  faerieSaltCR μ a t hmet := by
    obtain ⟨_, ⟨hinv, _⟩, _⟩ := hmet
    have hf : (fun ω => ∃ pr, a ω = some pr ∧ pr.valid v2FaerieSaltSpec) = fun _ => False := by
      funext ω; apply propext; exact ⟨fun ⟨pr, h1, h2⟩ => hinv ω pr h1 h2, False.elim⟩
    rw [hf]
    have h0 : mass μ (fun _ => False) = 0 := by unfold V2.Campaign.mass V2.ZK.yes; simp
    rw [h0]
    exact_mod_cast saltCRBound_nonneg t

/-! ## 5. Zero-Uninstantiated-Hypothesis Non-Vacuity & Exact Numerical Bounds -/

theorem nonvacuous_secure_running :
    let μ_run := runningCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule)
      build5 setting5.honestData runningPremises5.seedLaw
    let μ_sim := simCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule) build5
    let μ_sim_noAbort := simCampaign5NoAbort keyLaw5 withdrawalSchedule build5
    let q := sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule)
    let t := work 1 1287 1 1
    (V2.Campaign.mass μ_run (badSoundEvent5 setting5) ≤ min 1 (Live.overhead 1 1287) ∧
      V2.Campaign.mass μ_run (fun p => badSoundEvent5 setting5 p ∨ isAbort p) ≤ min 1 (Live.overhead 1 1287 + q)) ∧
    (V2.Campaign.mass μ_run (badRedirectEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ)) ∧
      V2.Campaign.mass μ_run (fun p => badRedirectEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ) + q)) ∧
    (Close μ_run μ_sim (pin3PrivacyBound 1 1287 0 0) ∧
      Close μ_run μ_sim_noAbort (pin3PrivacyBound 1 1287 0 0 + q)) ∧
    (V2.Campaign.mass μ_run (badDupNoteEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ)) ∧
      V2.Campaign.mass μ_run (fun p => badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ) + q)) ∧
    (V2.Campaign.mass μ_run (fun p => badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p) ≤
        min 1 (Live.modelBound 1 1287 1 1 1 1) ∧
      V2.Campaign.mass μ_run (fun p =>
          badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.modelBound 1 1287 1 1 1 1 + q) ∧
      V2.Campaign.mass μ_run isAbort = q) :=
  V2Model.Model5.secure setting5 inst_workAccounting5 keyLaw5 runningPremises5 inst_cryptoAssumptions5

theorem nonvacuous_secure_source :
    let μ_src := sourceCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule)
      build5 setting5.honestData sourcePremises5.srcLaw sourcePremises5.actual
    let μ_sim := simCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule) build5
    let μ_sim_noAbort := simCampaign5NoAbort keyLaw5 withdrawalSchedule build5
    let q := sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule)
    let t := work 1 1287 1 1
    (V2.Campaign.mass μ_src (badSoundEvent5 setting5) ≤ min 1 (Live.overhead 1 1287) ∧
      V2.Campaign.mass μ_src (fun p => badSoundEvent5 setting5 p ∨ isAbort p) ≤ min 1 (Live.overhead 1 1287 + q)) ∧
    (V2.Campaign.mass μ_src (badRedirectEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ)) ∧
      V2.Campaign.mass μ_src (fun p => badRedirectEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ) + q)) ∧
    (Close μ_src μ_sim (pin3PrivacyBound 1 1287 0 0) ∧
      Close μ_src μ_sim_noAbort (pin3PrivacyBound 1 1287 0 0 + q)) ∧
    (V2.Campaign.mass μ_src (badDupNoteEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ)) ∧
      V2.Campaign.mass μ_src (fun p => badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ) + q)) ∧
    (V2.Campaign.mass μ_src (fun p => badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p) ≤
        min 1 (Live.modelBound 1 1287 1 1 1 1) ∧
      V2.Campaign.mass μ_src (fun p =>
          badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.modelBound 1 1287 1 1 1 1 + q) ∧
      V2.Campaign.mass μ_src isAbort = q) :=
  V2Model.Model5.secure_source setting5 inst_workAccounting5 keyLaw5 sourcePremises5 inst_cryptoAssumptions5

theorem nonvacuous_secure_translated :
    let μ_src := sourceCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule)
      build5 setting5.honestData sourcePremises5.srcLaw sourcePremises5.actual
    let μ_sim := simCampaign5 keyLaw5 withdrawalSchedule (sentinelGood withdrawalSchedule) build5
    let μ_sim_noAbort := simCampaign5NoAbort keyLaw5 withdrawalSchedule build5
    let q := sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule)
    let t := work 1 1287 1 1
    (V2.Campaign.mass μ_src (badSoundEvent5 setting5) ≤ min 1 (Live.overhead 1 1287) ∧
      V2.Campaign.mass μ_src (fun p => badSoundEvent5 setting5 p ∨ isAbort p) ≤ min 1 (Live.overhead 1 1287 + q)) ∧
    (V2.Campaign.mass μ_src (badRedirectEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ)) ∧
      V2.Campaign.mass μ_src (fun p => badRedirectEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (ownerBound t 1 1 : ℝ) + (crBound t : ℝ) + q)) ∧
    (Close μ_src μ_sim (pin3PrivacyBound 1 1287 0 0) ∧
      Close μ_src μ_sim_noAbort (pin3PrivacyBound 1 1287 0 0 + q)) ∧
    (V2.Campaign.mass μ_src (badDupNoteEvent5 setting5) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ)) ∧
      V2.Campaign.mass μ_src (fun p => badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.overhead 1 1287 + (crBound t : ℝ) + (saltCRBound t : ℝ) + q)) ∧
    (V2.Campaign.mass μ_src (fun p => badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p) ≤
        min 1 (Live.modelBound 1 1287 1 1 1 1) ∧
      V2.Campaign.mass μ_src (fun p =>
          badSoundEvent5 setting5 p ∨ badRedirectEvent5 setting5 p ∨ badDupNoteEvent5 setting5 p ∨ isAbort p) ≤
        min 1 (Live.modelBound 1 1287 1 1 1 1 + q) ∧
      V2.Campaign.mass μ_src isAbort = q) :=
  V2Model.Model5.secure_translated setting5 inst_workAccounting5 keyLaw5 keyLaw5_uniform
    sourcePremises5.srcLaw sourcePremises5.srcEntropy sourcePremises5.actual
    sourcePremises5.refines faerieInputs5 faerieMasked5 inst_cryptoAssumptions5

/-- Unconditional upper bound on `sentinelAbortMass` for the frozen withdrawal schedule:
since `Withdrawal.testKeys` satisfies `sentinelGood withdrawalSchedule`, the abort mass is
strictly less than `1` (`≤ 1 - 1 / p^10`). -/
theorem sentinelAbortMass_lt_one :
    0 ≤ sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule) ∧
    sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule) ≤
      1 - (1 : ℝ) / (Fintype.card (Keys 1) : ℝ) ∧
    sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule) < 1 := by
  have hnn := sentinelAbortMass_nonneg keyLaw5 (sentinelGood withdrawalSchedule)
  have hle : sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule) ≤
      1 - (1 : ℝ) / (Fintype.card (Keys 1) : ℝ) := by
    unfold sentinelAbortMass keyLaw5 V2.Campaign.mass V2.ZK.yes
    rw [PMF.map_apply]
    have hsplit := tsum_eq_add_tsum_ite (f := fun x : Keys 1 => V2.ZK.uniformOfFintype (Keys 1) x) Withdrawal.testKeys
    rw [PMF.tsum_coe] at hsplit
    let f : Keys 1 → ENNReal := fun a =>
      @ite ENNReal (true = @decide ((fun x => ¬ sentinelGood withdrawalSchedule x) a) (Classical.propDecidable _))
        (Classical.propDecidable _) (V2.ZK.uniformOfFintype (Keys 1) a) 0
    have hpt : ∀ x : Keys 1, f x ≤ @ite ENNReal (x = Withdrawal.testKeys) (Classical.propDecidable _)
        0 (V2.ZK.uniformOfFintype (Keys 1) x) := fun x => by
      dsimp only [f]
      by_cases hx : x = Withdrawal.testKeys
      · subst hx; simp [sentinelGood_testKeys]
      · simp only [hx, ↓reduceIte]; split_ifs <;> simp
    have hleE : (∑' x : Keys 1, f x) + V2.ZK.uniformOfFintype (Keys 1) Withdrawal.testKeys ≤ 1 := by
      have h1 := tsum_le_tsum hpt
      calc (∑' x : Keys 1, f x) + V2.ZK.uniformOfFintype (Keys 1) Withdrawal.testKeys
        _ ≤ (∑' x : Keys 1, @ite ENNReal (x = Withdrawal.testKeys) (Classical.propDecidable _)
              0 (V2.ZK.uniformOfFintype (Keys 1) x)) +
            V2.ZK.uniformOfFintype (Keys 1) Withdrawal.testKeys := add_le_add h1 le_rfl
        _ = 1 := by rw [add_comm]; exact hsplit.symm
    have hleR := ENNReal.toReal_mono ENNReal.one_ne_top hleE
    have hne1 : (∑' x : Keys 1, f x) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hleE)
    rw [ENNReal.toReal_add hne1 (PMF.apply_ne_top _ _), ENNReal.toReal_one] at hleR
    have hval : (V2.ZK.uniformOfFintype (Keys 1) Withdrawal.testKeys).toReal =
        (1 : ℝ) / (Fintype.card (Keys 1) : ℝ) := by
      rw [V2.ZK.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    change (∑' x : Keys 1, f x).toReal ≤ 1 - (1 : ℝ) / (Fintype.card (Keys 1) : ℝ)
    linarith
  have hpos : (0 : ℝ) < (1 : ℝ) / (Fintype.card (Keys 1) : ℝ) := by positivity
  exact ⟨hnn, hle, by linarith⟩

/-- Exact concrete numerical bounds for the real `n = 1, Q = 1287, k = 1, h = 1, m = 1, U = 1`
frozen withdrawal instance: `work = 99,028,673,188`, `pin3PrivacyBound < 2^-130`, and
`1588 / 2^133 < Live.modelBound 1 1287 1 1 1 1 < 1597 / 2^133` (`≈ 2^-122.366`). -/
theorem withdrawal_instance_bounds :
    V2.Campaign.work 1 1287 1 1 = 99028673188 ∧
    pin3PrivacyBound 1 1287 0 0 < (1 : ℝ) / 2 ^ 130 ∧
    (1588 : ℝ) / 2 ^ 133 < Live.modelBound 1 1287 1 1 1 1 ∧
    Live.modelBound 1 1287 1 1 1 1 < (1597 : ℝ) / 2 ^ 133 := by
  have hwork : V2.Campaign.work 1 1287 1 1 = 99028673188 := by unfold V2.Campaign.work; decide
  have hpriv_nn : 0 ≤ pin3PrivacyBound 1 1287 0 0 := by
    rw [Live.pin3PrivacyBound_eq]
    refine le_trans ?_ (Joint.campaignBound_mono (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl)
    simp [Joint.campaignBound, Joint.badBound]
  have hpriv_ub : pin3PrivacyBound 1 1287 0 0 < (1 : ℝ) / 2 ^ 130 := by
    rw [Live.pin3PrivacyBound_eq]
    have hmono := Joint.campaignBound_mono (n₁ := 1) (n₂ := 2 ^ 20) (q₁ := 1287) (q₂ := 2 ^ 96)
      (k₁ := 0) (k₂ := 2 ^ 20) (p₁ := 0) (p₂ := 2 ^ 20)
      (by decide) (by decide) (Nat.zero_le _) (Nat.zero_le _)
    have h130 := hmono.trans_lt owner_campaignBound_bits.2
    simpa [dy] using h130
  have hread_lo : (659 / 1000 : ℝ) / 2 ^ 133 ≤ ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) := by
    have one : (1 : ℚ) ≤ V2.Sound.RO.factor := le_max_of_le_left (le_max_left _ _)
    have pos : (0 : ℚ) < V2.Sound.readLimit := by unfold V2.Sound.readLimit V2.Sound.unit133; positivity
    have h := le_trans (by norm_num [V2.Sound.readLimit, V2.Sound.unit133] :
      (659 / 1000 : ℚ) / 2 ^ 133 ≤ 1 * V2.Sound.readLimit) (mul_le_mul_of_nonneg_right one pos.le)
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h
  have hread_hi : ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) < (6590001 / 10000000 : ℝ) / 2 ^ 133 := by
    have up : V2.Sound.RO.factor < 1 + 1 / (2 : ℚ) ^ 95 := by linarith only [V2.Sound.RO.factor_small]
    have pos : (0 : ℚ) < V2.Sound.readLimit := by unfold V2.Sound.readLimit V2.Sound.unit133; positivity
    have h := (mul_lt_mul_of_pos_right up pos).trans_le
      (by norm_num [V2.Sound.readLimit, V2.Sound.unit133] :
        (1 + 1 / (2 : ℚ) ^ 95) * V2.Sound.readLimit ≤ (6590001 / 10000000 : ℚ) / 2 ^ 133)
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
  have hown_nn : (0 : ℝ) ≤ (ownerBound 99028673188 1 1 : ℝ) := by
    have hq : (0 : ℚ) ≤ ownerBound 99028673188 1 1 := by norm_num [ownerBound, pM]
    exact_mod_cast hq
  have hown_hi : (ownerBound 99028673188 1 1 : ℝ) < (1 : ℝ) / 2 ^ 200 := by
    have hq : ownerBound 99028673188 1 1 < (1 : ℚ) / 2 ^ 200 := by norm_num [ownerBound, pM]
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hq
  have hcr_nn : (0 : ℝ) ≤ (crBound 99028673188 : ℝ) := by
    have hq : (0 : ℚ) ≤ crBound 99028673188 := by norm_num [crBound, pM, Nat.choose_two_right]
    exact_mod_cast hq
  have hcr_hi : (crBound 99028673188 : ℝ) < (1 : ℝ) / 2 ^ 200 := by
    have hq : crBound 99028673188 < (1 : ℚ) / 2 ^ 200 := by norm_num [crBound, pM, Nat.choose_two_right]
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hq
  have hsalt_nn : (0 : ℝ) ≤ (saltCRBound 99028673188 : ℝ) := by
    exact_mod_cast saltCRBound_nonneg 99028673188
  have hsalt_hi : (saltCRBound 99028673188 : ℝ) < (1 : ℝ) / 2 ^ 200 := by
    have hq : saltCRBound 99028673188 < (1 : ℚ) / 2 ^ 200 := by norm_num [saltCRBound, pM, Nat.choose_two_right]
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hq
  have hJ_nn : (0 : ℝ) ≤ ((V2.Sound.J (1287 + 1124 * 1) : ℚ) : ℝ) := by
    have hq : (0 : ℚ) ≤ V2.Sound.J (1287 + 1124 * 1) := by unfold V2.Sound.J; positivity
    exact_mod_cast hq
  have hJ_hi : ((V2.Sound.J (1287 + 1124 * 1) : ℚ) : ℝ) < (1 : ℝ) / 2 ^ 200 := by
    have hq : V2.Sound.J (1287 + 1124 * 1) < (1 : ℚ) / 2 ^ 200 := by
      norm_num [V2.Sound.J, Nat.choose_two_right]
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hq
  refine ⟨hwork, hpriv_ub, ?_, ?_⟩
  · unfold Live.modelBound Live.overhead V2.Campaign.oracleCost
    rw [hwork, ← Live.pin3PrivacyBound_eq]
    have hlow := mul_le_mul_of_nonneg_left hread_lo (by norm_num : (0 : ℝ) ≤ ((1287 + 1124 * 1 : ℕ) : ℝ))
    have h0 : (0 : ℝ) ≤ 1369 * (1 : ℝ) * ((1287 : ℝ) + 1124 * (1 : ℝ)) / (V2.Sound.RO.radix : ℝ) := by positivity
    have hnum : (1588 : ℝ) / 2 ^ 133 < ((1287 + 1124 * 1 : ℕ) : ℝ) * ((659 / 1000 : ℝ) / 2 ^ 133) := by norm_num
    linarith
  · unfold Live.modelBound Live.overhead V2.Campaign.oracleCost
    rw [hwork, ← Live.pin3PrivacyBound_eq]
    have hhigh := mul_lt_mul_of_pos_left hread_hi (by norm_num : (0 : ℝ) < ((1287 + 1124 * 1 : ℕ) : ℝ))
    have hc : 1369 * (1 : ℝ) * ((1287 : ℝ) + 1124 * (1 : ℝ)) / (V2.Sound.RO.radix : ℝ) < (1 : ℝ) / 2 ^ 200 := by
      norm_num [V2.Sound.RO.radix]
    have hsum : (1 : ℝ) / 2 ^ 130 + (1 : ℝ) / 2 ^ 200 +
        ((1287 + 1124 * 1 : ℕ) : ℝ) * ((6590001 / 10000000 : ℝ) / 2 ^ 133) +
        (1 : ℝ) / 2 ^ 200 + (1 : ℝ) / 2 ^ 200 + (1 : ℝ) / 2 ^ 200 + (1 : ℝ) / 2 ^ 200 <
        (1597 : ℝ) / 2 ^ 133 := by norm_num
    linarith

#print axioms setting5_acceptedSpends_nonempty
#print axioms setting5_at_testKeys_family
#print axioms withdrawal_secure_parametric
#print axioms withdrawal_secure_translated_parametric
#print axioms nonvacuous_secure_running
#print axioms nonvacuous_secure_source
#print axioms nonvacuous_secure_translated
#print axioms sentinelAbortMass_lt_one
#print axioms withdrawal_instance_bounds
end V2Model.Model5.Instance
