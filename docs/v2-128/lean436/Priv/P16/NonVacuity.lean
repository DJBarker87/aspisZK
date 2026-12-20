import Priv.P16.Numerics
import Priv.P15.NonVacuity

noncomputable section
namespace V2.SimSound.NonVacuity
open PMF V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.P15 V2.Referee.Sound
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

/-! ### Concrete V2 soundness infrastructure (`Packing`, `Layout` + `Run.Paths`, `Scan`) -/

def p16DecodeF : Fin orderF ≃ F :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, orderF])

def p16Packing (e : Fin orderF ≃ F) :
    Packing (v2 e) (Game probeGeometry Record.excluded) :=
  Classical.choice (RO.encodable e probeGeometry)

private theorem p16PathLength (i n : ℕ) : (Run.path i n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Run.path, ih]

private theorem p16PathInj (n : ℕ) :
    ∀ a b, a < 2 ^ n → b < 2 ^ n → Run.path a n = Run.path b n → a = b := by
  induction n with
  | zero => intro a b ha hb _; omega
  | succ n ih =>
    intro a b ha hb h
    simp only [Run.path, List.cons.injEq, decide_eq_decide] at h
    have hlow : a % 2 ^ n = b % 2 ^ n := by
      apply ih (a % 2 ^ n) (b % 2 ^ n) (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      have modPath (x m : ℕ) : ∀ k ≤ m, Run.path (x % 2 ^ m) k = Run.path x k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [Run.path, List.cons.injEq, ihk (by omega), and_true]
          have hbit : x % 2 ^ m / 2 ^ k % 2 = x / 2 ^ k % 2 := by
            have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ m)]
            have hdiv2 : 2 ∣ 2 ^ (m - k) := dvd_pow_self 2 (by omega)
            rw [hpow, Nat.mod_mul_right_div_self]
            exact Nat.mod_mod_of_dvd _ hdiv2
          simp [hbit]
      rw [modPath a n n le_rfl, modPath b n n le_rfl]
      exact h.2
    have hhi : a / 2 ^ n = b / 2 ^ n := by
      have ha' : a / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using ha
      have hb' : b / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using hb
      have ha_mod : a / 2 ^ n % 2 = a / 2 ^ n := Nat.mod_eq_of_lt ha'
      have hb_mod : b / 2 ^ n % 2 = b / 2 ^ n := Nat.mod_eq_of_lt hb'
      have hiff := h.1
      rw [ha_mod, hb_mod] at hiff
      omega
    have hda := Nat.div_add_mod a (2 ^ n)
    have hdb := Nat.div_add_mod b (2 ^ n)
    rw [hhi, hlow] at hda
    exact hda.symm.trans hdb

def p16Layout : Layout M F G Bytes where
  zero := []
  c1 _ _ := (fun _ => 0, 0)
  c2 _ _ _ := 0
  fold _ _ := 0
  path i := Run.path (Exchange.line i).val 21
  height i := p16PathLength _ 21
  distinct i j h := by
    have heq : (Exchange.line i).val = (Exchange.line j).val :=
      p16PathInj 21 _ _ (Exchange.line i).isLt (Exchange.line j).isLt h
    exact Exchange.line.injective (Fin.ext heq)
  foldedPath i := Run.path i.val 21
  foldedHeight i := p16PathLength _ 21
  foldedDistinct i j h := Fin.ext (p16PathInj 21 _ _ (by omega) (by omega) h)

theorem p16Layout_paths : Run.Paths p16Layout :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def p16Scan : IOP.Scan where
  order := Finset.univ.toList
  distinct := Finset.nodup_toList _
  all := Finset.toList_toFinset _

/-! ### Concrete redirected withdrawal statements derived from P15's real withdrawal `wPublic` -/

def wAddrTwo : Payment.Address := fun _ => ⟨2, by decide⟩

theorem wAddrTwo_ne_wAddrOne : wAddrTwo ≠ wAddrOne := by
  intro h
  have h0 : (wAddrTwo 0).val = (wAddrOne 0).val := congrArg Fin.val (congrFun h 0)
  exact (by decide : (2 : ℕ) ≠ 1) h0

def wRedirectDest : Payment.Public := { wData with destination := wAddrTwo }
def wRedirectPayout : Payment.Public := { wData with payout := wAddrTwo }
def wRedirectAmount : Payment.Public := { wData with amount := 200 }
def wRedirectFee : Payment.Public := { wData with fee := 38 }
def wRedirectNullifier : Payment.Public := { wData with nullifier := fun k => wData.nullifier k + 1 }
def wRedirectAsset : Payment.Public := { wData with asset := 2 }
def wRedirectDelivery : Envelope := { wPublic.envelope with delivery := wAddrTwo }

private theorem add_one_ne_self (x : M) : x + 1 ≠ x := fun h =>
  one_ne_zero (add_left_cancel (a := x) (h.trans (add_zero x).symm))

theorem wRedirect_publicBytes_ne :
    publicBytes wRedirectDest wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wRedirectPayout wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wRedirectAmount wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wRedirectFee wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wRedirectNullifier wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wRedirectAsset wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wData wRedirectDelivery ≠ publicBytes wData wPublic.envelope := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact publicBytes_ne_of_destination_ne rfl wAddrTwo_ne_wAddrOne
  · exact publicBytes_ne_of_payout_ne wAddrTwo_ne_wAddrOne
  · exact publicBytes_ne_of_amount_ne rfl (by decide)
  · exact publicBytes_ne_of_fee_ne (by decide)
  · refine publicBytes_ne_of_nullifier_ne fun h => add_one_ne_self (wData.nullifier 0) (congrFun h 0)
  · exact publicBytes_ne_of_asset_ne (by decide)
  · exact publicBytes_ne_of_delivery_ne wAddrTwo_ne_wAddrOne

/-- Witness-free redirected withdrawal predicate: statements with `transfer = false`
admitting no valid `Payment.relation` witness under `probeGeometry`. -/
def witnessFreePred (p' : Payment.Public) (_ : Envelope) : Prop :=
  ¬ ∃ y, Valid (Payment.relation p'.toStatement probeGeometry) y

/-! ### Non-vacuous instantiations of EVERY headline `P16` theorem on P15's real withdrawal -/

/-- Non-vacuous instantiation of `simSoundExtractable` on P15's real masked withdrawal
at `onePaymentClient` (`n = 1, r = 1, q = 1, k = p = 0`), for an arbitrary statement predicate. -/
theorem nonvacuous_simSoundExtractable_one (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record onePaymentClient [] [])).map
        (fun x => decide (freshForged wFamily e probeGeometry (p16Packing e) p16Layout Pred 1 (projectView x)))) ≤
      yes ((simWorldLaw e 1 1).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) p16Layout p16Scan Pred onePaymentClient sw))) +
      simSoundBound 1 1 1 0 0 :=
  simSoundExtractable e wFamily (wWitness e) wActOf onePaymentClient 1 0 0 (by omega)
    (wRealWitnesses e) probeGeometry (p16Packing e) p16Layout p16Layout_paths probeCodes bch p16Scan Pred

/-- Non-vacuous instantiation of `simSoundExtractable_owner` at the full V2 owner campaign
budget (`n = 2^20`, `q = 2^96`, `k = p = 2^20`), yielding raw bound `< (6591/10000) * 2^-37`
(`> 133.60` work-normalised bits). -/
theorem nonvacuous_simSoundExtractable_owner (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (freshForged wFamily e probeGeometry (p16Packing e) p16Layout Pred 0 (projectView x)))) ≤
      yes ((simWorldLaw e (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) p16Layout p16Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      (6591 / 10000 : ℝ) * dy 37 :=
  simSoundExtractable_owner e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20))
    le_rfl (Nat.zero_le _) (wRealWitnesses e) probeGeometry (p16Packing e) p16Layout p16Layout_paths
    probeCodes bch p16Scan Pred

/-- Non-vacuous instantiation of `simSoundUnforgeable_owner` on P15's real withdrawal witness
at `n = 2^20, q = 2^96, k = p = 2^20`: any adaptive adversary produces an accepting proof for a
fresh witness-free statement with probability at most `(6591/10000) * 2^-37`. -/
theorem nonvacuous_simSoundUnforgeable_owner (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) :
    yes ((Wire.real e wFamily (wWitness e) (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (freshForged wFamily e probeGeometry (p16Packing e) p16Layout witnessFreePred 0 (projectView x)))) ≤
      (6591 / 10000 : ℝ) * dy 37 :=
  simSoundUnforgeable_owner e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20))
    le_rfl (Nat.zero_le _) (wRealWitnesses e) probeGeometry (p16Packing e) p16Layout p16Layout_paths
    probeCodes bch p16Scan witnessFreePred (fun _ _ h => h)

/-- Non-vacuous instantiation of `redirect_destination` on P15's real withdrawal at `n = 2^20`. -/
theorem nonvacuous_redirect_destination (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ p'.transfer = false ∧
          (∀ i ∈ (projectView x).2, p'.destination ≠ (wFamily i).data.destination) ∧
          acceptsOnTrace e probeGeometry (p16Packing e) p16Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw e (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) p16Layout p16Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_destination e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) (wRealWitnesses e)
    probeGeometry (p16Packing e) p16Layout p16Layout_paths probeCodes bch p16Scan Pred

/-- Non-vacuous instantiation of `redirect_delivery` on P15's real withdrawal at `n = 2^20`. -/
theorem nonvacuous_redirect_delivery (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, env'.delivery ≠ (wFamily i).envelope.delivery) ∧
          acceptsOnTrace e probeGeometry (p16Packing e) p16Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw e (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) p16Layout p16Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_delivery e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) (wRealWitnesses e)
    probeGeometry (p16Packing e) p16Layout p16Layout_paths probeCodes bch p16Scan Pred

/-- Non-vacuous instantiation of `redirect_amount` on P15's real withdrawal at `n = 2^20`. -/
theorem nonvacuous_redirect_amount (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ p'.transfer = false ∧
          (∀ i ∈ (projectView x).2, p'.amount ≠ (wFamily i).data.amount) ∧
          acceptsOnTrace e probeGeometry (p16Packing e) p16Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw e (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) p16Layout p16Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_amount e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) (wRealWitnesses e)
    probeGeometry (p16Packing e) p16Layout p16Layout_paths probeCodes bch p16Scan Pred

/-- Non-vacuous instantiation of `redirect_fee` on P15's real withdrawal at `n = 2^20`. -/
theorem nonvacuous_redirect_fee (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.fee ≠ (wFamily i).data.fee) ∧
          acceptsOnTrace e probeGeometry (p16Packing e) p16Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw e (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) p16Layout p16Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_fee e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) (wRealWitnesses e)
    probeGeometry (p16Packing e) p16Layout p16Layout_paths probeCodes bch p16Scan Pred

/-- Non-vacuous instantiation of `redirect_nullifier` on P15's real withdrawal at `n = 2^20`. -/
theorem nonvacuous_redirect_nullifier (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.nullifier ≠ (wFamily i).data.nullifier) ∧
          acceptsOnTrace e probeGeometry (p16Packing e) p16Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw e (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) p16Layout p16Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_nullifier e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) (wRealWitnesses e)
    probeGeometry (p16Packing e) p16Layout p16Layout_paths probeCodes bch p16Scan Pred

/-- Non-vacuous instantiation of `redirect_payout` on P15's real withdrawal at `n = 2^20`. -/
theorem nonvacuous_redirect_payout (e : Fin orderF ≃ F)
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real e wFamily (wWitness e) (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.payout ≠ (wFamily i).data.payout) ∧
          acceptsOnTrace e probeGeometry (p16Packing e) p16Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw e (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily e probeGeometry (p16Packing e) p16Layout p16Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_payout e wFamily (wWitness e) wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) (wRealWitnesses e)
    probeGeometry (p16Packing e) p16Layout p16Layout_paths probeCodes bch p16Scan Pred

/-- Summary satisfiability witness for `P16`: all non-BCH premises of `simSoundExtractable`,
`simSoundUnforgeable`, and the redirect-resistance theorems are jointly satisfied on P15's real
masked withdrawal witness (`wData`, `wPublic`, `wFamily`, `wWitness`, `wActOf`, `probeGeometry`,
`probeCodes`, `p16Packing`, `p16Layout`, `p16Scan`), all 7 concrete field-redirected statements
separate from `wPublic` in `publicBytes`, and the concrete owner-budget numerical bound satisfies
`simSoundBound < (6591/10000) * 2^-37` (`> 133.60` work-normalised bits). -/
theorem nonvacuous_p16_summary :
    Payment.validPublic wData ∧
    Codes probeGeometry ∧
    RealWitnesses p16DecodeF wFamily (wWitness p16DecodeF) wActOf ∧
    Run.Paths p16Layout ∧
    publicBytes wRedirectDest wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wRedirectAmount wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wRedirectFee wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wRedirectNullifier wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
    publicBytes wData wRedirectDelivery ≠ publicBytes wData wPublic.envelope ∧
    simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) < (6591 / 10000 : ℝ) * dy 37 ∧
    (simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ)) ^ 5 < dy 668 :=
  ⟨wData_validPublic, probeCodes, wRealWitnesses p16DecodeF, p16Layout_paths,
   wRedirect_publicBytes_ne.1, wRedirect_publicBytes_ne.2.2.1, wRedirect_publicBytes_ne.2.2.2.1,
   wRedirect_publicBytes_ne.2.2.2.2.1, wRedirect_publicBytes_ne.2.2.2.2.2.2,
   owner_simSoundBound_lt, owner_simSoundBound_work_normalised.2.1⟩

#print axioms p16Layout_paths
#print axioms wRedirect_publicBytes_ne
#print axioms nonvacuous_simSoundExtractable_one
#print axioms nonvacuous_simSoundExtractable_owner
#print axioms nonvacuous_simSoundUnforgeable_owner
#print axioms nonvacuous_redirect_destination
#print axioms nonvacuous_redirect_delivery
#print axioms nonvacuous_redirect_amount
#print axioms nonvacuous_redirect_fee
#print axioms nonvacuous_redirect_nullifier
#print axioms nonvacuous_redirect_payout
#print axioms nonvacuous_p16_summary
end V2.SimSound.NonVacuity
