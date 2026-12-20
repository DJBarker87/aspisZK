import Checks

noncomputable section
namespace V2.Redirect
open V2.Campaign V2.SimSound V2.Cost2 V2.Sound.Geom
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local notation "E" => v2EquivF_comp

variable {I V : Type} {n Q k : ℕ} (family : I → PublicPayment)

/-- The submitted withdrawal spends a disclosed nullifier to a destination
    outside all withdrawals requested for that nullifier. -/
def changed (qs : List I) (p : Payment.Public) :=
  p.transfer = false ∧
  (∃ j ∈ qs, (family j).data.transfer = false ∧ p.nullifier = (family j).data.nullifier) ∧
  ∀ j ∈ qs, (family j).data.transfer = false → p.nullifier = (family j).data.nullifier →
    p.destination ≠ (family j).data.destination

theorem distinct {qs : List I} {p : Payment.Public} (h : changed family qs p)
    (env : Envelope) (i : I) (hi : i ∈ qs) :
    publicBytes p env ≠ publicBytes (family i).data (family i).envelope := by
  intro eq
  obtain ⟨mode, _, _, _, _, _, nf, _, wd, _⟩ := payment_binds_fields (publicBytes_binds_payment eq).1
  exact h.2.2 i hi (mode.symm.trans h.1) nf (wd h.1).2

theorem first_input {qs : List I} {p : Payment.Public} (h : changed family qs p)
    (env : Envelope) (i : I) (hi : i ∈ qs) (a b : Bytes) :
    header ++ publicBytes p env ++ a ≠
    header ++ publicBytes (family i).data (family i).envelope ++ b := by
  intro eq
  rw [List.append_assoc, List.append_assoc] at eq
  exact distinct family h env i hi (list_append_eq_of_length_eq
    (list_append_eq_of_length_eq eq rfl).2 (by rw [(sizes p env).2, (sizes (family i).data (family i).envelope).2])).1

def target (i : I) (a : Offer) :=
  a.pay.transfer = false ∧ (family i).data.transfer = false ∧
  a.pay.nullifier = (family i).data.nullifier ∧ a.pay.destination ≠ (family i).data.destination

def attempt (submit : View I → Fin k → Offer) (Q : ℕ) (v : View I) :=
  ∃ i, accepts Q v.1 (submit v i) ∧ changed family v.2 (submit v i).pay

theorem toCampaign (submit : View I → Fin k → Offer) {v : View I}
    (h : attempt family submit Q v) : redirect (Q := Q) family submit (target family) v := by
  obtain ⟨i, acc, ch⟩ := h
  obtain ⟨j, hj, m, nf⟩ := ch.2.1
  exact ⟨i, acc, distinct family ch _, j, hj, ch.1, m, nf, ch.2.2 j hj m nf⟩

/-- In the original P16 experiment no target index needs to be guessed. -/
theorem p16 (client : Client I V n Q) (w : HonestData family) (active : I → ActiveFn)
    (honest : RealWitnesses E family w active)
    (layout : Layout M F G Bytes) (paths : Run.Paths layout) :
    let pred := fun p : Payment.Public => fun _ : Envelope =>
      p.transfer = false ∧ ∃ i, (family i).data.transfer = false ∧
        p.nullifier = (family i).data.nullifier ∧ p.destination ≠ (family i).data.destination
    mass (Wire.real E family w (record client [] [])) (fun x =>
      ∃ p env, changed family (projectView x).2 p ∧
        acceptsOnTrace E v2Geometry v2Packing_comp layout p env Q (projectView x).1) ≤
    mass (simWorldLaw E n Q) (simExtracted family E v2Geometry v2Packing_comp layout v2Scan pred client)
      + simSoundBound n Q Q 0 0 := by
  intro pred
  refine le_trans ?_ (redirect_resistance_of_fresh E family w active client Q 0 0 (by omega)
    honest v2Geometry v2Packing_comp layout paths v2Codes v2_proximity v2Scan pred
    (fun qs p _ => changed family qs p) (fun _ _ env _ ch => distinct family ch env))
  apply yes_pure_decide_le
  rintro x ⟨p, env, ch, acc⟩
  obtain ⟨i, hi, m, nf⟩ := ch.2.1
  exact ⟨p, env, ⟨ch.1, i, m, nf, ch.2.2 i hi m nf⟩, ch, acc⟩

open V2.ZK.P15 V2.SimSound.NonVacuity in
theorem disclosed_example :
    changed wFamily [()] wRedirectDest ∧ Payment.validPublic wRedirectDest ∧
    ∃ y, Valid (Payment.relation wRedirectDest.toStatement v2Geometry) y := by
  have d := Checks.redirectWithWitness
  exact ⟨⟨rfl, ⟨(), by simp, rfl, rfl⟩, fun _ _ _ _ => wAddrTwo_ne_wAddrOne⟩,
    d.1, _, d.2.2⟩

#print axioms first_input
#print axioms toCampaign
#print axioms p16
#print axioms disclosed_example
end V2.Redirect
