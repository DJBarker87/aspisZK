import BCHLink.Proximity
import GeomDec.Soundness

open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

namespace V2.Sound.Geom

open V2.Sound.IOP V2.Sound.RO
open V2.Sound (M F G R readLimit submitLimit J)

theorem v2_record_bound_proved (P : Record.Prover v2Domain) :
    prob (failure Record.excluded eHom (Record.nodes v2Domain) (Record.strategy v2Domain P)) ≤ R ∧
      R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / (2 : ℚ) ^ 267 :=
  v2_record_bound P v2_proximity

attribute [-instance] Fintype.decidablePiFintype in
theorem v2_exact_registered_proved (A : Air F G)
    (s : Strategy (IOP.Game v2Geometry Record.excluded))
    (P : IOP.Prover v2Geometry Record.excluded)
    (perm : IOP.Row ≃ IOP.Row) (air : Relation M F) {bits layout}
    (rows : RowLayout v2Geometry A perm air)
    (tables : ∀ r, Tables v2Geometry A Record.excluded
      (IOP.run v2Geometry Record.excluded P r) r s bits layout) :
    prob (event fun r : IOP.Coins v2Geometry Record.excluded =>
      Unexplained v2Geometry A Record.excluded
        (IOP.run v2Geometry Record.excluded P r) r v2Scan perm air) ≤ R ∧
      R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / (2 : ℚ) ^ 267 :=
  v2_exact_registered A s P perm air rows tables v2_proximity

attribute [-instance] Fintype.decidablePiFintype in
theorem v2_payment_interactive_proved (s : Payment.Statement)
    (P : IOP.Prover v2Geometry Record.excluded) :
    prob (event fun w : IOP.Coins v2Geometry Record.excluded =>
      Unexplained v2Geometry (Payment.completeAir s v2Geometry) Record.excluded
        (IOP.run v2Geometry Record.excluded P w) w v2Scan Payment.perm
        (Payment.relation s v2Geometry)) ≤ R ∧
      R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / (2 : ℚ) ^ 267 :=
  v2_payment_interactive s P v2_proximity

theorem v2_sequential_paymentBound_proved (u : Exchange.User) (p : Payment.Public)
    (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Sequential.failure v2EquivF v2Geometry v2Layout
      v2Packing p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_sequential_paymentBound u p v2_proximity Q

theorem v2_sequential_byteOracle_proved (u : Exchange.User) (p : Payment.Public)
    (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Sequential.wireFailure v2EquivF v2Geometry v2Layout
      v2Packing p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_sequential_byteOracle u p v2_proximity Q

theorem v2_run_byteOracle_proved (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Run.wireFailure v2EquivF v2Geometry v2Packing v2Layout
      p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_run_byteOracle p env u v2_proximity Q

theorem v2_online_byteOracle_proved (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Run.Online.wireFailure v2EquivF v2Geometry v2Packing
      v2Layout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_online_byteOracle p env u v2_proximity Q

theorem v2_online_byteOracle_at_2_96_proved (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) :
    prob (event fun y => Exchange.Strict.Run.Online.wireFailure v2EquivF v2Geometry v2Packing
      v2Layout p env v2Scan (2 ^ 96) (Exchange.byteRun u (2 ^ 96) [] y)) < 1 / (2 : ℚ) ^ 37 :=
  v2_online_byteOracle_at_2_96 p env u v2_proximity

theorem v2_online_byteOracle_at_2_127_proved (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) :
    prob (event fun y => Exchange.Strict.Run.Online.wireFailure v2EquivF v2Geometry v2Packing
      v2Layout p env v2Scan (2 ^ 127) (Exchange.byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  v2_online_byteOracle_at_2_127 p env u v2_proximity

#print axioms v2_record_bound_proved
#print axioms v2_exact_registered_proved
#print axioms v2_payment_interactive_proved
#print axioms v2_sequential_paymentBound_proved
#print axioms v2_sequential_byteOracle_proved
#print axioms v2_run_byteOracle_proved
#print axioms v2_online_byteOracle_proved
#print axioms v2_online_byteOracle_at_2_96_proved
#print axioms v2_online_byteOracle_at_2_127_proved

end V2.Sound.Geom

namespace V2.Sound.GeomDec

open V2.Sound.IOP V2.Sound.RO
open V2.Sound (M F G R readLimit submitLimit J)
open V2.Sound.Geom

theorem v2_scaled_sequential_paymentBound_proved (u : Exchange.User) (p : Payment.Public)
    (Q : ℕ) :
    prob (event fun y => scaledSeqFailure v2Geometry v2EquivFDec v2ScaledLayout
      v2PackingDec p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_scaled_sequential_paymentBound u p v2_proximity Q

theorem v2_scaled_sequential_byteOracle_proved (u : Exchange.User) (p : Payment.Public)
    (Q : ℕ) :
    prob (event fun y => scaledSeqWireFailure v2Geometry v2EquivFDec v2ScaledLayout
      v2PackingDec p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_scaled_sequential_byteOracle u p v2_proximity Q

theorem v2_scaled_run_byteOracle_proved (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (Q : ℕ) :
    prob (event fun y => scaledRunWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_scaled_run_byteOracle p env u v2_proximity Q

theorem v2_scaled_online_byteOracle_proved (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (Q : ℕ) :
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_scaled_online_byteOracle p env u v2_proximity Q

theorem v2_scaled_online_byteOracle_at_2_96_proved (p : Payment.Public)
    (env : Exchange.Strict.Run.Envelope) (u : Exchange.User) :
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan (2 ^ 96) (Exchange.byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  v2_scaled_online_byteOracle_at_2_96 p env u v2_proximity

theorem v2_scaled_online_byteOracle_at_2_127_proved (p : Payment.Public)
    (env : Exchange.Strict.Run.Envelope) (u : Exchange.User) :
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan (2 ^ 127) (Exchange.byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  v2_scaled_online_byteOracle_at_2_127 p env u v2_proximity

theorem v2_dec_sequential_paymentBound_proved (u : Exchange.User) (p : Payment.Public)
    (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Sequential.failure v2EquivFDec v2Geometry v2Layout
      v2PackingDec p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_dec_sequential_paymentBound u p v2_proximity Q

theorem v2_dec_sequential_byteOracle_proved (u : Exchange.User) (p : Payment.Public)
    (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Sequential.wireFailure v2EquivFDec v2Geometry v2Layout
      v2PackingDec p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_dec_sequential_byteOracle u p v2_proximity Q

theorem v2_dec_run_byteOracle_proved (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Run.wireFailure v2EquivFDec v2Geometry v2PackingDec
      v2Layout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_dec_run_byteOracle p env u v2_proximity Q

theorem v2_dec_online_byteOracle_proved (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Run.Online.wireFailure v2EquivFDec v2Geometry v2PackingDec
      v2Layout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_dec_online_byteOracle p env u v2_proximity Q

#print axioms v2_scaled_sequential_paymentBound_proved
#print axioms v2_scaled_sequential_byteOracle_proved
#print axioms v2_scaled_run_byteOracle_proved
#print axioms v2_scaled_online_byteOracle_proved
#print axioms v2_scaled_online_byteOracle_at_2_96_proved
#print axioms v2_scaled_online_byteOracle_at_2_127_proved
#print axioms v2_dec_sequential_paymentBound_proved
#print axioms v2_dec_sequential_byteOracle_proved
#print axioms v2_dec_run_byteOracle_proved
#print axioms v2_dec_online_byteOracle_proved

end V2.Sound.GeomDec
