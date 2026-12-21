import BCHLink.Proximity
import fwd8.OrderedScaledPin3
import fwd8.Withdrawal8
import rev.WireBound

open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

namespace V2.Refine.Fwd8

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Sound.GeomDec V2.Refine V2.Refine.OnlineProof
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_statement.pool_v1.f5w24_types
open f5w24_one_tx f5w24_verify f5w24_format

theorem v2_ordered_scaled_online_byteOracle_proved (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) (Q : ℕ) :
    prob (V2.Sound.event fun y => orderedScaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_ordered_scaled_online_byteOracle p env u v2_proximity Q

theorem v2_ordered_scaled_online_byteOracle_at_2_96_proved (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) :
    prob (V2.Sound.event fun y => orderedScaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan (2 ^ 96) (Exchange.byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  v2_ordered_scaled_online_byteOracle_at_2_96 p env u v2_proximity

theorem v2_ordered_scaled_online_byteOracle_at_2_127_proved (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) :
    prob (V2.Sound.event fun y => orderedScaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan (2 ^ 127) (Exchange.byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  v2_ordered_scaled_online_byteOracle_at_2_127 p env u v2_proximity

namespace Pin3

theorem v2_ordered_scaled_online_byteOracle_pin3_proved (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) (Q : ℕ) :
    prob (V2.Sound.event fun y => orderedScaledOnlineWireFailure p env v2Scan Q
      (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_ordered_scaled_online_byteOracle_pin3 p env u v2_proximity Q

theorem v2_ordered_scaled_online_byteOracle_pin3_at_2_96_proved (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) :
    prob (V2.Sound.event fun y => orderedScaledOnlineWireFailure p env v2Scan (2 ^ 96)
      (Exchange.byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  v2_ordered_scaled_online_byteOracle_pin3_at_2_96 p env u v2_proximity

theorem v2_ordered_scaled_online_byteOracle_pin3_at_2_127_proved (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) :
    prob (V2.Sound.event fun y => orderedScaledOnlineWireFailure p env v2Scan (2 ^ 127)
      (Exchange.byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  v2_ordered_scaled_online_byteOracle_pin3_at_2_127 p env u v2_proximity

end Pin3

theorem forward_failure_bound_proved {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H) (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations) (u : Exchange.User)
    (Q : ℕ) :
    prob (V2.Sound.event fun y => VerifierFailure8 (Q := Q) H pub o b s pay env u y) ≤
      Q * (factor * readLimit) + J Q :=
  forward_failure_bound (b := b) (s := s) h pay env inputs hStmt hRes u v2_proximity Q

theorem forward_failure_bound_at_2_96_proved {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H) (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations) (u : Exchange.User) :
    prob (V2.Sound.event fun y => VerifierFailure8 (Q := 2 ^ 96) H pub o b s pay env u y) <
      1 / (2 : ℚ) ^ 37 :=
  forward_failure_bound_at_2_96 (b := b) (s := s) h pay env inputs hStmt hRes u v2_proximity

theorem adaptive_failure_bound_proved (pay : Payment.Public) (hRes : ExactReservations)
    (u : Exchange.User) (Q : ℕ) :
    prob (V2.Sound.event fun y => AdaptiveFailure pay Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q :=
  adaptive_failure_bound pay hRes u v2_proximity Q

theorem interleaved_failure_bound_proved (pay : Payment.Public) (hRes : ExactReservations)
    (u : Exchange.User) (Q : ℕ) :
    prob (V2.Sound.event fun y => InterleavedFailure pay Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q :=
  interleaved_failure_bound pay hRes u v2_proximity Q

theorem withdrawal_failure_bound_proved (pay : Payment.Public) (hRes : ExactReservations)
    (u : Exchange.User) (Q : ℕ) :
    prob (V2.Sound.event fun y => WithdrawalFailure pay Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q :=
  withdrawal_failure_bound pay hRes u v2_proximity Q

#print axioms v2_ordered_scaled_online_byteOracle_proved
#print axioms v2_ordered_scaled_online_byteOracle_at_2_96_proved
#print axioms v2_ordered_scaled_online_byteOracle_at_2_127_proved
#print axioms Pin3.v2_ordered_scaled_online_byteOracle_pin3_proved
#print axioms Pin3.v2_ordered_scaled_online_byteOracle_pin3_at_2_96_proved
#print axioms Pin3.v2_ordered_scaled_online_byteOracle_pin3_at_2_127_proved
#print axioms forward_failure_bound_proved
#print axioms forward_failure_bound_at_2_96_proved
#print axioms adaptive_failure_bound_proved
#print axioms interleaved_failure_bound_proved
#print axioms withdrawal_failure_bound_proved

end V2.Refine.Fwd8

namespace V2.Refine.Rev

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom

theorem v2_online_byteOracle_scanOrder_proved
    (p : Payment.Public) (env : Envelope) (u : Exchange.User)
    (Q : ℕ) :
    prob (V2.Sound.event fun y : Exchange.Words Q =>
        OnlineV2.wireFailure p env v2Scan Q (byteRun u Q [] y)) ≤
      Q * (RO.factor * readLimit) + J Q ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R :=
  v2_online_byteOracle_scanOrder p env u v2_proximity Q

theorem v2_online_byteOracle_scanOrder_at_2_96_proved
    (p : Payment.Public) (env : Envelope) (u : Exchange.User) :
    prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
        OnlineV2.wireFailure p env v2Scan (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  v2_online_byteOracle_scanOrder_at_2_96 p env u v2_proximity

theorem v2_online_byteOracle_scanOrder_at_2_127_proved
    (p : Payment.Public) (env : Envelope) (u : Exchange.User) :
    prob (V2.Sound.event fun y : Exchange.Words (2 ^ 127) =>
        OnlineV2.wireFailure p env v2Scan (2 ^ 127) (byteRun u (2 ^ 127) [] y)) <
      2 / 5 :=
  v2_online_byteOracle_scanOrder_at_2_127 p env u v2_proximity

theorem wire_bound_proved (p : Payment.Public) (env : Envelope) (u : Exchange.User)
    (Q : ℕ) :
    prob (V2.Sound.event fun y : Exchange.Words Q =>
        wireMiss p env Q (byteRun u Q [] y)) ≤ Q * (RO.factor * readLimit) + J Q :=
  wire_bound p env u v2_proximity Q

#print axioms v2_online_byteOracle_scanOrder_proved
#print axioms v2_online_byteOracle_scanOrder_at_2_96_proved
#print axioms v2_online_byteOracle_scanOrder_at_2_127_proved
#print axioms wire_bound_proved

end V2.Refine.Rev
