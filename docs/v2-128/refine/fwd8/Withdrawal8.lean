import fwd8.Fixture8
import fwd8.Interleave8

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Refine.Fwd8

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof

/-- A bounded computation on the first word of each 20-byte row. -/
def checkRow (j : Fin 21) : Bool :=
  Payload.word proofHints (20*j.val) * (fastPoint (realIndex j).val).1 % pNat == 1

theorem check_rows (j : Fin 21) : checkRow j = true := by
  fin_cases j <;> decide

/-- On these bytes there is only one possible tuple, even if the hash function changes. -/
theorem withdrawal_order {lines : Fin 21 → Line₁}
    (geo : hints (bytes withdrawal37.val) lines) : lines = realOrd := by
  rw [withdrawal_bytes] at geo
  funext j
  apply line_of_inverse _ _ _ (geo j 0).2
  apply coord_inverse
  rw [hint_first,realOrd,Equiv.apply_symm_apply]
  exact beq_iff_eq.mp (check_rows j)

/-- Host specialisation. The trace can contain arbitrary intervening queries. -/
theorem forward_extracts_real {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {s : SolanaDigest} (h : SHA H) (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    (hval : Payment.validate pay = some pay.toStatement)
    (u : Exchange.User) (y : Words Q)
    (ok : verify_unobserved_with_slices sha pub o withdrawal37 s = Result.ok (.Ok ()))
    (positions : (Refine.history H (Requests pub o withdrawal37 s H)).Sublist (byteRun u Q [] y))
    (good : ¬ Uncovered8 pay u Q (byteRun u Q [] y)) :
    ∃ ps cl,
      Executes (Explicit.verify_unobserved_with_slices pub o withdrawal37 s) ps (.ok (.Ok ())) ∧
      ExtractsAt pay env Q (byteRun u Q [] y) proofBytes37 cl realOrd := by
  have sub : TraceContains (byteRun u Q [] y) (value ∘ H) (Requests pub o withdrawal37 s H) :=
    fun k hk => positions.subset (List.mem_map.mpr ⟨k,List.mem_reverse.mpr hk,rfl⟩)
  obtain ⟨ps,r,ev,_,src,ext⟩ :=
    forward_extracts h pay env inputs hStmt hRes hval u y sub ok good
  rw [withdrawal_order (source_geometry src).2,withdrawal_bytes] at ext
  exact ⟨ps,r.claims,ev,ext⟩

def WithdrawalFailure (pay : Payment.Public) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate pay = some pay.toStatement ∧
  ∃ pub o s env,
    PublicMatch pub o (publicBytes pay env) ∧ StatementMatch pub pay.toStatement ∧
    verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o withdrawal37 s =
      Result.ok (.Ok ()) ∧
    ¬ ∃ cl, ExtractsAt pay env Q z proofBytes37 cl realOrd

theorem withdrawal_failure_bound (pay : Payment.Public) (hRes : ExactReservations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y => WithdrawalFailure pay Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q := by
  refine le_trans (prob_mono ?_) (adaptive_failure_bound pay hRes u bch Q)
  intro y hy
  unfold V2.Sound.event at hy ⊢
  rw [Finset.mem_filter] at hy ⊢
  obtain ⟨mem,hval,pub,o,s,env,inputs,stmt,ok,no⟩ := hy
  refine ⟨mem,hval,pub,o,withdrawal37,s,env,inputs,stmt,ok,?_⟩
  rintro ⟨cl,lines,geo,ext⟩
  rw [withdrawal_order geo,withdrawal_bytes] at ext
  exact no ⟨cl,ext⟩

#print axioms check_rows
#print axioms withdrawal_order
#print axioms forward_extracts_real
#print axioms withdrawal_failure_bound
end V2.Refine.Fwd8
