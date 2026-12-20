import fwd8.Adaptive8

/-!
An execution may alternate verifier calls with other queries in the same
experiment. I retain both occurrences of a repeated call when counting
positions, then use the cached answer to replay the translated computation.
-/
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


variable {α : Type} {H : Bytes → Block} {x : Program α} {r : Result α}
  {ks : List Bytes} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
  {b : Slice U8} {s : SolanaDigest} {Q : ℕ}

theorem replay_visits (ev : Visits H x ks r) (d : Handler)
    (same : ∀ p, keyBytes p ∈ ks → d p = oracle H p) : x.run d = r := by
  induction ev with
  | silent => rw [Program.run]
  | digest p => rw [Program.run]; exact same p List.mem_cons_self
  | seq _ _ ih jh =>
    rw [Program.run,ih (fun p h => same p (List.mem_append_left _ h)),bind_ok]
    exact jh (fun p h => same p (List.mem_append_right _ h))
  | abort _ ih => rw [Program.run,ih same,bind_fail]
  | done _ ih => rw [Program.run,loop,ih same,bind_ok]
  | cont _ _ ih jh =>
    rw [Program.run,loop,ih (fun p h => same p (List.mem_append_left _ h)),bind_ok]
    have next := jh (fun p h => same p (List.mem_append_right _ h))
    rw [Program.run] at next
    exact next
  | error _ ih => rw [Program.run,loop,ih same,bind_fail]

/-- The verifier's ordered list can occupy any subsequence of positions.
The trace and the verifier history are both newest first. -/
theorem interleaved_accepts (u : Exchange.User) (y : Words Q)
    (ok : verify_unobserved_with_slices (dispatch (oracle H)) pub o b s = Result.ok (.Ok ()))
    (positions : (Refine.history H (Requests pub o b s H)).Sublist (byteRun u Q [] y)) :
    verify_unobserved_with_slices (dispatch (recordedHandler (byteRun u Q [] y))) pub o b s =
      Result.ok (.Ok ()) := by
  have run := visit (Explicit.verify_unobserved_with_slices pub o b s) H
  rw [Explicit.exact_verify_unobserved_with_slices, dispatch_verify_unobserved_with_slices,ok] at run
  obtain ⟨ks,ev⟩ := run ok_not_div
  have calls := ev.calls
  rw [obs_verify_unobserved_with_slices] at calls
  have eq : Requests pub o b s H = ks := calls
  rw [eq] at positions
  rw [← dispatch_verify_unobserved_with_slices]
  apply replay_visits ev
  intro p hp
  have mem : (keyBytes p, value (H (keyBytes p))) ∈ byteRun u Q [] y :=
    positions.subset (List.mem_map.mpr ⟨keyBytes p,List.mem_reverse.mpr hp,rfl⟩)
  have seen := lookup_eq_some_of_mem_consistent (byteRun_consistent u Q y) mem
  have back : fromDigest (value (H (keyBytes p))) = H (keyBytes p) :=
    value_inj (fromDigest_value _)
  simp only [recordedHandler,seen,back,oracle]

theorem sha_dispatch (h : SHA H) : sha = dispatch (oracle H) := by
  have eq : syscall = oracle H := funext h
  rw [← eq,dispatch_syscall]

/-- Count all Q calls, including the verifier's calls and cache hits. The
function H may be any extension of the answers at the selected positions. -/
def InterleavedFailure (pay : Payment.Public) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate pay = some pay.toStatement ∧
  ∃ pub o b s env H,
    PublicMatch pub o (publicBytes pay env) ∧ StatementMatch pub pay.toStatement ∧
    verify_unobserved_with_slices (dispatch (oracle H)) pub o b s = Result.ok (.Ok ()) ∧
    (Refine.history H (Requests pub o b s H)).Sublist z ∧
    ¬ ∃ cl lines, hints (bytes b.val) lines ∧ ExtractsAt pay env Q z (bytes b.val) cl lines

theorem interleaved_failure_bound (pay : Payment.Public) (hRes : ExactReservations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y => InterleavedFailure pay Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q := by
  refine le_trans (prob_mono ?_) (adaptive_failure_bound pay hRes u bch Q)
  intro y hy
  unfold V2.Sound.event at hy ⊢
  rw [Finset.mem_filter] at hy ⊢
  obtain ⟨mem,hval,pub,o,b,s,env,H,inputs,stmt,ok,pos,no⟩ := hy
  exact ⟨mem,hval,pub,o,b,s,env,inputs,stmt,interleaved_accepts u y ok pos,no⟩

#print axioms replay_visits
#print axioms interleaved_accepts
#print axioms sha_dispatch
#print axioms interleaved_failure_bound

end V2.Refine.Fwd8
