import fwd8.Oracle8
import OracleVerifier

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

variable {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
  {b : Slice U8} {s : SolanaDigest} {H : Bytes → Block}

theorem param_sha (H : Bytes → Block) : Fwd8Param.V2.Refine.SHA H H := by
  intro p
  change Aeneas.Std.bind (Result.ok (H (keyBytes p))) Fwd8Replay.toBytes = _
  rw [bind_ok]; rfl

theorem param_dispatch (H : Bytes → Block) :
    Fwd8Param.V2.Refine.sha H = dispatch (oracle H) := by
  let f := fun p => Aeneas.Std.bind (Fwd8Replay.answer H p) Fwd8Replay.toBytes
  have e : f = oracle H := funext (param_sha H)
  rw [← e]
  rfl

set_option maxHeartbeats 1000000 in
theorem param_explicit (H : Bytes → Block) :
    Fwd8Param.V2.Refine.Explicit.verify_unobserved_with_slices H pub o b s =
      Explicit.verify_unobserved_with_slices pub o b s := by
  rfl
/-- An unanswered call cannot produce a successful return. -/
def recordedHandler (t : Exchange.Trace) : Handler := fun p =>
  match t.lookup (keyBytes p) with
  | some d => .ok (fromDigest d)
  | none => .div

open Aeneas.Data.Coinductive Lean.Order

variable {α β : Type} {t : Exchange.Trace}

def RecordedRun (t : Exchange.Trace) (x : Program α) (r : Result α) : Prop :=
  r ≠ .div → ∃ ps, LogsWith (completion t) x ps r ∧
    TraceContains t (value ∘ completion t) (ps.map keyBytes)

unseal Result in
theorem recorded_adm (t : Exchange.Trace) (x : Program α) :
    admissible (RecordedRun t x) := by
  intro c hc all live
  generalize eq : CCPO.csup hc = r at live ⊢
  cases r with
  | div => contradiction
  | ret a => exact all _ (ITree.csup_ret_mem (E := RustEffect) (R := α)
      (c := c) (value := a) hc eq) live
  | vis i k =>
    obtain ⟨k', hk⟩ := ITree.csup_vis_mem (E := RustEffect) (R := α)
      (c := c) (i := i) (k := k) hc eq
    have same : k' = k := by cases i; funext y; exact y.elim
    subst k'
    exact all _ hk live

private theorem join_keys {H' : Bytes → Digest} {ps qs : List Parts}
    (a : TraceContains t H' (ps.map keyBytes)) (b' : TraceContains t H' (qs.map keyBytes)) :
    TraceContains t H' ((ps ++ qs).map keyBytes) := by
  intro k h
  rw [List.map_append, List.mem_append] at h
  exact h.elim (a k) (b' k)

theorem recorded_loop (f : α → Program (ControlFlow α β))
    (body : ∀ a, RecordedRun t (f a) ((f a).run (recordedHandler t))) :
    ∀ a, RecordedRun t (.iter f a) (loop (fun x => (f x).run (recordedHandler t)) a) := by
  refine loop.fixpoint_induct (fun x => (f x).run (recordedHandler t))
    (fun recFun => ∀ a, RecordedRun t (.iter f a) (recFun a)) ?_ ?_
  · apply admissible_pi
    intro a
    exact admissible_apply (fun a r => RecordedRun t (.iter f a) r) a (recorded_adm t _)
  intro recFun ih a live
  dsimp only at live ⊢
  have run := body a
  rcases outcome ((f a).run (recordedHandler t)) with e | ⟨err,e⟩ | ⟨b,e⟩
  · exact (live (by rw [e,bind_div])).elim
  · rw [e] at run
    rw [e,bind_fail]
    obtain ⟨ps,step,hp⟩ := run fail_not_div
    exact ⟨ps,.error step,hp⟩
  · rw [e] at run
    rw [e,bind_ok] at live ⊢
    obtain ⟨ps,step,hp⟩ := run ok_not_div
    cases b with
    | done b => exact ⟨ps,.done step,hp⟩
    | cont a' =>
      obtain ⟨qs,rest,hq⟩ := ih a' live
      exact ⟨_,.cont step rest,join_keys hp hq⟩

theorem recorded_run (x : Program α) (t : Exchange.Trace) :
    RecordedRun t x (x.run (recordedHandler t)) := by
  induction x with
  | silent r =>
    rw [Program.run]
    exact fun live => ⟨[],.silent live,by simp [TraceContains]⟩
  | digest p =>
    rw [Program.run]
    intro live
    unfold recordedHandler at live ⊢
    cases hd : t.lookup (keyBytes p) with
    | none => simp [hd] at live
    | some d =>
      have ans : completion t (keyBytes p) = fromDigest d := by simp [completion,hd]
      refine ⟨[p], ?_, ?_⟩
      · dsimp only; rw [← ans]; exact .digest p
      · intro k hk
        obtain rfl : k = keyBytes p := by simpa using hk
        rw [Function.comp_apply, ans, fromDigest_value]
        exact mem_of_lookup_eq_some hd
  | seq x f ih jh =>
    rw [Program.run]
    intro live
    rcases outcome (x.run (recordedHandler t)) with e | ⟨err,e⟩ | ⟨a,e⟩
    · exact (live (by rw [e,bind_div])).elim
    · rw [e] at ih
      rw [e,bind_fail]
      obtain ⟨ps,step,hp⟩ := ih fail_not_div
      exact ⟨ps,.abort step,hp⟩
    · rw [e] at ih
      rw [e,bind_ok] at live ⊢
      obtain ⟨ps,step,hp⟩ := ih ok_not_div
      obtain ⟨qs,rest,hq⟩ := jh a live
      exact ⟨_,.seq step rest,join_keys hp hq⟩
  | iter f a ih =>
    rw [Program.run]
    exact recorded_loop f ih a

theorem recorded_acceptance
    (ok : verify_unobserved_with_slices (dispatch (recordedHandler t)) pub o b s = Result.ok (.Ok ())) :
    ∃ ps, LogsWith (completion t) (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      TraceContains t (value ∘ completion t) (ps.map keyBytes) := by
  have run := recorded_run (Explicit.verify_unobserved_with_slices pub o b s) t
  rw [Explicit.exact_verify_unobserved_with_slices, dispatch_verify_unobserved_with_slices,ok] at run
  rw [Explicit.exact_verify_unobserved_with_slices]
  exact run ok_not_div

#print axioms param_dispatch
#print axioms param_explicit
#print axioms recorded_acceptance


/-- A successful verifier call against a log can only read recorded answers.
Both the proof bytes and the input slices may depend on the log. -/
theorem adaptive_extracts {Q : ℕ} (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    (hval : Payment.validate pay = some pay.toStatement)
    (u : Exchange.User) (y : Words Q)
    (ok : verify_unobserved_with_slices (dispatch (recordedHandler (byteRun u Q [] y)))
      pub o b s = Result.ok (.Ok ()))
    (good : ¬ Uncovered8 pay u Q (byteRun u Q [] y)) :
    let z := byteRun u Q [] y
    ∃ ps cl lines,
      LogsWith (completion z) (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      TraceContains z (value ∘ completion z) (ps.map keyBytes) ∧
      hints (bytes b.val) lines ∧ ExtractsAt pay env Q z (bytes b.val) cl lines := by
  let z := byteRun u Q [] y
  let H := completion z
  obtain ⟨ps,run,sub⟩ := recorded_acceptance ok
  have run' := run
  rw [← param_explicit H, Fwd8Param.V2.Refine.Explicit.exact_verify_unobserved_with_slices] at run'
  have exec := (Fwd8Param.V2.Refine.Fwd8.executes_iff_logsWith H (param_sha H)).mpr run'
  obtain ⟨accept,_,eq⟩ := (Fwd8Param.V2.Refine.verifier_execution H H (param_sha H)
    pub o b s (ps.map keyBytes) _).mp ⟨ps,exec,rfl⟩
  have sub' := sub
  rw [← eq] at sub'
  obtain ⟨_,r,_,_,src,ext⟩ := Fwd8Param.V2.Refine.Fwd8.forward_extracts H (param_sha H)
    pay env inputs hStmt hRes hval u y sub' accept good
  exact ⟨ps,r.claims,r.lines,run,sub,(Fwd8Param.V2.Refine.OnlineProof.source_geometry H src).2,ext⟩

/-- Failure on any matching submission, including a submission chosen after seeing
the log. The public payment is fixed before the experiment. -/
def AdaptiveFailure (pay : Payment.Public) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate pay = some pay.toStatement ∧
  ∃ pub o b s env,
    PublicMatch pub o (publicBytes pay env) ∧ StatementMatch pub pay.toStatement ∧
    verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ∧
    ¬ ∃ cl lines, hints (bytes b.val) lines ∧ ExtractsAt pay env Q z (bytes b.val) cl lines

theorem adaptive_failure_bound (pay : Payment.Public) (hRes : ExactReservations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y => AdaptiveFailure pay Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q := by
  refine le_trans (prob_mono ?_) (Exchange.reduction v2EquivFDec (Pin3Wire.swapUser u) v2Geometry
    (inRounds v2EquivFDec v2Geometry v2PackingDec) (orderedBook8 pay) bch Q)
  intro y hy
  unfold V2.Sound.event at hy ⊢
  rw [Finset.mem_filter] at hy ⊢
  obtain ⟨mem,hval,pub,o,b,s,env,inputs,stmt,ok,no⟩ := hy
  refine ⟨mem,?_⟩
  change uncovered v2EquivFDec (Pin3Wire.swapUser u) v2Geometry
    (inRounds v2EquivFDec v2Geometry v2PackingDec) (orderedBook8 pay) Q
    (byteRun (Pin3Wire.swapUser u) Q [] y)
  rw [← show Pin3Wire.mapTrace [] = [] from rfl, ← Pin3Wire.mapTrace_byteRun]
  by_contra good
  obtain ⟨_,cl,lines,_,_,geo,ext⟩ := adaptive_extracts pay env inputs stmt hRes hval u y ok good
  exact no ⟨cl,lines,geo,ext⟩

#print axioms adaptive_extracts
#print axioms adaptive_failure_bound

end V2.Refine.Fwd8
