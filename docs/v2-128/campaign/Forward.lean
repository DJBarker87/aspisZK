import model.Bridge.Batch
import fwd8.Adaptive8

noncomputable section
namespace V2.Campaign
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8 V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

structure Call where
  pay : Payment.Public
  env : Envelope
  pub : PairForestTerminalStatement24
  slices : Option CanonicalPublicSlices
  proof : Slice U8
  digest : SolanaDigest

def returned (z : Exchange.Trace) (c : Call) :=
  Payment.validate c.pay = some c.pay.toStatement ∧
  PublicMatch c.pub c.slices (publicBytes c.pay c.env) ∧
  StatementMatch c.pub c.pay.toStatement ∧
  verify_unobserved_with_slices (dispatch (recordedHandler z))
    c.pub c.slices c.proof c.digest = Result.ok (.Ok ())

def sameInput (c : Call) (a : Offer) :=
  a.pay = c.pay ∧ a.env = c.env ∧ a.proof = Pin3Wire.swapMagic (bytes c.proof.val) ∧
  hints a.proof a.order

private theorem payload_word_swapMagic_fwd (x : Bytes) (off : ℕ) (ho : 7 ≤ off) :
    Payload.word (Pin3Wire.swapMagic x) off = Payload.word x off := by
  unfold Payload.word
  have hg (n : ℕ) (hn : 7 ≤ n) : (Pin3Wire.swapMagic x)[n]? = x[n]? := by
    have := congrArg List.head? (Pin3Wire.swapMagic_drop_ge7 x n hn)
    simpa [List.head?_drop] using this
  rw [hg off (by omega), hg (off + 1) (by omega), hg (off + 2) (by omega), hg (off + 3) (by omega)]

theorem hints_swapMagic_fwd {x : Bytes} {lines : Fin 21 → Line₁}
    (h : hints x lines) : hints (Pin3Wire.swapMagic x) lines := by
  intro k f
  have hk := h k f
  unfold hint at hk ⊢
  rwa [payload_word_swapMagic_fwd x _ (by omega)]

private theorem sentinel_of_m31_ne_zero {d : Array aspis_core.field.M31 10#usize}
    {cm : Payment.Digest} (hmatch : DigestM31Match d cm) {m : aspis_core.field.M31}
    (hidx : Array.index_usize d 9#usize = Result.ok m)
    (hne : ¬ (aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq m aspis_core.field.M31.ZERO = Result.ok true)) :
    V2Model.NonEmptySentinel cm := by
  obtain ⟨m', hm', hcan, hv⟩ := hmatch ⟨9, by decide⟩
  have hget : Array.index_usize d 9#usize = Result.ok m' := by
    unfold Array.index_usize
    rw [show d[9#usize]? = some m' from hm']
  rw [hget, Result.ok.injEq] at hidx
  subst hidx
  intro hzero
  apply hne
  unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq aspis_core.field.M31.ZERO
  simp only [Result.ok.injEq, decide_eq_true_eq]
  have hval0 : m'.val = 0 := by
    have h1 : (m'.val : M) = 0 := by
      change absM31 m' = 0
      exact hv.trans hzero
    have h2 : m'.val % V2.Sound.p = 0 := by
      have := congrArg ZMod.val h1
      simpa [ZMod.val_natCast] using this
    rwa [Nat.mod_eq_of_lt hcan] at h2
  exact UScalar.val_eq_imp _ _ hval0

private theorem validate_payment_of_terminal {pub : PairForestTerminalStatement24}
    {claims : Array (Array Quintic 30#usize) 3#usize}
    {alpha : Array Quintic 10#usize} {wide : Array Quintic 17#usize} {v : Quintic}
    (h : aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims alpha wide = Result.ok (.Ok v)) :
    PaymentPublic24.validate pub.payment = Result.ok (.Ok ()) := by
  unfold aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 at h
  obtain ⟨r, hr, h⟩ := bind_result h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u => cases u; exact hr

private theorem step_if_err {c : Bool} {t : Result (core.result.Result Unit Unit)}
    (h : (if c = true then Result.ok (core.result.Result.Err ()) else t) = Result.ok (core.result.Result.Ok ())) :
    c = false ∧ t = Result.ok (core.result.Result.Ok ()) := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, by simpa using h⟩

private theorem step_if_ok {c : Bool} {t : Result (core.result.Result Unit Unit)}
    (h : (if c = true then t else Result.ok (core.result.Result.Err ())) = Result.ok (core.result.Result.Ok ())) :
    c = true ∧ t = Result.ok (core.result.Result.Ok ()) := by
  cases c with
  | true => exact ⟨rfl, by simpa using h⟩
  | false => simp at h

private theorem nonEmptySentinels_of_validate {pub : PairForestTerminalStatement24}
    {pay : Payment.Public} (hStmt : StatementMatch pub pay.toStatement)
    (hval : PaymentPublic24.validate pub.payment = Result.ok (.Ok ())) :
    V2Model.NonEmptySentinel pay.change ∧
    (pay.transfer = true → V2Model.NonEmptySentinel pay.recipient) := by
  have hv := hStmt.payment_variant
  cases hp : pub.payment with
  | PrivateTransfer p =>
    rw [hp] at hv hval
    obtain ⟨htr, _, _, _, _, _, _, hrec_m, hchg_m⟩ := hv
    unfold PaymentPublic24.validate at hval
    dsimp only at hval
    obtain ⟨b, _, hval⟩ := bind_result hval
    obtain ⟨_, hval⟩ := step_if_err hval
    obtain ⟨b1, _, hval⟩ := bind_result hval
    obtain ⟨_, hval⟩ := step_if_err hval
    by_cases ha : p.asset_id ≥ aspis_core.field.P
    · rw [ite_eq_left ha] at hval; simp at hval
    · rw [ite_eq_right ha] at hval
      obtain ⟨b2, _, hval⟩ := bind_result hval
      obtain ⟨_, hval⟩ := step_if_ok hval
      obtain ⟨b3, _, hval⟩ := bind_result hval
      obtain ⟨_, hval⟩ := step_if_ok hval
      obtain ⟨b4, _, hval⟩ := bind_result hval
      obtain ⟨_, hval⟩ := step_if_ok hval
      obtain ⟨m, hm, hval⟩ := bind_result hval
      obtain ⟨b5, hb5, hval⟩ := bind_result hval
      obtain ⟨hb5f, hval⟩ := step_if_err hval
      subst hb5f
      obtain ⟨b6, _, hval⟩ := bind_result hval
      obtain ⟨_, hval⟩ := step_if_ok hval
      obtain ⟨m1, hm1, hval⟩ := bind_result hval
      obtain ⟨b7, hb7, hval⟩ := bind_result hval
      obtain ⟨hb7f, _⟩ := step_if_err hval
      subst hb7f
      refine ⟨sentinel_of_m31_ne_zero hchg_m hm1 (by rw [hb7]; simp),
        fun _ => sentinel_of_m31_ne_zero hrec_m hm (by rw [hb5]; simp)⟩
  | Withdrawal p =>
    rw [hp] at hv hval
    obtain ⟨htr, _, _, _, _, _, _, _, _, hchg_m⟩ := hv
    unfold PaymentPublic24.validate at hval
    dsimp only at hval
    obtain ⟨b, _, hval⟩ := bind_result hval
    obtain ⟨_, hval⟩ := step_if_err hval
    obtain ⟨b1, _, hval⟩ := bind_result hval
    obtain ⟨_, hval⟩ := step_if_err hval
    by_cases ha : p.asset_id ≥ aspis_core.field.P
    · rw [ite_eq_left ha] at hval; simp at hval
    · rw [ite_eq_right ha] at hval
      by_cases hamt : p.amount = 0#u32
      · rw [ite_eq_left hamt] at hval; simp at hval
      · rw [ite_eq_right hamt] at hval
        obtain ⟨i1, _, hval⟩ := bind_result hval
        by_cases hlim : p.amount ≥ i1
        · rw [ite_eq_left hlim] at hval; simp at hval
        · rw [ite_eq_right hlim] at hval
          obtain ⟨b2, _, hval⟩ := bind_result hval
          obtain ⟨_, hval⟩ := step_if_err hval
          obtain ⟨b3, _, hval⟩ := bind_result hval
          obtain ⟨_, hval⟩ := step_if_ok hval
          obtain ⟨b4, _, hval⟩ := bind_result hval
          obtain ⟨_, hval⟩ := step_if_ok hval
          obtain ⟨b5, _, hval⟩ := bind_result hval
          obtain ⟨_, hval⟩ := step_if_ok hval
          obtain ⟨m, hm, hval⟩ := bind_result hval
          obtain ⟨b6, hb6, hval⟩ := bind_result hval
          obtain ⟨hb6f, _⟩ := step_if_err hval
          subst hb6f
          exact ⟨sentinel_of_m31_ne_zero hchg_m hm (by rw [hb6]; simp),
            fun h => by simp [htr] at h⟩

theorem nonEmptySentinels_of_source {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {pay : Payment.Public} (hStmt : StatementMatch pub pay.toStatement)
    (src : Fwd8Param.V2.Refine.OnlineProof.Source H H pub o b s ks r) :
    V2Model.NonEmptySentinel pay.change ∧
    (pay.transfer = true → V2Model.NonEmptySentinel pay.recipient) := by
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨pre, _, _, prep, _, _⟩ := src.phases
  obtain ⟨_, _, _, _, _, _, _, ⟨hst⟩⟩ :=
    Fwd8Param.V2.Refine.OnlineProof.prep_has_state_terminal H (param_sha H) pub o b s _ r.g r.p pre len prep
  rcases hst with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hterm_st, _, _, _, _, _⟩
  exact nonEmptySentinels_of_validate hStmt (validate_payment_of_terminal hterm_st)

theorem pin3_acceptedAt_dec (Q : ℕ) (z : Exchange.Trace) (a : Offer) :
    Pin3.acceptedAt v2EquivF_comp v2Geometry v2Packing_comp v2ScaledLayout
      a.pay a.env a.proof a.claims a.order a.counters Q z =
    Pin3.acceptedAt v2EquivFDec v2Geometry v2PackingDec v2ScaledLayout
      a.pay a.env a.proof a.claims a.order a.counters Q z := by
  let K := fun e : Fin orderF ≃ F => Packing (v2 e) (Game v2Geometry Record.excluded)
  have he : v2EquivF_comp = v2EquivFDec := Equiv.ext V2.Cost2.Referee.v2EquivF_comp_eq_v2EquivFDec
  have hp : HEq v2Packing_comp v2PackingDec := by
    have aux : ∀ (e f : Fin orderF ≃ F) (p : K e) (q : K f), e = f →
        (∀ i, HEq (p i) (q i)) → HEq p q := by
      rintro e _ p q rfl h
      exact heq_of_eq (funext fun i => eq_of_heq (h i))
    refine aux _ _ _ _ he ?_
    intro i
    have hh := V2.Cost2.Referee.v2Packing_comp_eq_v2PackingDec i
    cases i <;> apply heq_of_eq <;> apply Equiv.ext <;> exact congrFun hh
  have eq : (⟨v2EquivF_comp, v2Packing_comp⟩ : Sigma K) = ⟨v2EquivFDec, v2PackingDec⟩ :=
    Sigma.ext he hp
  exact congrArg (fun ef : Sigma K => Pin3.acceptedAt ef.1 v2Geometry ef.2 v2ScaledLayout
    a.pay a.env a.proof a.claims a.order a.counters Q z) eq

theorem toOffer {Q : ℕ} {u : User} {z : Exchange.Trace} (res : ExactReservations)
    (clean : Pin3.covered u Q (Pin3Wire.mapTrace z)) (c : Call) (ok : returned z c) :
    ∃ a, sameInput c a ∧ Pin3.accepts Q (Pin3Wire.mapTrace z) a := by
  obtain ⟨g, ⟨v⟩, hg⟩ := clean
  have lift : ∃ l, Nonempty (Lift v2EquivFDec u Q (Pin3Wire.mapTrace z) l) ∧ Clean (fun _ _ _ => False) l := by
    rw [← (show v2EquivF_comp = v2EquivFDec from
      Equiv.ext V2.Cost2.Referee.v2EquivF_comp_eq_v2EquivFDec)]
    exact ⟨g, ⟨v⟩, RO.unmarked hg⟩
  obtain ⟨l, ⟨vl⟩, ol⟩ := lift
  obtain ⟨val, inputs, stmt, ret⟩ := ok
  let H := completion z
  obtain ⟨ps, run, sub⟩ := recorded_acceptance ret
  rw [← param_explicit H, Fwd8Param.V2.Refine.Explicit.exact_verify_unobserved_with_slices] at run
  have exec := (Fwd8Param.V2.Refine.Fwd8.executes_iff_logsWith H (param_sha H)).mpr run
  obtain ⟨accept,_,eq⟩ := (Fwd8Param.V2.Refine.verifier_execution H H (param_sha H)
    c.pub c.slices c.proof c.digest (ps.map keyBytes) _).mp ⟨ps,exec,rfl⟩
  rw [← eq] at sub
  obtain ⟨_,r,_,_,_,src,_,lt,rec,st,_,_,_,succ,leaves,_,_,_,acc⟩ :=
    Fwd8Param.V2.Refine.Fwd8.emitted_accepts_v8_library4 H (param_sha H)
      c.pay c.env inputs stmt res vl ol sub accept
  have hsent := nonEmptySentinels_of_source stmt src
  refine ⟨⟨c.pay,c.env,Pin3Wire.swapMagic (bytes c.proof.val),r.claims,r.lines,st⟩,
    ⟨rfl,rfl,rfl,hints_swapMagic_fwd (Fwd8Param.V2.Refine.OnlineProof.source_geometry H src).2⟩, ?_⟩
  refine ⟨?_, hsent.1, hsent.2⟩
  rw [pin3_acceptedAt_dec]
  exact ⟨val,lt,rec,succ,leaves,acc⟩

def emittedFailure (k Q : ℕ) (z : Exchange.Trace) :=
  ∃ j ≤ k, ∃ cs : Fin j → Call, (∀ i, returned z (cs i)) ∧
    ¬ ∃ b : Fin j → Offer, (∀ i, sameInput (cs i) (b i)) ∧ Pin3.recovered Q (Pin3Wire.mapTrace z) b

theorem emitted (res : ExactReservations) (u : User) (k Q : ℕ) :
    prob (V2.Sound.event fun y => emittedFailure k Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q := by
  refine le_trans (prob_mono ?_) (Pin3.missing_le (Pin3Wire.swapUser u) Q)
  intro y hy
  rw [occurs] at hy ⊢
  obtain ⟨j, _, cs, ok, no⟩ := hy
  intro clean
  rw [← show Pin3Wire.mapTrace [] = [] from rfl, ← Pin3Wire.mapTrace_byteRun] at clean
  choose b same acc using fun i => toOffer res clean (cs i) (ok i)
  exact no ⟨b, same, Pin3.recoverBatch clean b acc⟩

#print axioms emitted
end V2.Campaign
