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
open V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8 V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3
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

/-- Under V2-PIN-5 Option B3, `PaymentPublic24.validate` omits the superseded `cm[9] != 0`
sentinel checks and enforces `fee_amount < VALUE_LIMIT` together with
`(fee_amount = 0) ↔ (fee_payout_token_account = 0)`. -/
def FeeChecksOk (self : PaymentPublic24) : Prop :=
  match self with
  | .PrivateTransfer p =>
    ∃ lim, aspis_statement.spend.VALUE_LIMIT = Result.ok lim ∧
      p.fee_amount < lim ∧
      ∃ z, core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
        p.fee_payout_token_account (Array.repeat 32#usize 0#u8) = Result.ok z ∧
        decide (p.fee_amount = 0#u32) = z
  | .Withdrawal p =>
    ∃ lim, aspis_statement.spend.VALUE_LIMIT = Result.ok lim ∧
      p.fee_amount < lim ∧
      ∃ z, core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
        p.fee_payout_token_account (Array.repeat 32#usize 0#u8) = Result.ok z ∧
        decide (p.fee_amount = 0#u32) = z

theorem feeChecks_of_validate {self : PaymentPublic24}
    (hval : PaymentPublic24.validate self = Result.ok (.Ok ())) :
    FeeChecksOk self := by
  cases self with
  | PrivateTransfer p =>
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
      obtain ⟨b5, _, hval⟩ := bind_result hval
      obtain ⟨_, hval⟩ := step_if_ok hval
      obtain ⟨lim, hlim, hval⟩ := bind_result hval
      by_cases hfee : p.fee_amount ≥ lim
      · rw [ite_eq_left hfee] at hval; simp at hval
      · rw [ite_eq_right hfee] at hval
        obtain ⟨b6, hb6, hval⟩ := bind_result hval
        obtain ⟨hb6f, _⟩ := step_if_err hval
        refine ⟨lim, hlim, lt_of_not_ge hfee, b6, hb6, ?_⟩
        simpa using hb6f
  | Withdrawal p =>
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
        obtain ⟨lim, hlim, hval⟩ := bind_result hval
        by_cases hlim_amt : p.amount ≥ lim
        · rw [ite_eq_left hlim_amt] at hval; simp at hval
        · rw [ite_eq_right hlim_amt] at hval
          obtain ⟨b2, _, hval⟩ := bind_result hval
          obtain ⟨_, hval⟩ := step_if_err hval
          obtain ⟨b3, _, hval⟩ := bind_result hval
          obtain ⟨_, hval⟩ := step_if_ok hval
          obtain ⟨b4, _, hval⟩ := bind_result hval
          obtain ⟨_, hval⟩ := step_if_ok hval
          obtain ⟨b5, _, hval⟩ := bind_result hval
          obtain ⟨_, hval⟩ := step_if_ok hval
          by_cases hfee : p.fee_amount ≥ lim
          · rw [ite_eq_left hfee] at hval; simp at hval
          · rw [ite_eq_right hfee] at hval
            obtain ⟨b6, hb6, hval⟩ := bind_result hval
            obtain ⟨hb6f, _⟩ := step_if_err hval
            refine ⟨lim, hlim, lt_of_not_ge hfee, b6, hb6, ?_⟩
            simpa using hb6f

theorem feeChecks_of_source {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    (src : Fwd8Param.V2.Refine.OnlineProof.Source H H pub o b s ks r) :
    FeeChecksOk pub.payment := by
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨pre, _, _, prep, _, _⟩ := src.phases
  obtain ⟨_, _, _, _, _, _, _, ⟨hst⟩⟩ :=
    Fwd8Param.V2.Refine.OnlineProof.prep_has_state_terminal H (param_sha H) pub o b s _ r.g r.p pre len prep
  rcases hst with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hterm_st, _, _, _, _, _⟩
  exact feeChecks_of_validate (validate_payment_of_terminal hterm_st)

/-! Option B3 replacement for `V2.Campaign.Pin3.accepts` / `Pin3.recoverBatch`:
under V2-PIN-5 `AspisV2/Funs.lean` (`323ccaad`), `PaymentPublic24.validate` omits
the superseded `cm[9] != 0` checks (`V2Model.NonEmptySentinel`) and instead
enforces `fee_amount < VALUE_LIMIT` and `(fee_amount = 0) ↔ (fee_payout_token_account = 0)`.
`Pin3.acceptedAt`, `Pin3.covered`, `Pin3.missing_le`, `Pin3.runBatch`, and
`Pin3.runCost` remain valid without `NonEmptySentinel`. -/

def acceptsB3 (Q : ℕ) (z : Exchange.Trace) (a : Offer) :=
  Pin3.acceptedAt v2EquivF_comp v2Geometry v2Packing_comp v2ScaledLayout
    a.pay a.env a.proof a.claims a.order a.counters Q z

theorem pin3_acceptedAt_dec (Q : ℕ) (z : Exchange.Trace) (a : Offer) :
    acceptsB3 Q z a =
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

private theorem matchesInput_scaled_byte_b3
    (T : Messages M F G) (w : Coins v2Geometry Record.excluded)
    (lv : Leaves Exchange.Bytes) (dl : DecodedLeaves) (rc : ExtractedTranscript)
    (hb : ∀ c j, dl.baseWord c j = (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).1 j)
    (hm : ∀ c, (dl.maskWord c).toF = (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).2)
    (hh : ∀ c j, (dl.helperWord c j).toF = (v2ScaledLayout.c2 c.1 (lv.second c.1) c.2 j))
    (hv : ∀ u, (dl.Vword u).toG = v2ScaledLayout.fold u.1 (lv.folded u.1) u.2)
    (hf : ∀ t, (rc.finalCoeff t).toG = T.final t)
    (hg : ∀ j, (rc.gCoeff j).toG = (w .affineBatch : Coeff G) j)
    (ha0 : rc.alpha0.toG = (w .fold₀ : G))
    (ha1 : rc.alpha1.toG = (w .fold₁ : G)) :
    MatchesInput v2Geometry (scaledFill v2ScaledLayout T lv) w
      ⟨dl.baseWord, dl.maskWord, dl.helperWord, dl.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩ :=
  ⟨hb, hm, hh, hv, hf, hg, ha0, ha1⟩

private theorem readD1M_eq_dense_of_b3
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (hG : RealizesGeometry2 v2Geometry tableA tableB)
    (idx : ByteTraceIndex) (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops) (scan : Scan)
    (T : Messages M F G) (w : Coins v2Geometry Record.excluded)
    (rc : ExtractedTranscript)
    (hrc : (replayByteTranscriptM idx.fwd (Exchange.Strict.Run.publicBytes p env) x claims stops).val = some rc)
    (lv : Leaves Exchange.Bytes) (hlv : (recoverLeavesV2M idx.merkle rc.roots).val = lv)
    (dl : DecodedLeaves) (hdl : (decodeLeavesV3M tableA tableB lv).val = dl)
    (hI : MatchesInput v2Geometry T w
      ⟨dl.baseWord, dl.maskWord, dl.helperWord, dl.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩) :
    (readD1M tableA tableB idx p env x claims stops scan).val =
      (Dense.readSolved (Dense.Metered.data v2Geometry T w Payment.perm
        (Payment.relation p.toStatement v2Geometry)) scan).1 := by
  unfold readD1M
  rw [Cost.CostM.bind_val, hrc]
  dsimp only
  rw [Cost.CostM.bind_val, Cost.CostM.bind_val, hlv, hdl]
  exact recoverD1M_eq_dense_run hG hI p.toStatement scan

def recoveredB3 {j : ℕ} (Q : ℕ) (z : Exchange.Trace) (b : Fin j → Offer) :=
  (∀ i, acceptsB3 Q z (b i) ∧
    ∃ w, (Pin3.runBatch z b).val i = some w ∧ V2Model.D1AirRelation (b i).pay.toStatement v2Geometry w ∧
      SpendHolds (b i).pay w) ∧
  (Pin3.runBatch z b).cost.total ≤ 5912 * Q + 99014419355 * j

set_option maxHeartbeats 800000 in
theorem recoverBatchB3 {j Q : ℕ} {u : User} {z : Exchange.Trace}
    (clean : Pin3.covered u Q z) (b : Fin j → Offer) (ha : ∀ i, acceptsB3 Q z (b i)) :
    recoveredB3 Q z b := by
  obtain ⟨g, ⟨v⟩, hg⟩ := clean
  have wholeBatch := ha
  simp only [acceptsB3, Pin3.acceptedAt, forall_and] at ha
  obtain ⟨valid, hall⟩ := ha
  choose l rec ok leaves ac using hall
  let a := fun i => Online.attempt v2EquivF_comp v2Geometry v2Packing_comp z (rec i) (ok i) (leaves i)
  let sub := fun i => Strict.submission v2Geometry (scaledClaim v2Geometry v2ScaledLayout z (a i)) v (b i).pay.toStatement
  have solved : ∀ i, RO.Paths v2Geometry Record.excluded (a i).w v2ScaledLayout.pathsLayout
      (sub i).roots (a i).leaves g ∧
      ∃ vv, Solution v2Geometry (Payment.Pin3.completeAir (b i).pay.toStatement v2Geometry) Record.excluded
        (scaledCompleted v2Geometry v2ScaledLayout (sub i)) (a i).w vv := by
    intro i
    obtain ⟨parsed, scan, nodes, _, _, air⟩ := ac i
    exact (Pin3.runExtract v2Geometry (packing := v2Packing_comp) (scan := v2Scan) («L» := v2ScaledLayout)
      v2ScaledLayout_paths v2Codes (fun _ => rfl) v hg ((Payment.validated _ _).mp (valid i)).1
      (a i) _ _ _ _ parsed (Online.execution v2EquivF_comp v2Geometry v2Packing_comp z (rec i) (ok i) (leaves i))
      scan nodes air).2
  refine ⟨fun i => ⟨wholeBatch i, ?_⟩, by rw [← lift_length v]; exact Pin3.runCost z b⟩
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (ac i).1
  obtain ⟨rc, replay, roots, fin, coeff, a0, a1, hp1, hp2, hp3, hl1, hl2, hl3⟩ :=
    replayByteTranscriptM_matches_online z (rec i) (ok i) (leaves i) (b i).pay (b i).env
      (b i).proof (b i).claims (b i).counters d hd v
  have lookup : (recoverLeavesV2M (indexByteTraceM z).val.merkle rc.roots).val =
      RO.complete v2ScaledLayout.pathsLayout (sub i).roots := by
    rw [roots]
    exact indexByteTraceM_recoverLeaves_eq_complete v hg (Run.script (rec i))
      hp1 hp2 hp3 hl1 hl2 hl3 (sub i).w (sub i).leaves (solved i).1
  let lv := RO.complete v2ScaledLayout.pathsLayout (sub i).roots
  obtain ⟨h1,h2,h3,h4⟩ := decodeLeavesV3M_eq_v2ScaledLayout lv
  have hI := matchesInput_scaled_byte_b3 (sub i).messages (sub i).w lv
    (decodeLeavesV3M v2TableA v2TableB lv).val rc h1 h2 h3 h4 fin coeff a0 a1
  have heq : (Pin3.runBatch z b).val i = (Dense.readSolved
      (Dense.Metered.data v2Geometry (scaledFill v2ScaledLayout (sub i).messages lv) (sub i).w
        Payment.perm (Payment.relation (b i).pay.toStatement v2Geometry)) v2Scan).1 := by
    rw [Pin3.runBatch, Cost.CostM.bind_val, Cost.CostM.tabM_val]
    exact readD1M_eq_dense_of_b3 v2TableA v2TableB v2Geometry_realizes
      (indexByteTraceM z).val (b i).pay (b i).env (b i).proof (b i).claims (b i).counters v2Scan
      (scaledFill v2ScaledLayout (sub i).messages lv) (sub i).w rc replay lv lookup
      (decodeLeavesV3M v2TableA v2TableB lv).val rfl hI
  obtain ⟨vv, hv⟩ := (solved i).2
  obtain ⟨w, eq, hw, _⟩ := Dense.extract_d1 (Payment.Pin3.completeAir (b i).pay.toStatement v2Geometry)
    (Dense.Metered.agreement v2Geometry _ (a i).w Payment.perm (Payment.relation (b i).pay.toStatement v2Geometry))
    v2Codes (Payment.Pin3.layout (b i).pay.toStatement v2Geometry (Payment.Pin3.completeAir (b i).pay.toStatement v2Geometry)) v2Scan hv
  exact ⟨w, heq.trans eq, Payment.Pin3.extractTrace hw,
    Payment.spendD1 v2Geometry w (b i).pay (valid i) (Payment.Pin3.prior hw)⟩

theorem toOffer {Q : ℕ} {u : User} {z : Exchange.Trace} (res : ExactReservations)
    (clean : Pin3.covered u Q (Pin3Wire.mapTrace z)) (c : Call) (ok : returned z c) :
    ∃ a, sameInput c a ∧ acceptsB3 Q (Pin3Wire.mapTrace z) a := by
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
  refine ⟨⟨c.pay,c.env,Pin3Wire.swapMagic (bytes c.proof.val),r.claims,r.lines,st⟩,
    ⟨rfl,rfl,rfl,hints_swapMagic_fwd (Fwd8Param.V2.Refine.OnlineProof.source_geometry H src).2⟩, ?_⟩
  rw [pin3_acceptedAt_dec]
  exact ⟨val,lt,rec,succ,leaves,acc⟩

def emittedFailure (k Q : ℕ) (z : Exchange.Trace) :=
  ∃ j ≤ k, ∃ cs : Fin j → Call, (∀ i, returned z (cs i)) ∧
    ¬ ∃ b : Fin j → Offer, (∀ i, sameInput (cs i) (b i)) ∧ recoveredB3 Q (Pin3Wire.mapTrace z) b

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
  exact no ⟨b, same, recoverBatchB3 clean b acc⟩

#print axioms feeChecks_of_validate
#print axioms feeChecks_of_source
#print axioms recoverBatchB3
#print axioms emitted
end V2.Campaign
