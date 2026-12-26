import front.Example
import b3witness.FixtureCert

noncomputable section
namespace V2Model.D1Route.Concrete
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP
open V2.Sound.IOP.Payment V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.SimSound3 V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost2.Security V2.Cost3
open V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3.Campaign.Seeded.Online.Wire (PublicPayment statement)
open ExternalCert PathModel V2Model.D1Route.Campaign V2Model.D1Inst V2Model.D1Inst.Chain
open V2Model.B3Witness.FixtureCert
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

attribute [local irreducible] W.proofBytes T.proofBytes W.frozenLog T.frozenLog
  W.wTraceLog T.wTraceLog

private theorem m_ne {a b : ℕ} (h : a % V2.Sound.p ≠ b % V2.Sound.p) : (a : M) ≠ (b : M) := by
  intro eq
  have hv := congrArg ZMod.val eq
  simp only [ZMod.val_natCast] at hv
  exact h hv

private def zeroDig : Payment.Digest := fun _ => 0

/-- Reference two-key vector matching `keys 0` on slot 0 and `0` on slot 1.
All `p^10` key vectors `x : Keys 2` with `x 0 = keys 0` satisfy `GoodKey`
(including `x ≠ keys2`). -/
def keys2 : Keys 2 := fun j => if j = 0 then keys 0 else 0

/-- A valid public withdrawal whose change commitment has zero limb 9,
so `GoodKey` fails when `x 0 ≠ keys 0`. -/
def offKeyPay (x : Keys 2) : Payment.Public where
  transfer := false
  asset := 77
  fee := 0
  amount := 10
  anchor := zeroDig
  nullifier := nf (joinInput (x 0) inputSalt)
  recipient := zeroDig
  change := zeroDig
  nextRoot := merklePathFold modelPoseidon24Ops.nodeCompress zeroDig 20
    (fun i => (false, Payment.emptyAt i.val))
  appendIndex := 0
  frontier := Payment.emptyAt
  after i := if i = 0 then zeroDig else Payment.emptyAt i
  pool := fun _ => 65
  domain := fun _ => 85
  payout := 0
  destination := fun _ => 136
  livePool := fun _ => 65
  liveDomain := fun _ => 85
  sequenceNumber := 0
  next := 1
  current := Payment.emptyAt 20

theorem offKeyPay_valid (x : Keys 2) : Payment.validPublic (offKeyPay x) := by
  have nz (a : Fin 256) (ha : a ≠ 0) : (fun _ : Fin 32 => a) ≠ 0 :=
    fun e => ha (congrFun e 0)
  refine ⟨⟨nz 65 (by decide), nz 85 (by decide), ?_, iff_of_true rfl rfl,
    fun _ => ⟨?_, ?_, nz 136 (by decide)⟩⟩, ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩,
    ⟨?_, fun _ => rfl, fun _ _ _ => rfl⟩, ⟨?_, ?_, ?_⟩⟩
  · change (0 : M).val < 2^30; decide
  · change 0 < (10 : M).val; decide
  · change (10 : M).val < 2^30; decide
  · exact Nat.zero_lt_succ _
  · intro j _ hj
    have hz : Payment.carry (offKeyPay x).toStatement = 0 := by
      change ((List.range 20).find? fun j => !(Nat.testBit 0 j)).getD 20 = 0
      decide
    rw [hz] at hj
    change (if j = 0 then zeroDig else Payment.emptyAt j) =
      if _ then Payment.emptyAt j else Payment.emptyAt j
    rw [ite_self]; exact ite_eq_right hj
  · exact Nat.zero_le _
  · change 1 ≤ 2^20; decide
  · exact fun h => (Nat.one_ne_zero h).elim
  · intro j _ hj
    have ne : j ≠ 0 := by
      intro eq; subst j
      change Nat.testBit 1 0 = false at hj; revert hj; decide
    exact ite_eq_right ne

def offKeyReq (x : Keys 2) : PublicPayment :=
  ⟨offKeyPay x, offKeyPay_valid x, ⟨1, fun _ => 187, ⟨0, by decide⟩⟩, fun _ => 0⟩

/-- Honest withdrawal replay matching `W.request` public bytes, with empty proof bytes
so `runBatch` deterministically returns `none` while `select` loads `W.wTraceLog`. -/
def honestOffer : Offer :=
  ⟨W.request.data, W.request.envelope, [], [], fun _ => 0, ⟨fun _ => 0, 0⟩⟩

/-- Fresh adversarial transfer submission with distinct public bytes from `W.request`. -/
def advOffer : Offer :=
  ⟨T.request.data, T.request.envelope, [], [], fun _ => 0, ⟨fun _ => 0, 0⟩⟩

def spendNote : Note 2 := ⟨.external inputSalt, 0, .deposit 0 3 0⟩
def delivered2 : Note 2 := ⟨.external (dig recExt), 0, .transferRecipient 0⟩
def original2 : Note 2 := ⟨.deposit 3 0, 0, .deposit 0 3 0⟩

/-- Non-degenerate fixture: `h = 2` honest keys (slot 0 matched to `W.request`, slot 1
unconstrained so `p^10` distinct key vectors `x ≠ keys2` satisfy `GoodKey`),
`n = 1` honest withdrawal (`W.request`), `r = 1` external SHA-256 query, `k = 2`
submitted offers (honest replay + fresh adversarial transfer submission), and an
external transfer (`extSpend`) plus deposit in the pool ledger. -/
def nondegGame : Game d1 Unit Unit 2 1 1 2 where
  start := Unit
  initialView _ := ()
  wallet x _ := if x 0 = keys 0 then W.request else offKeyReq x
  spend _ _ := spendNote
  recipient _ := false
  plaintext _ _ := []
  strategy _ := .ask [] fun _ => .pay () fun _ _ => .done (PMF.pure ())
  submit _ _ _ i := if i = 0 then honestOffer else advOffer
  accept := V2.Campaign.Pin3.accepts 1
  inventory x _ := if x 0 = keys 0 then [delivered2, original2] else []
  serial x _ := by
    by_cases hx : x 0 = keys 0
    · simp only [hx, ↓reduceIte, spendNote, Note.input, Path.salt]
      have h := (D1Inst.good false).1.1.nullifierEq
      rw [(D1Inst.good false).2.1, (D1Inst.good false).2.2] at h
      have hnf : (D1Inst.entry false).pub.nullifier = W.request.data.nullifier :=
        Bridge.entry_nullifier W.offer (D1Inst.trace false)
      rw [hnf] at h
      exact (modelPoseidon24Ops_nullifier_eq (keys 0) inputSalt).symm.trans h.symm
    · simp only [hx, ↓reduceIte, spendNote, Note.input, Path.salt, offKeyReq, offKeyPay]
  limit := by decide

abbrev NG := nondegGame
abbrev NZ := Redirect3.Sample 2 1 1

theorem wInOpening_digest :
    (Opening.mk (keys 0) inputSalt 1000 77).digest = dig wInCM := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((1000 : ℕ) : M) 77 inputSalt = _
  rw [pkEq, inSaltEq]
  exact wInCMEq

private theorem extInput_digest :
    (Campaign.input extSpend).digest = dig extInCM := by
  change inputCommitment24 modelPoseidon24Ops extSpend.pub extSpend.wit = dig extInCM
  exact extInputCM

private theorem nf_recExt_eq :
    nf (joinInput (keys 0) (dig recExt)) = dig nfRecExt := by
  change modelPoseidon24Ops.nullifierHash (dig sk) (dig recExt) = dig nfRecExt
  exact nfRecExtEq

private theorem nf_dep_eq :
    nf (joinInput (keys 0) (v2FaerieSaltSpec.depositSalt 3 0)) = dig nfA := by
  rw [Chain.depEq]
  change modelPoseidon24Ops.nullifierHash (dig sk) (dig dep) = dig nfA
  exact Chain.nfAEq

theorem goodKey_iff (x : Keys 2) :
    GoodKey NG (fun _ _ => 1000) x ↔ x 0 = keys 0 := by
  constructor
  · intro hg
    by_contra hne
    have h := (hg ()).2.1
    simp only [NG, nondegGame, hne, ↓reduceIte, offKeyReq, offKeyPay, NonEmptySentinel,
      zeroDig] at h
    exact h rfl
  · intro hx _
    simp only [NG, nondegGame, hx, ↓reduceIte, spendNote, Path.salt]
    refine ⟨?_, ?_, fun h => absurd h (by decide)⟩
    · change NonEmptySentinel (Opening.mk (keys 0) inputSalt 1000 77).digest
      rw [wInOpening_digest]
      exact m_ne (by decide)
    · exact m_ne (by decide)

/-- Distinct key vectors `x ≠ keys2` satisfy `GoodKey` on `NG` (slot 1 is unconstrained). -/
theorem goodKey_off_keys_enabled :
    ∃ x : Keys 2, x ≠ keys2 ∧ GoodKey NG (fun _ _ => 1000) x := by
  let x : Keys 2 := fun j => if j = 0 then keys 0 else (fun _ => 1)
  refine ⟨x, ?_, (goodKey_iff x).mpr rfl⟩
  intro eq
  have h1 : x 1 0 = keys2 1 0 := congrFun (congrFun eq 1) 0
  change (1 : M) = 0 at h1
  exact one_ne_zero h1

private def wWitnessAt (p : PublicPayment) (h : p = W.request) :
    V2.ZK3.Campaign.Seeded.Online.Witness (statement p) :=
  h ▸ W.honest ()

private theorem wWitnessAt_geom (p : PublicPayment) (h : p = W.request) :
    (wWitnessAt p h).1 = v2Geometry := by
  subst h; rfl

private theorem wWitnessAt_link (p : PublicPayment) (h : p = W.request) :
    V2.Redirect.opening (wWitnessAt p h).2.1.val = joinInput (keys 0) inputSalt := by
  subst h; exact D1Inst.openingEq false

private theorem wWitnessAt_input (p : PublicPayment) (h : p = W.request) :
    Bridge.cellM (wWitnessAt p h).2.1.val 44 6 = ((1000 : ℕ) : M) := by
  subst h
  change Bridge.cellM (D1Inst.trace false) 44 6 = ((1000 : ℕ) : M)
  rw [D1Inst.absorb false (by decide) (by decide) (by decide)]
  rfl

private theorem wWitnessAt_masked (p : PublicPayment) (h : p = W.request) :
    V2.ZK3.Campaign.Seeded.Online.Wire.Joint.IsRealMasked v2EquivF_comp (statement p)
      (V2.ZK3.Campaign.Seeded.Online.Wire.Attempted.coeffWitness (wWitnessAt p h).2.1.val)
      (V2.Helper3.rustActOf (statement p).statement
        (V2.ZK3.Campaign.Seeded.Online.Wire.Attempted.coeffWitness (wWitnessAt p h).2.1.val))
      (wWitnessAt p h).2.2.2 := by
  subst h; exact (W.real ()).1

def nondegWallet : Wallet NG where
  verifier := rfl
  value _ _ := 1000
  data x hx _ := wWitnessAt (NG.wallet x ()) (ite_eq_left ((goodKey_iff x).mp hx))
  geom x hx _ := wWitnessAt_geom _ _
  link x hx _ := by
    have hEq : x 0 = keys 0 := (goodKey_iff x).mp hx
    exact (wWitnessAt_link _ _).trans (by
      change joinInput (keys 0) inputSalt = joinInput (x 0) inputSalt
      rw [hEq])
  input x hx _ := wWitnessAt_input _ _
  seeds x hx := W.productLaw _ 1
  entropy x hx := rfl
  masked x hx _ := wWitnessAt_masked _ _

abbrev NW := nondegWallet

theorem ext_ne_w_nf : extSpend.pub.nullifier ≠ (D1Inst.entry false).pub.nullifier := by
  have hnf : (D1Inst.entry false).pub.nullifier = W.offer.pay.nullifier :=
    Bridge.entry_nullifier W.offer (D1Inst.trace false)
  rw [hnf]
  intro eq
  exact m_ne (by decide) (congrFun eq 0)

def nondegPool : Pin.Pool NG where
  deposits x _ := if x 0 = keys 0 then [Chain.deposit] else []
  positions x _ := by
    by_cases hx : x 0 = keys 0
    · simp only [hx, ↓reduceIte]; exact Chain.positions
    · simp only [hx, ↓reduceIte]; exact ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  slots x _ := if x 0 = keys 0 then [.inl extSpend, .inl (D1Inst.entry false)] else []
  prior x _ e he := by
    by_cases hx : x 0 = keys 0
    · simp only [hx, ↓reduceIte, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact extSpendValid
      · exact (D1Inst.good false).1
    · simp [hx] at he
  accepted x _ i hi := by
    by_cases hx : x 0 = keys 0 <;> simp [hx] at hi
  markers x _ := by
    by_cases hx : x 0 = keys 0
    · simp only [hx, ↓reduceIte, List.map_cons, List.map_nil, Pin.serialOf]
      exact List.nodup_cons.mpr ⟨fun h => ext_ne_w_nf (List.mem_singleton.mp h),
        List.nodup_singleton _⟩
    · simp [hx]

abbrev NB := nondegPool

def nondegSource : Source 2 Unit where
  outs _ _ := ⟨Bridge.rowDigest W.wTraceLog 492 0, zeroDigest24, 263, 700⟩
  saved _ _ := W.wTraceLog
  inventory x _ :=
    if x 0 = keys 0 then
      [(delivered2, extSpend.wit.recipientOwner), (original2, Chain.deposit.owner)]
    else []

abbrev NS := nondegSource

private theorem wEntry_eq :
    D1Inst.entry false =
      ⟨Bridge.publicPaymentOfValidated W.offer.pay W.offer.pay.toStatement W.structural.2.2.2.1,
       Bridge.readRows W.offer.pay.toStatement (D1Inst.trace false)⟩ := by
  change Bridge.extractEntry W.offer (D1Inst.trace false) = _
  rw [Bridge.extractEntry, dite_eq_left ⟨W.structural.2.2.2.1, D1Inst.air false⟩]

private theorem wChange_matches :
    W.request.data.change =
      modelPoseidon24Ops.noteCommitment (Bridge.rowDigest W.wTraceLog 492 0)
        ((263 : ℕ) : M) 77 (d1 false (keys 0) inputSalt) := by
  have hg := D1Inst.good false
  have hChg := hg.1.1.changeEq
  have hSalt := hg.1.2.1
  have hVal : (D1Inst.entry false).wit.changeValue = 263 := by
    rw [wEntry_eq]
    change Bridge.rowAmount (Bridge.cellM (D1Inst.trace false) 508 6) = 263
    rw [D1Inst.absorb false (by decide) (by decide) (by decide)]
    apply Fin.ext
    change ((263 : M).val % 2^30) = 263
    decide
  have hOwn : (D1Inst.entry false).wit.changeOwner = Bridge.rowDigest W.wTraceLog 492 0 := by
    rw [wEntry_eq]; rfl
  have hPubChg : (D1Inst.entry false).pub.changeCommitment = W.request.data.change := by
    rw [wEntry_eq]; rfl
  have hAsset : (D1Inst.entry false).pub.assetId = 77 := by
    rw [wEntry_eq]; rfl
  rw [hPubChg, changeCommitment24, hOwn, hVal, hAsset, hSalt, hg.2.1, hg.2.2] at hChg
  exact hChg

private theorem nondeg_eval_menu (x : Keys 2) :
    eval (menu NG NW NS.outs x) =
      ((initial NG x, owner ∘ x, intended NG NW x),
        2 + work (forest (paths NG x)) + 10 * Fintype.card Unit) := by
  obtain ⟨valid, keysEq, paid⟩ := build x (paths NG x)
  have hit : (initial NG x).read (NG.spend x ()).path = (NG.spend x ()).path.salt d1 x := by
    apply valid
    rw [keysEq]
    exact root_mem (List.mem_map.mpr ⟨(), by simp, rfl⟩)
  have each : ∀ i : Unit, eval (item NG NW NS.outs x (owner ∘ x) (initial NG x) i) =
      (intended NG NW x i, 10) := by
    intro i; cases i
    by_cases hx : x 0 = keys 0
    · let b := NG.spend x ()
      let a := (NG.wallet x ()).data
      let o := NS.outs x ()
      let s := b.path.salt d1 x
      let ch := modelPoseidon24Ops.noteCommitment o.changeOwner o.change.val a.asset (d1 false (x b.key) s)
      let recp := modelPoseidon24Ops.noteCommitment o.recipientOwner o.amount.val a.asset (d1 true (x b.key) s)
      have hchg : a.change = ch := by
        simp only [a, NG, nondegGame, hx, ↓reduceIte, o, NS, nondegSource, b, spendNote, Path.salt, s, ch]
        exact wChange_matches
      have hnottr : ¬ a.transfer = true := by
        simp only [a, NG, nondegGame, hx, ↓reduceIte]
        decide
      have eq : (safe NG NW x () ∧ nf (b.input d1 x) = a.nullifier ∧ a.change = ch ∧
          (a.transfer = true → a.recipient = recp)) ↔ safe NG NW x () :=
        ⟨And.left, fun h => ⟨h, NG.serial x (), hchg, fun ht => absurd ht hnottr⟩⟩
      simp only [item, hit]
      change (Item.mk (answer NG x ()) (truth (safe NG NW x () ∧ nf (b.input d1 x) = a.nullifier ∧
        a.change = ch ∧ (a.transfer = true → a.recipient = recp))), 10) = _
      simp only [eq, intended]
    · have hNotSafe : ¬ safe NG NW x () := by
        intro hs
        have h := hs.2.1
        simp only [NG, nondegGame, hx, ↓reduceIte, offKeyReq, offKeyPay, NonEmptySentinel,
          zeroDig] at h
        exact h rfl
      simp only [item, hit]
      change (Item.mk (answer NG x ()) (truth (safe NG NW x () ∧ _)), 10) = _
      simp only [hNotSafe, false_and, intended, truth, decide_false]
  have tabulated := eval_tab _ _ _ each
  have own := eval_vector (fun j => account (x j)) (owner ∘ x) 1 (fun _ => rfl)
  simp only [menu, eval_bind, own]
  simp only [initial] at tabulated
  simp only [eval_pure, paid, Nat.one_mul, Nat.add_zero, Nat.add_assoc]
  erw [tabulated]
  rfl

attribute [local irreducible] modelPoseidon24Ops FG.d1

private theorem wWitnessAt_val (p : PublicPayment) (h : p = W.request) :
    (wWitnessAt p h).2.1.val = W.wTraceLog := by
  subst h; rfl

private theorem nondeg_saved : Saved NG NW NS.saved := by
  intro x hx i
  cases i
  exact (wWitnessAt_val (NG.wallet x ()) (ite_eq_left ((goodKey_iff x).mp hx))).symm

private theorem owned_pair {h : ℕ} (f : Fin h → Key) (a b : Note h) (ka kb : Key)
    (ha : f a.key = ka) (hb : f b.key = kb) :
    owned f [(a, ka), (b, kb)] = [a, b] := by
  simp [owned, ha, hb]

private theorem nondeg_inventory (x : Keys 2) (v : View Unit) :
    owned (owner ∘ x) (NS.inventory x v) = NG.inventory x v := by
  by_cases hx : x 0 = keys 0
  · simp only [NS, nondegSource, NG, nondegGame, hx, ↓reduceIte]
    exact owned_pair (owner ∘ x) delivered2 original2
      extSpend.wit.recipientOwner Chain.deposit.owner
      (by change owner (x 0) = _; rw [hx]; exact extRecipientOwnerEq.symm)
      (by change owner (x 0) = _; rw [hx]; exact pkEq)
  · simp [NS, nondegSource, NG, nondegGame, owned, hx]

theorem nondeg_front_eq (z : NZ) :
    runFront NG NW NB NS z = expected NG NW NB z := by
  have d := deposits _ (NB.positions z.1 (view NG (recovery NG NW) z))
  have m := nondeg_eval_menu z.1
  have b := eval_batch NG NW NS.saved nondeg_saved z
  have sim := simulate_eq (plan NG z.1) z.2
  have v : ((Live.sim (plan NG z.1).family (plan NG z.1).client z.2).tr_ask,
      (Live.sim (plan NG z.1).family (plan NG z.1).client z.2).qs) =
      view NG (recovery NG NW) z := rfl
  obtain ⟨correct, keysEq, _⟩ := build z.1 (paths NG z.1)
  have gatherEq := gather_spec z.1 (initial NG z.1) correct (frame NG NW NB z).wanted
  have st : 2 + work (forest (paths NG z.1)) + 10 * Fintype.card Unit +
      3 * (NB.deposits z.1 (view NG (recovery NG NW) z)).length +
      (eval (gather z.1 (initial NG z.1) (frame NG NW NB z).wanted)).2 =
      setup NG NW NB z := by
    have pay := gatherEq.2
    change (initial NG z.1).keys = _ at keysEq
    rw [keysEq] at pay
    unfold setup prefixWork
    rw [← pay]
    change _ = 2 + 10 * Fintype.card Unit + 3 * (NB.deposits z.1 (view NG (recovery NG NW) z)).length + _
    omega
  simp only [runFront, m, client_eq, allowed_eq, sim, v, b, d, nondeg_inventory, combine_eq,
    st, gatherEq.1]
  rfl

private theorem nondeg_exact_out {β : Type} (f : Step 2 2 β) (z : NZ) :
    (actual NG NW NB NS f z).1 = result NG NW NB f z := by
  simp only [actual, nondeg_front_eq, expected, invoke, result, eval_execute,
    show (frame NG NW NB z).keys = z.1 from rfl]

private theorem checkFormatM_nil (pub : Bytes) : (checkFormatM pub []).val = false := by
  unfold checkFormatM
  simp [bind_val]

private theorem replayByteTranscriptM_nil (fwd : ByteTrie RO.Digest) (pub claims : Bytes)
    (stops : Exchange.Strict.Sequential.Stops) :
    (replayByteTranscriptM fwd pub [] claims stops).val = none := by
  unfold replayByteTranscriptM
  rw [bind_val, checkFormatM_nil]
  rfl

/-- Any offer with empty proof bytes fails `checkFormatM` and causes `runBatch` to return `none`. -/
theorem runBatch_empty_proof {j : ℕ} (tr : Trace) (offers : Fin j → Offer) (i : Fin j)
    (hemp : (offers i).proof = []) :
    (V2.Campaign.Pin3.runBatch tr offers).val i = none := by
  unfold V2.Campaign.Pin3.runBatch
  rw [bind_val, tabM_val]
  dsimp only
  unfold readD1M
  rw [hemp, bind_val, replayByteTranscriptM_nil]
  rfl

theorem nondeg_answers_none (z : NZ) (i : Fin 2) :
    Redirect3.answers NG (recovery NG NW) z i = none := by
  change ((V2.Campaign.Pin3.runBatch
    (Live.sim (plan NG z.1).family (plan NG z.1).client z.2).tr_pure_final
    ((plan NG z.1).submit (view NG (recovery NG NW) z))).val i).map V2.Redirect.opening = none
  have hemp : ((plan NG z.1).submit (view NG (recovery NG NW) z) i).proof = [] := by
    fin_cases i <;> rfl
  rw [runBatch_empty_proof _ _ i hemp]
  rfl

theorem nondeg_view_shape (z : NZ) :
    (∃ d, (view NG (recovery NG NW) z).1 = [([], d)]) ∧
    (view NG (recovery NG NW) z).2 = [()] := by
  change (∃ d, (execSim v2EquivF_comp (plan NG z.1).family (plan NG z.1).client z.2.1 _ le_rfl z.2.2
      [] (fun _ => none) [] [] []).tr_ask = [([], d)]) ∧
    (execSim v2EquivF_comp (plan NG z.1).family (plan NG z.1).client z.2.1 _ le_rfl z.2.2
      [] (fun _ => none) [] [] []).qs = [()]
  simp only [plan, NG, nondegGame, Redirect3.compile, execSim]
  cases (z.2.1 0).1 with
  | inr _ => exact ⟨⟨_, rfl⟩, rfl⟩
  | inl t =>
    obtain ⟨rs, z0, b, y⟩ := t
    dsimp only
    split <;> exact ⟨⟨_, rfl⟩, rfl⟩

theorem nondeg_qs (z : NZ) : (view NG (recovery NG NW) z).2 = [()] :=
  (nondeg_view_shape z).2

theorem nondeg_targets_keys (x : Keys 2) (hx : x 0 = keys 0) (sw : Live.Tape 1 1) :
    targets NG x (view NG (recovery NG NW) (x, sw)) =
      [spendNote, delivered2, original2] := by
  unfold targets
  rw [nondeg_qs]
  simp [NG, nondegGame, hx]

theorem nondeg_prefixWork_le (z : NZ) : prefixWork NG NW NB z ≤ 3 := by
  unfold prefixWork
  have hpaths : paths NG z.1 = [spendNote.path] := by
    unfold paths
    have hu : (Finset.univ : Finset Unit).toList = [()] := by
      have : (Finset.univ : Finset Unit) = {()} := by ext u; cases u; simp
      rw [this]; exact Finset.toList_singleton ()
    rw [hu]; rfl
  by_cases hx : z.1 0 = keys 0
  · rcases z with ⟨x, sw⟩; dsimp only at hx
    have ht : (frame NG NW NB (x, sw)).wanted = [spendNote, delivered2, original2] :=
      nondeg_targets_keys x hx sw
    rw [ht, hpaths]
    have hset : forest ([spendNote, delivered2, original2].map Note.path) ∪ forest [spendNote.path] =
        {spendNote.path, delivered2.path, original2.path} := by
      ext p
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, forest,
        List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.biUnion_insert, Finset.biUnion_empty, Finset.union_empty,
        nodes, spendNote, delivered2, original2]
      tauto
    rw [hset]
    have h1 : spendNote.path ≠ delivered2.path := by
      intro eq
      have h0 := congrFun (Path.external.inj eq) 0
      rw [inSaltEq] at h0
      exact m_ne (by decide) h0
    have h2 : spendNote.path ≠ original2.path := by
      intro eq; cases eq
    have h3 : delivered2.path ≠ original2.path := by
      intro eq; cases eq
    simp [work, Finset.sum_insert, weight, spendNote, delivered2, original2]
  · have ht : (frame NG NW NB z).wanted = [spendNote] := by
      change targets NG z.1 (view NG (recovery NG NW) z) = _
      unfold targets
      rw [nondeg_qs]
      simp [NG, nondegGame, hx]
    rw [ht, hpaths]
    have hset : forest ([spendNote].map Note.path) ∪ forest [spendNote.path] = {spendNote.path} := by
      ext p; simp [forest, nodes, spendNote]
    rw [hset]
    simp [work, weight, spendNote]

theorem nondeg_sizes : Sizes NG NW NB 1 1 3 1 3 := by
  refine ⟨?_, by decide, ?_, nondeg_prefixWork_le, ?_, ?_⟩
  · intro z
    obtain ⟨d, hd⟩ := (nondeg_view_shape z).1
    unfold reader transcript
    rw [hd]
    simp only [List.map_cons, List.map_nil, Work.charge, Work.price, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    simp [Work.blocks]
  · intro z
    change (NB.deposits z.1 (view NG (recovery NG NW) z)).length ≤ 1
    by_cases hx : z.1 0 = keys 0 <;> simp [NB, nondegPool, hx]
  · intro z
    change (targets NG z.1 (view NG (recovery NG NW) z)).length ≤ 3
    unfold targets
    rw [nondeg_qs]
    by_cases hx : z.1 0 = keys 0 <;> simp [NG, nondegGame, hx]
  · intro z
    change ((NB.slots z.1 _).map _).length ≤ 2 + 3
    by_cases hx : z.1 0 = keys 0 <;> simp [NB, nondegPool, hx]

theorem nondeg_roles (x : Keys 2) (hx : x 0 = keys 0) (sw : Live.Tape 1 1) :
    let v := view NG (recovery NG NW) (x, sw)
    ¬ Live.fresh (plan NG x).family v ((plan NG x).submit v 0) ∧
    Live.fresh (plan NG x).family v ((plan NG x).submit v 1) ∧
    extSpend.wit.sk ≠ x 0 ∧
    extSpend.wit.recipientOwner = owner (x 0) := by
  intro v
  refine ⟨?_, ?_, by rw [hx]; exact extSpenderNe, by rw [hx]; exact extRecipientOwnerEq⟩
  · intro hfr
    apply hfr ()
    · rw [nondeg_qs]; simp
    · change publicBytes honestOffer.pay honestOffer.env =
        publicBytes (NG.wallet x ()).data (NG.wallet x ()).envelope
      simp only [NG, nondegGame, hx, ↓reduceIte]; rfl
  · intro j _ heq
    cases j
    change publicBytes advOffer.pay advOffer.env =
      publicBytes (NG.wallet x ()).data (NG.wallet x ()).envelope at heq
    simp only [NG, nondegGame, hx, ↓reduceIte] at heq
    have hnorm := normStmt_eq_of_publicBytes_eq (v₁ := advOffer.env) (v₂ := W.request.envelope)
      T.request.valid W.request.valid heq
    have ht := congrArg Payment.Statement.transfer hnorm
    exact absurd ht (by decide)

theorem rejectErased {β : Type} (law : PMF (Keys 2)) (f : Step 2 2 β) (z : NZ) (out : NZ → Option β) :
    ¬ runs NG NW NB NS law f (Live.simTapeJoint law 1 1) out
      (fun t => (finish f (start (.ready (frame NG NW NB t)))).2) := by
  intro h
  have htot := congrArg (fun p => p.2.total) (h.2 z)
  have hpw : pathWork (frame NG NW NB z) ≤ 1 := by
    by_cases hx : z.1 0 = keys 0
    · rcases z with ⟨x, sw⟩; dsimp only at hx
      have ht : (frame NG NW NB (x, sw)).wanted = [spendNote, delivered2, original2] :=
        nondeg_targets_keys x hx sw
      simp [pathWork, ht, pathCost, spendNote, delivered2, original2]
    · have ht : (frame NG NW NB z).wanted = [spendNote] := by
        change targets NG z.1 (view NG (recovery NG NW) z) = _
        unfold targets; rw [nondeg_qs]; simp [NG, nondegGame, hx]
      simp [pathWork, ht, pathCost, spendNote]
  have hfin : (finish f (start (.ready (frame NG NW NB z)))).2.total =
      pathWork (frame NG NW NB z) + (eval (f (frame NG NW NB z)
        ((frame NG NW NB z).wanted.map (resolved z.1)))).2 := by
    rw [finish_total, eval_execute]
    have h0 : (RunsMeter.start (.ready (frame NG NW NB z))).total = 0 := rfl
    rw [h0, Nat.zero_add]
    rfl
  have hact : (actual NG NW NB NS f z).2.total =
      Work.charge (reader NG NW z) + Work.charge (simulated NG z) + setup NG NW NB z +
      (eval (f (frame NG NW NB z) ((frame NG NW NB z).wanted.map (resolved z.1)))).2 +
      57 * 2 := by
    simp only [actual, nondeg_front_eq, expected, invoke, Work.Receipt.total, charge_append,
      price_calls]
    omega
  rw [hact, hfin] at htot
  omega

private theorem nonneg (t : ℕ) : (0 : ℚ) ≤ crBound t := by
  unfold crBound
  split
  · rename_i h
    have : (pM : ℚ)^10 ≤ pM^24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
    have : (0 : ℚ) ≤ pM^24 - t := by linarith
    exact le_min zero_le_one (by positivity)
  · norm_num

private theorem safeGame {β : Type} (law : PMF (Keys 2)) (f : Step 2 2 β) (win : β → Prop)
    (cost : ℕ) (curve : ℕ → ℚ) (pos : ∀ t, 0 ≤ curve t)
    (no : ∀ z pair, result NG NW NB f z = some pair → ¬ win pair) :
    CR (runs NG NW NB NS law f) win cost (inRange curve) := by
  intro μ out receipt t ran _
  have empty : success out win = fun _ => False := by
    funext z
    apply propext
    refine ⟨?_, False.elim⟩
    rintro ⟨pair, h, yes⟩
    have eq := nondeg_exact_out f z
    rw [ran.2 z] at eq
    exact no _ _ (eq.symm.trans h) yes
  rw [empty, show mass μ (fun _ => False) = 0 from by unfold mass V2.ZK.yes; simp]
  unfold inRange
  split
  · exact Rat.cast_nonneg.mpr (pos t)
  · exact zero_le_one

private theorem nondeg_disabled {β : Type} {f : Step 2 2 β} {z : NZ} (hne : z.1 0 ≠ keys 0) :
    result NG NW NB f z = none := by
  rw [result, eval_execute]
  have hnot : ¬ good NG NW z.1 := fun hg => hne ((goodKey_iff z.1).mp hg)
  simp [RunsMeter.frame, hnot]

private theorem readRows_changeSalt0 (s : Payment.Statement) (y : V2.Sound.IOP.Witness M) :
    (Bridge.readRows s y).changeSalt 0 = Bridge.cellM y 492 10 := rfl

private theorem wChangeSalt_word0 :
    (D1Inst.entry false).wit.changeSalt 0 = (1850774615 : M) := by
  have h1 : (D1Inst.entry false).wit.changeSalt 0 = Bridge.cellM (D1Inst.trace false) 492 10 := by
    rw [wEntry_eq]; exact readRows_changeSalt0 _ _
  have h2 : Bridge.cellM (D1Inst.trace false) 492 10 = (valAt false 492 10 : M) :=
    D1Inst.absorb false (by decide) (by decide) (by decide)
  have h3 : valAt false 492 10 = 1850774615 := by decide
  rw [h1, h2, h3]; exact Nat.cast_ofNat

private theorem nondeg_saltNone (z : NZ) : result NG NW NB saltStep z = none := by
  by_cases hx : z.1 0 = keys 0
  · rcases z with ⟨x, sw⟩; dsimp only at hx
    rw [result, eval_execute]
    have hg : good NG NW x := (goodKey_iff x).mpr hx
    have hen : (frame NG NW NB (x, sw)).enabled = true := decide_eq_true hg
    rw [ite_eq_left hen]
    simp only [saltStep, eval_recoverTags, reduceSalt]
    have hL : (frame NG NW NB (x, sw)).ledger = ⟨[Chain.deposit], [extSpend, D1Inst.entry false]⟩ := by
      simp [RunsMeter.frame, ledger, NB, nondegPool, entry, hx]
    rw [hL]
    have hk0 : extSpend.pub.kind = .privateTransfer := rfl
    have hk1 : (D1Inst.entry false).pub.kind = .withdrawal := by rw [wEntry_eq]; rfl
    have hfp : findPair ⟨[Chain.deposit], [extSpend, D1Inst.entry false]⟩ = none := by
      unfold findPair notes createdNotes
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, hk0, hk1, List.cons_append, List.nil_append,
        List.product]
      have s01 : Chain.deposit.salt ≠ extSpend.wit.recipientSalt := fun h =>
        m_ne (by decide) (congrFun h 0)
      have s02 : Chain.deposit.salt ≠ extSpend.wit.changeSalt := fun h =>
        m_ne (by decide) (congrFun h 0)
      have s03 : Chain.deposit.salt ≠ (D1Inst.entry false).wit.changeSalt := fun h => by
        have h0 := congrFun h 0; rw [wChangeSalt_word0] at h0; exact m_ne (by decide) h0
      have s12 : extSpend.wit.recipientSalt ≠ extSpend.wit.changeSalt := fun h =>
        m_ne (by decide) (congrFun h 0)
      have s13 : extSpend.wit.recipientSalt ≠ (D1Inst.entry false).wit.changeSalt := fun h => by
        have h0 := congrFun h 0; rw [wChangeSalt_word0] at h0; exact m_ne (by decide) h0
      have s23 : extSpend.wit.changeSalt ≠ (D1Inst.entry false).wit.changeSalt := fun h => by
        have h0 := congrFun h 0; rw [wChangeSalt_word0] at h0; exact m_ne (by decide) h0
      simp [s01, s02, s03, s12, s13, s23,
        Ne.symm s01, Ne.symm s02, Ne.symm s03, Ne.symm s12, Ne.symm s13, Ne.symm s23]
    rw [hfp]
    rfl
  · exact nondeg_disabled hx

private theorem nf_inputSalt_eq :
    nf (joinInput (keys 0) inputSalt) = W.request.data.nullifier := by
  have h := NG.serial keys2 ()
  simpa [NG, nondegGame, keys2, spendNote, Note.input, Path.salt] using h

private theorem nondeg_nullNone (z : NZ) : result NG NW NB nullStep z = none := by
  by_cases hx : z.1 0 = keys 0
  · rcases z with ⟨x, sw⟩; dsimp only at hx
    rw [result, eval_execute]
    have hg : good NG NW x := (goodKey_iff x).mpr hx
    have hen : (frame NG NW NB (x, sw)).enabled = true := decide_eq_true hg
    rw [ite_eq_left hen]
    simp only [nullStep, eval_nullSearch]
    have hc : candidatesList (frame NG NW NB (x, sw))
        ((frame NG NW NB (x, sw)).wanted.map (resolved x)) =
        [joinInput (keys 0) inputSalt, joinInput (keys 0) (dig recExt),
         joinInput (keys 0) (v2FaerieSaltSpec.depositSalt 3 0)] := by
      unfold candidatesList
      have ht : (frame NG NW NB (x, sw)).wanted = [spendNote, delivered2, original2] :=
        nondeg_targets_keys x hx sw
      have ha : (List.finRange 2).filterMap (Redirect3.answers NG (recovery NG NW) (x, sw)) = [] := by
        simp [nondeg_answers_none]
      change _ ++ (List.finRange 2).filterMap (Redirect3.answers NG (recovery NG NW) (x, sw)) = _
      rw [ht, ha, List.append_nil]
      simp [resolved, spendNote, delivered2, original2, hx]
      exact ⟨rfl, rfl, rfl⟩
    have hfk : (frame NG NW NB (x, sw)).keys = x := rfl
    rw [hfk, hc]
    have n01 : nf (joinInput (keys 0) inputSalt) ≠ nf (joinInput (keys 0) (dig recExt)) := by
      rw [nf_inputSalt_eq, nf_recExt_eq]
      intro h; exact m_ne (by decide) (congrFun h 0)
    have n02 : nf (joinInput (keys 0) inputSalt) ≠ nf (joinInput (keys 0) (v2FaerieSaltSpec.depositSalt 3 0)) := by
      rw [nf_inputSalt_eq, nf_dep_eq]
      intro h; exact m_ne (by decide) (congrFun h 0)
    have n12 : nf (joinInput (keys 0) (dig recExt)) ≠ nf (joinInput (keys 0) (v2FaerieSaltSpec.depositSalt 3 0)) := by
      rw [nf_recExt_eq, nf_dep_eq]
      intro h; exact m_ne (by decide) (congrFun h 0)
    simp [Redirect3.collision, List.product, n01, n02, n12,
      Ne.symm n01, Ne.symm n02, Ne.symm n12]
  · exact nondeg_disabled hx

private theorem extract_slot0 (x : Keys 2) (hx : x 0 = keys 0) (sw : Live.Tape 1 1) :
    (spends NG NW).extract (x, sw) 0 = D1Inst.entry false := by
  have hnotfr : ¬ Live.fresh (plan NG x).family (view NG (recovery NG NW) (x, sw))
      ((plan NG x).submit (view NG (recovery NG NW) (x, sw)) 0) :=
    (nondeg_roles x hx sw).1
  have hg : good NG NW x := (goodKey_iff x).mpr hx
  have hwit : witness NG NW x sw 0 = some W.wTraceLog := by
    change (if Live.fresh (plan NG x).family (view NG (recovery NG NW) (x, sw))
        ((plan NG x).submit (view NG (recovery NG NW) (x, sw)) 0) then _
      else if hx' : good NG NW x then _ else none) = some W.wTraceLog
    rw [ite_eq_right hnotfr, dite_eq_left hg]
    have hqs : (view NG (recovery NG NW) (x, sw)).2 = [()] := nondeg_qs (x, sw)
    change (((view NG (recovery NG NW) (x, sw)).2.find? fun j =>
      decide (publicBytes honestOffer.pay honestOffer.env =
        publicBytes (NG.wallet x j).data (NG.wallet x j).envelope)).map
      fun j => (NW.data x hg j).2.1.val) = some W.wTraceLog
    rw [hqs]
    have hit : decide (publicBytes honestOffer.pay honestOffer.env =
        publicBytes (NG.wallet x ()).data (NG.wallet x ()).envelope) = true :=
      decide_eq_true (by simp only [NG, nondegGame, hx, ↓reduceIte]; rfl)
    simp only [List.find?_cons, hit, Option.map_some]
    exact congrArg some (wWitnessAt_val (NG.wallet x ()) (ite_eq_left hx))
  change Bridge.extractEntry honestOffer ((witness NG NW x sw 0).getD (fun _ _ => 0)) = _
  rw [hwit]
  rfl

private theorem zero_not_air : ¬ D1AirRelation advOffer.pay.toStatement v2Geometry (fun _ _ => 0) := by
  intro ha
  have hv := T.structural.2.2.2.1
  have hval := Bridge.readRows_valid v2Geometry advOffer.pay advOffer.pay.toStatement (fun _ _ => 0) hv ha
  have hbal := hval.1.1.balanceEq
  have hin : (Bridge.readRows advOffer.pay.toStatement (fun _ _ => 0)).inputValue.val = 0 := by
    unfold Bridge.readRows Bridge.rowAmount Bridge.cellM
    decide
  have hfee : (Bridge.publicPaymentOfValidated advOffer.pay advOffer.pay.toStatement hv).feeAmount.val = 37 := by
    change (37 : M).val = 37
    decide
  omega

private theorem extract_slot1_input (x : Keys 2) (hx : x 0 = keys 0) (sw : Live.Tape 1 1) :
    let e := (spends NG NW).extract (x, sw) 1
    Opening.mk e.wit.sk e.wit.salt e.wit.inputValue e.pub.assetId =
      Opening.mk zeroDigest24 zeroDigest24 0 77 := by
  have hfr : Live.fresh (plan NG x).family (view NG (recovery NG NW) (x, sw))
      ((plan NG x).submit (view NG (recovery NG NW) (x, sw)) 1) :=
    (nondeg_roles x hx sw).2.1
  have hwit : witness NG NW x sw 1 = none := by
    change (if Live.fresh (plan NG x).family (view NG (recovery NG NW) (x, sw))
        ((plan NG x).submit (view NG (recovery NG NW) (x, sw)) 1) then
        (V2.Campaign.Pin3.runBatch (Live.sim (plan NG x).family (plan NG x).client sw).tr_pure_final
          ((plan NG x).submit (view NG (recovery NG NW) (x, sw)))).val 1
      else _) = none
    rw [ite_eq_left hfr]
    have hemp : ((plan NG x).submit (view NG (recovery NG NW) (x, sw)) 1).proof = [] := rfl
    exact runBatch_empty_proof _ _ 1 hemp
  change let e := Bridge.extractEntry advOffer ((witness NG NW x sw 1).getD (fun _ _ => 0))
    Opening.mk e.wit.sk e.wit.salt e.wit.inputValue e.pub.assetId = _
  rw [hwit]
  dsimp only [Option.getD]
  have hnot : ¬ (Payment.validate advOffer.pay = some advOffer.pay.toStatement ∧
      D1AirRelation advOffer.pay.toStatement v2Geometry (fun _ _ => 0)) :=
    fun h => zero_not_air h.2
  rw [Bridge.extractEntry, dite_eq_right hnot]
  rfl

private theorem unusedOpening_digest :
    (Opening.mk zeroDigest24 zeroDigest24 0 77).digest = dig unusedCM := by
  change modelPoseidon24Ops.noteCommitment (owner zeroDigest24) ((0 : ℕ) : M) 77 zeroDigest24 = _
  rw [pkZeroEq]
  exact unusedCMEq

private theorem extRecOpening_digest :
    (Opening.mk (keys 0) (dig recExt) 400 77).digest = dig extRecCM := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((400 : ℕ) : M) 77 (dig recExt) = _
  rw [pkEq]
  exact extRecCMEq

private theorem depOpening_digest :
    (Opening.mk (keys 0) (v2FaerieSaltSpec.depositSalt 3 0) 1000 77).digest = dig inputCM := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((1000 : ℕ) : M) 77
    (v2FaerieSaltSpec.depositSalt 3 0) = _
  rw [pkEq, Chain.depEq]
  exact Chain.inputCMEq

private theorem wEntry_input_eq :
    Campaign.input (D1Inst.entry false) = Opening.mk (keys 0) inputSalt 1000 77 := by
  have hg := D1Inst.good false
  have hVal : (D1Inst.entry false).wit.inputValue = 1000 := by
    rw [wEntry_eq]
    change Bridge.rowAmount (Bridge.cellM (D1Inst.trace false) 44 6) = 1000
    rw [D1Inst.absorb false (by decide) (by decide) (by decide)]
    apply Fin.ext
    change ((1000 : M).val % 2^30) = 1000
    decide
  have hAsset : (D1Inst.entry false).pub.assetId = 77 := by rw [wEntry_eq]; rfl
  unfold Campaign.input
  rw [hg.2.1, hg.2.2, hVal, hAsset]
  rfl

private theorem nondeg_bindNone (z : NZ) : result NG NW NB bindStep z = none := by
  by_cases hx : z.1 0 = keys 0
  · rcases z with ⟨x, sw⟩; dsimp only at hx
    rw [result, eval_execute]
    have hg : good NG NW x := (goodKey_iff x).mpr hx
    have hen : (frame NG NW NB (x, sw)).enabled = true := decide_eq_true hg
    rw [ite_eq_left hen]
    simp only [bindStep, eval_bindSearch]
    have hsp : spentList (frame NG NW NB (x, sw)) =
        [Opening.mk (keys 0) inputSalt 1000 77, Opening.mk zeroDigest24 zeroDigest24 0 77] := by
      unfold spentList
      have h0 : Opening.mk ((spends NG NW).extract (x, sw) 0).wit.sk
          ((spends NG NW).extract (x, sw) 0).wit.salt
          ((spends NG NW).extract (x, sw) 0).wit.inputValue
          ((spends NG NW).extract (x, sw) 0).pub.assetId =
          Opening.mk (keys 0) inputSalt 1000 77 := by
        rw [extract_slot0 x hx sw]; exact wEntry_input_eq
      have h1 := extract_slot1_input x hx sw
      change [Opening.mk ((spends NG NW).extract (x, sw) 0).wit.sk
          ((spends NG NW).extract (x, sw) 0).wit.salt
          ((spends NG NW).extract (x, sw) 0).wit.inputValue
          ((spends NG NW).extract (x, sw) 0).pub.assetId,
        Opening.mk ((spends NG NW).extract (x, sw) 1).wit.sk
          ((spends NG NW).extract (x, sw) 1).wit.salt
          ((spends NG NW).extract (x, sw) 1).wit.inputValue
          ((spends NG NW).extract (x, sw) 1).pub.assetId] = _
      rw [h0, h1]
    have hsel : RunsMeter.selected (frame NG NW NB (x, sw)).ledger
        ((frame NG NW NB (x, sw)).wanted.map (resolved x)) =
        [Opening.mk (keys 0) inputSalt 1000 77,
         Opening.mk (keys 0) (dig recExt) 400 77,
         Opening.mk (keys 0) (v2FaerieSaltSpec.depositSalt 3 0) 1000 77] := by
      have hL : (frame NG NW NB (x, sw)).ledger = ⟨[Chain.deposit], [extSpend, D1Inst.entry false]⟩ := by
        simp [RunsMeter.frame, ledger, NB, nondegPool, entry, hx]
      have ht : (frame NG NW NB (x, sw)).wanted = [spendNote, delivered2, original2] :=
        nondeg_targets_keys x hx sw
      have hk0 : extSpend.pub.kind = .privateTransfer := rfl
      have hk1 : (D1Inst.entry false).pub.kind = .withdrawal := by rw [wEntry_eq]; rfl
      rw [hL, ht]
      unfold RunsMeter.selected RunsMeter.scan
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, hk0, hk1, List.cons_append, List.nil_append,
        List.filterMap_cons, List.filterMap_nil, resolved, spendNote, delivered2, original2, hx]
      rfl
    have hfk : (frame NG NW NB (x, sw)).keys = x := rfl
    rw [hfk, hsp, hsel]
    simp only [tabulateOpening, List.map_cons, List.map_nil, List.product, List.flatMap_cons,
      List.flatMap_nil, List.nil_append, List.cons_append]
    rw [wInOpening_digest, unusedOpening_digest, extRecOpening_digest, depOpening_digest]
    have d1 : dig wInCM ≠ dig extRecCM := fun h => m_ne (by decide) (congrFun h 0)
    have d2 : dig wInCM ≠ dig inputCM := fun h => m_ne (by decide) (congrFun h 0)
    have d3 : dig unusedCM ≠ dig wInCM := fun h => m_ne (by decide) (congrFun h 0)
    have d4 : dig unusedCM ≠ dig extRecCM := fun h => m_ne (by decide) (congrFun h 0)
    have d5 : dig unusedCM ≠ dig inputCM := fun h => m_ne (by decide) (congrFun h 0)
    simp [d1, d2, d3, d4, d5]
  · exact nondeg_disabled hx

private theorem nondeg_settledNone (z : NZ) : result NG NW NB settlementStep z = none := by
  by_cases hx : z.1 0 = keys 0
  · rcases z with ⟨x, sw⟩; dsimp only at hx
    rw [result, settlementCount]
    have hg : good NG NW x := (goodKey_iff x).mpr hx
    have hen : (frame NG NW NB (x, sw)).enabled = true := decide_eq_true hg
    rw [ite_eq_left hen]
    have hL : (frame NG NW NB (x, sw)).ledger = ⟨[Chain.deposit], [extSpend, D1Inst.entry false]⟩ := by
      simp [RunsMeter.frame, ledger, NB, nondegPool, entry, hx]
    rw [hL]
    simp only [List.map_cons, List.map_nil, tabulateOpening, compareRows, List.product,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    have hExt : (Campaign.input extSpend).digest = dig extInCM := extInput_digest
    have hW : (Campaign.input (D1Inst.entry false)).digest = dig wInCM := by
      rw [wEntry_input_eq]; exact wInOpening_digest
    rw [hExt, hW]
    have d : dig extInCM ≠ dig wInCM := fun h => m_ne (by decide) (congrFun h 0)
    simp [d, Ne.symm d]
  · exact nondeg_disabled hx

/-- Non-degenerate claim pairing two distinct created notes in the fixture ledger:
the lane-3 deposit and the external transfer's recipient note, both owned by `keys 0`. -/
def distinctClaim (_ : Frame 2 2) : Claim where
  a := ⟨.deposit 0 3 0, dig pk, 1000, 77, dig dep, dig inputCM⟩
  b := ⟨.transferRecipient 0, dig pk, 400, 77, dig recExt, dig extRecCM⟩
  x := keys 0
  y := keys 0

theorem distinctClaim_origins (f : Frame 2 2) :
    (distinctClaim f).a.origin ≠ (distinctClaim f).b.origin := by
  intro h; cases h

/-- Simultaneous witness for all five external collision assumptions on the non-degenerate
`h = 2, n = 1, r = 1, k = 2` fixture (one honest withdrawal, `p^10` enabled keys including
`x ≠ keys2`, one external SHA-256 query, one honest replay audited by `readRows`, one fresh
adversarial transfer submission, one external transfer from a distinct key, one deposit,
and a distinct-note claim). -/
theorem satisfiable (law : PMF (Keys 2)) :
    CR (runs NG NW NB NS law saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound) ∧
    CR (runs NG NW NB NS law nullStep) NullifierHashCR_24 4 (inRange crBound) ∧
    CR (runs NG NW NB NS law bindStep) Opening.collide 6 (inRange saltCRBound) ∧
    CR (runs NG NW NB NS law settlementStep) Opening.collide 6 (inRange saltCRBound) ∧
    CR (runs NG NW NB NS law (claimStep distinctClaim)) NullifierHashCR_24 4 (inRange crBound) := by
  refine ⟨safeGame law _ _ _ _ saltCRBound_nonneg ?_, safeGame law _ _ _ _ nonneg ?_,
    safeGame law _ _ _ _ saltCRBound_nonneg ?_, safeGame law _ _ _ _ saltCRBound_nonneg ?_,
    safeGame law _ _ _ _ nonneg ?_⟩
  · simp [nondeg_saltNone]
  · simp [nondeg_nullNone]
  · simp [nondeg_bindNone]
  · simp [nondeg_settledNone]
  · intro z pair got valid
    by_cases hx : z.1 0 = keys 0
    · rcases z with ⟨x, sw⟩; dsimp only at hx
      rw [result, claimCount] at got
      have hg : good NG NW x := (goodKey_iff x).mpr hx
      have hen : (frame NG NW NB (x, sw)).enabled = true := decide_eq_true hg
      rw [ite_eq_left hen] at got
      cases got
      have hne : nf (distinctClaim (frame NG NW NB (x, sw))).pair.x₁ ≠
          nf (distinctClaim (frame NG NW NB (x, sw))).pair.x₂ := by
        change nf (joinInput (keys 0) (dig dep)) ≠ nf (joinInput (keys 0) (dig recExt))
        rw [← Chain.depEq, nf_dep_eq, nf_recExt_eq]
        intro h; exact m_ne (by decide) (congrFun h 0)
      exact hne valid.2
    · rw [nondeg_disabled hx] at got
      contradiction

#print axioms goodKey_off_keys_enabled
#print axioms nondeg_front_eq
#print axioms nondeg_sizes
#print axioms nondeg_roles
#print axioms rejectErased
#print axioms distinctClaim_origins
#print axioms satisfiable
end V2Model.D1Route.Concrete
