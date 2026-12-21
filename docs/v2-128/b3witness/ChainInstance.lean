import b3witness.ChainExample
import b3model.Settlement
import Couple.Scope
import b3replay.LinkedReplay

noncomputable section
namespace V2Model.B3Witness.Chain
open V2Model.B3 Redirect3 FG V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Cost2 V2.Cost2.Security V2.Sound V2.Sound.IOP
open V2.Sound.RO V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2Model.D1Inst.Chain (keys dig sk pk recipient pkEq)
open V2Model.B3Witness.ChainCert
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

private theorem m_ne {a b : ℕ} (h : a % V2.Sound.p ≠ b % V2.Sound.p) : (a : M) ≠ (b : M) := by
  intro eq
  have hv := congrArg ZMod.val eq
  simp only [ZMod.val_natCast] at hv
  exact h hv

def law : PMF X := V2.ZK.uniformOfFintype X

/-- Execute a client by feeding each prover reply and random-oracle reply into its
continuation and recording the trace and payment order. -/
def executeAux (prover : PublicPayment → PMF Result) (H : Exchange.Bytes → RO.Digest)
    (family : Fin 2 → PublicPayment) :
    {n r : ℕ} → Exchange.Trace → List (Fin 2) → Client (Fin 2) Out n r → PMF (Live.CampaignOut (Fin 2) Out)
  | _, _, tr, qs, .done v => v.map fun o => (tr, qs, o)
  | _, _, tr, qs, .ask b k => executeAux prover H family ((b, H b) :: tr) qs (k (H b))
  | _, _, tr, qs, .pay i k => (prover (family i)).bind fun res =>
      executeAux prover H family tr (i :: qs) (k res)

/-- Execute the two-request, two-oracle-query (`r = 2`) chain client starting from empty logs. -/
def execute (prover : PublicPayment → PMF Result) (H : Exchange.Bytes → RO.Digest)
    (family : Fin 2 → PublicPayment) (c : Client (Fin 2) Out 2 2) :
    PMF (Live.CampaignOut (Fin 2) Out) :=
  executeAux prover H family [] [] c

/-- The client genuinely uses the prover's first reply `r0` and queries the random oracle
on both returned proof byte strings: a proof reply executes `[1, 0]` (transfer then withdrawal)
with flag `true`, whereas `.exhausted` executes `[0, 0]` (retry transfer) with flag `false`. -/
theorem reply_controls_branch (x : X) (H : Exchange.Bytes → RO.Digest)
    (att : Fin 8) (b0 : Exchange.Bytes) (r1 : Result) :
    let b1 := match r1 with | .proof _ b => b | _ => []
    execute (fun p => if p = req0 x then PMF.pure (.proof att b0) else PMF.pure r1) H
      (chainGame.wallet x) (plan chainGame x).client =
      PMF.pure ([(b1, H b1), (b0, H b0)], [1, 0], (true, .proof att b0, r1, H b0, H b1)) ∧
    execute (fun p => if p = req0 x then PMF.pure .exhausted else PMF.pure r1) H
      (chainGame.wallet x) (plan chainGame x).client =
      PMF.pure ([([], H []), ([], H [])], [0, 0], (false, .exhausted, .exhausted, H [], H [])) := by
  have hne : req1 x ≠ req0 x := by
    intro eq
    have ht := congrArg (fun p => p.data.transfer) eq
    exact Bool.false_ne_true ht
  constructor
  · simp [execute, executeAux, plan, chainGame, chainStrategy, Redirect3.compile, hne,
      PMF.pure_bind, PMF.pure_map]
    cases r1 <;> rfl
  · simp [execute, executeAux, plan, chainGame, chainStrategy, Redirect3.compile,
      PMF.pure_bind, PMF.pure_map]

/-- Distinct first-reply proof bytes yield distinct observable campaign distributions. -/
theorem reply_retained (x : X) (H : Exchange.Bytes → RO.Digest)
    (att : Fin 8) (b0 b0' : Exchange.Bytes) (r1 : Result) (hne : b0 ≠ b0') :
    execute (fun p => if p = req0 x then PMF.pure (.proof att b0) else PMF.pure r1) H
      (chainGame.wallet x) (plan chainGame x).client ≠
    execute (fun p => if p = req0 x then PMF.pure (.proof att b0') else PMF.pure r1) H
      (chainGame.wallet x) (plan chainGame x).client := by
  have h1 := (reply_controls_branch x H att b0 r1).1
  have h2 := (reply_controls_branch x H att b0' r1).1
  rw [h1, h2]
  intro eq
  let b1 := match r1 with | .proof _ b => b | _ => []
  have hv := congrArg (fun p => p ([(b1, H b1), (b0, H b0)], [1, 0], (true, .proof att b0, r1, H b0, H b1))) eq
  cases r1 <;> simp [b1, PMF.pure_apply, hne] at hv

/-! ## Non-trivial B3COUPLE running-prover experiment (`n = 2`, `r = 2`, format-checked proofs)

This section instantiates `V2Model.B3.Retry.experiment` (from `b3couple/Interface.lean`)
on a two-payment, two-oracle-query, reply-branching game over the `Build.wData` family.
Unlike the retired `real = idealDraws = simulator` wrapper, `Retry.real` runs the
seeded B3 (`ASPIS5F5` / `q21-fg5`) prover with fresh master seeds, retry loop (`0..7`),
legacy/trace/field noise draws and private expansion, while `Sample.simulatePublic`
receives only the public statement and compiled client. Every proof reply emitted by
either side satisfies `V2.ZK5.Campaign.Seeded.Online.Wire.Format` (`formatB3`).

Scope note: `Build.wData` is a zero-change withdrawal (`input 137 -> amount 100, fee 37`);
the PIN-5 Rust prover guards reject `change.value == 0` (`f5w24_trace.rs` lines 392 and 454).
Constructing 1,024-row symbolic B3 traces for `pay0` (nonzero-change transfer) and `pay1`
(nonzero-change `appendIndex = 1` withdrawal) remains open. -/

abbrev CoupleOut := Bool × V2.ZK3.Campaign.Seeded.Online.Wire.Result ×
  V2.ZK3.Campaign.Seeded.Online.Wire.Result × RO.Digest × RO.Digest

def coupleOffer (p : PublicPayment) : Offer :=
  ⟨p.data, p.envelope, [], [], fun _ => 0, ⟨fun _ => 0, 0⟩⟩

/-- Branching two-payment, two-oracle-query client strategy feeding each proof reply
to the shared random oracle (`r = 2`) and retaining both replies, both digests and the
branch flag. -/
def coupleStrategy (_ : PublicPayment × PublicPayment) : Dialogue (Fin 2) CoupleOut 2 2 :=
  .pay 0 fun _ r0 =>
    .ask (match r0 with | .proof _ b => b | _ => []) fun d0 =>
      match r0 with
      | .proof _ _ =>
          .pay 1 fun _ r1 =>
            .ask (match r1 with | .proof _ b => b | _ => []) fun d1 =>
              .done (PMF.pure (true, r0, r1, d0, d1))
      | _ =>
          .pay 0 fun _ r1 =>
            .ask (match r1 with | .proof _ b => b | _ => []) fun d1 =>
              .done (PMF.pure (false, r0, r1, d0, d1))

/-- Acceptance predicate for `coupleGame`: full V2-PIN-5 (Option B3) model-verifier
acceptance (`V2Model.B3Replay.acceptsB3 2517`) over the exchange trace and offer.
The earlier header-only `formatAccept` predicate has been removed. -/
def coupleGame : Game d1 (Fin 2) CoupleOut 1 2 2 2 where
  start := PublicPayment × PublicPayment
  initialView x := (Build.request (x 0), Build.request (x 0))
  wallet x _ := Build.request (x 0)
  spend _ _ := One.target
  recipient _ := false
  plaintext _ _ := []
  strategy := coupleStrategy
  submit p _ _ i := if i = 0 then coupleOffer p.1 else coupleOffer p.2
  accept := V2Model.B3Replay.acceptsB3 2517
  inventory _ _ := []
  serial x _ := by
    have z := V2.Redirect.openedB3 (Build.valid (x 0))
    rw [openedWords (Build.valid (x 0)), Build.key, Build.salt] at z
    exact z
  limit := by decide

theorem coupleFamily : Scope.Family coupleGame where
  payment _ _ := rfl
  deposit _ _ := rfl

def coupleMenu : Menu coupleGame V2.Sound.Geom.v2Geometry :=
  Scope.menu coupleGame coupleFamily

/-- Non-trivial running-prover experiment instantiated from `B3COUPLE`.
`real` runs `Retry.real` (seeded prover with retry loop and noise draws);
`simulator` runs `Sample.simulatePublic` (public-only simulator, no witness). -/
def experiment : Experiment coupleGame :=
  Scope.experiment coupleGame coupleFamily

/-- Non-trivial adaptive privacy bound for the running B3 prover (`n = 2`, `r = 2`)
comparing `Retry.real` directly against `Sample.simulatePublic` (no `real = simulator`),
requiring `lawX` to be supported on the non-trivial `V2Model.B3.GoodKey` domain. -/
theorem positiveCouple (lawX : PMF (Keys 1)) (hsupp : ∀ x ∈ lawX.support, GoodKey x) :
    let actual := Live.jointCampaign lawX (Retry.real coupleGame coupleMenu)
    let ideal := Live.jointCampaign lawX (Sample.sim coupleGame)
    D1Route.sentinelAbortMass lawX GoodKey = 0 ∧
    Close actual ideal (D 2 2) ∧
    Close (actual.map (history coupleGame (openings coupleGame (walletOfAir coupleGame coupleMenu))))
      (ideal.map (history coupleGame (derived coupleGame))) (D 2 2) ∧
    D 2 2 ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1 / (2 : ℝ)^130 :=
  Retry.campaign coupleGame coupleMenu (fun _ _ => Build.wTraceCoeff_normal _) lawX hsupp (by decide)

/-- Every proof reply emitted by the B3COUPLE renderer or public simulator satisfies
`V2.ZK5.Campaign.Seeded.Online.Wire.Format` (`formatB3` / `ASPIS5F5` header). -/
theorem proof_format_checked
    (a : V2.ZK5.Campaign.Seeded.Online.Input) z
    (h : z ∈ (V2.ZK5.Campaign.Seeded.Online.simulate v2EquivF_comp
      (V2.ZK5.Campaign.Seeded.Online.Wire.renderPayment v2EquivF_comp a)).support) :
    V2.ZK5.Campaign.Seeded.Online.Wire.Format (V2.ZK5.Campaign.Seeded.Online.Wire.serialise z) :=
  V2.ZK5.Campaign.Seeded.Online.Wire.simulatorFormat v2EquivF_comp a z h

/-- `V2Model.B3.GoodKey` is genuinely non-trivial: there exists a nonzero key vector
distinct from `keys` satisfying `GoodKey`, and there exists an all-zero key vector
rejected by `GoodKey`. -/
theorem couple_goodKey_nontrivial :
    (∃ x : Keys 1, x ≠ keys ∧ GoodKey x) ∧
    (∃ x : Keys 1, ¬ GoodKey x) := by
  constructor
  · let x : Keys 1 := fun _ =>
      if keys 0 0 = 1 then (fun _ => 2) else (fun _ => 1)
    have hne : x ≠ keys := by
      intro eq
      have h0 : x 0 0 = keys 0 0 := congrFun (congrFun eq 0) 0
      by_cases h1 : keys 0 0 = 1
      · simp only [x, h1, ↓reduceIte] at h0
        exact (by decide : (2 : M) ≠ 1) h0
      · simp only [x, h1, ↓reduceIte] at h0
        exact h1 h0.symm
    have hgood : GoodKey x := by
      intro j hj
      have h0 : x j 0 = 0 := congrFun hj 0
      by_cases h1 : keys 0 0 = 1
      · simp only [x, h1, ↓reduceIte] at h0
        exact (by decide : (2 : M) ≠ 0) h0
      · simp only [x, h1, ↓reduceIte] at h0
        exact (by decide : (1 : M) ≠ 0) h0
    exact ⟨x, hne, hgood⟩
  · exact goodKey_nontrivial (by decide : 0 < 1)

/-! ## Concrete certified post-payment B3 chain at `keys` (with `entry1` settled) -/

private theorem keys_salt0 : salt0 = dig ChainCert.dep0 := dep0Eq
private theorem keys_chgSalt0 : chgSalt0 keys = dig ChainCert.chgSalt0 := by
  change FG.d1 false (dig sk) salt0 = _; rw [keys_salt0]; exact chgSalt0Eq
private theorem keys_recSalt0 : recSalt0 keys = dig ChainCert.recSalt0 := by
  change FG.d1 true (dig sk) salt0 = _; rw [keys_salt0]; exact recSalt0Eq
private theorem keys_chgSalt1 : chgSalt1 keys = dig ChainCert.chgSalt1 := by
  change FG.d1 false (dig sk) (chgSalt0 keys) = _; rw [keys_chgSalt0]; exact chgSalt1Eq
private theorem keys_nf0 : (entry0 keys).pub.nullifier = dig ChainCert.nf0 := by
  change modelPoseidon24Ops.nullifierHash (dig sk) salt0 = _; rw [keys_salt0]; exact nf0Eq
private theorem keys_nf1 : (entry1 keys).pub.nullifier = dig ChainCert.nf1 := by
  change modelPoseidon24Ops.nullifierHash (dig sk) (chgSalt0 keys) = _; rw [keys_chgSalt0]; exact nf1Eq
private theorem keys_cm0 : cm0 keys = dig ChainCert.inCM0 := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((1000 : ℕ) : M) 77 salt0 = _
  rw [pkEq, keys_salt0]; exact inCM0Eq
private theorem keys_chgCM0 : chgCM0 keys = dig ChainCert.chgCM0 := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((363 : ℕ) : M) 77 (chgSalt0 keys) = _
  rw [pkEq, keys_chgSalt0]; exact chgCM0Eq

private theorem keys_nf_ne : (entry0 keys).pub.nullifier ≠ (entry1 keys).pub.nullifier := by
  rw [keys_nf0, keys_nf1]; intro h; exact m_ne (by decide) (congrFun h 0)

/-- At `keys`, `chainBook.ledger` includes both `entry0` (transfer) and `entry1` (withdrawal). -/
theorem chainBook_at_keys (sw : Live.Tape 2 2) :
    chainBook.ledger (keys, sw) = settled keys := by
  change chainLedger keys = settled keys
  unfold chainLedger
  exact ite_eq_left keys_nf_ne

private theorem spentOpenings_eq (x : X) (sw : Live.Tape 2 2) :
    B3.spentOpenings chainGame chainRecovery chainEntries (x, sw) =
      [⟨x 0, salt0, 1000, 77⟩, ⟨x 0, chgSalt0 x, 363, 77⟩] := rfl

private theorem targetOpenings_eq (x : X) (sw : Live.Tape 2 2)
    (hown_ne : recipOwner ≠ V2.Redirect2.owner (x 0))
    (hnf : (entry0 x).pub.nullifier ≠ (entry1 x).pub.nullifier) :
    B3.targetOpenings chainGame chainRecovery chainBook (x, sw) =
      [⟨x 0, chgSalt0 x, 363, 77⟩, ⟨x 0, salt0, 1000, 77⟩, ⟨x 0, chgSalt1 x, 76, 77⟩] := by
  have hk0 : (entry0 x).pub.kind = .privateTransfer := rfl
  have hk1 : (entry1 x).pub.kind = .withdrawal := rfl
  simp [B3.targetOpenings, chainBook, chainLedger, settled, notesB3, createdNotesB3, hk0, hk1,
    targets, view, chainGame, chainRecovery, hown_ne, hnf]
  rfl

private theorem keys_s01 : salt0 ≠ recSalt0 keys := by
  rw [keys_salt0, keys_recSalt0]; intro h; exact m_ne (by decide) (congrFun h 0)
private theorem keys_s02 : salt0 ≠ chgSalt0 keys := by
  rw [keys_salt0, keys_chgSalt0]; intro h; exact m_ne (by decide) (congrFun h 0)
private theorem keys_s03 : salt0 ≠ chgSalt1 keys := by
  rw [keys_salt0, keys_chgSalt1]; intro h; exact m_ne (by decide) (congrFun h 0)
private theorem keys_s12 : recSalt0 keys ≠ chgSalt0 keys := by
  rw [keys_recSalt0, keys_chgSalt0]; intro h; exact m_ne (by decide) (congrFun h 0)
private theorem keys_s13 : recSalt0 keys ≠ chgSalt1 keys := by
  rw [keys_recSalt0, keys_chgSalt1]; intro h; exact m_ne (by decide) (congrFun h 0)
private theorem keys_s23 : chgSalt0 keys ≠ chgSalt1 keys := by
  rw [keys_chgSalt0, keys_chgSalt1]; intro h; exact m_ne (by decide) (congrFun h 0)

private theorem keys_cm_ne : cm0 keys ≠ chgCM0 keys := by
  rw [keys_cm0, keys_chgCM0]; intro h; exact m_ne (by decide) (congrFun h 0)

private theorem keys_own_ne : recipOwner ≠ V2.Redirect2.owner (keys 0) := by
  change dig recipient ≠ V2.Redirect2.owner (dig sk)
  rw [pkEq]; intro h; exact m_ne (by decide) (congrFun h 0)

private theorem settled_valid : LedgerValidB3 d1 (settled keys) :=
  settled_valid_of keys keys_nf_ne

private theorem settled_norep : ¬ repeatedB3 (settled keys) := by
  rintro ⟨a, ha, b, hb, ne, eq⟩
  have hk0 : (entry0 keys).pub.kind = .privateTransfer := rfl
  have hk1 : (entry1 keys).pub.kind = .withdrawal := rfl
  simp only [settled, notesB3, createdNotesB3, List.zipIdx_cons, List.zipIdx_nil,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, hk0, hk1,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | exact ne rfl | exact keys_s01 eq | exact keys_s02 eq | exact keys_s03 eq
          | exact keys_s12 eq | exact keys_s13 eq | exact keys_s23 eq
          | exact keys_s01.symm eq | exact keys_s02.symm eq | exact keys_s03.symm eq
          | exact keys_s12.symm eq | exact keys_s13.symm eq | exact keys_s23.symm eq

private theorem settled_notwice : ¬ Settlement.spentTwice (settled keys) := by
  rintro ⟨i, j, ne, eq⟩
  fin_cases i <;> fin_cases j
  · exact ne rfl
  · exact keys_cm_ne eq
  · exact keys_cm_ne.symm eq
  · exact ne rfl

private theorem collision_pair (a b : V2.Redirect.Input20) (h : nf a ≠ nf b) :
    Redirect3.collision [a, b] = none := by
  simp [Redirect3.collision, List.product, h, h.symm]

private theorem findPairB3_none4 (s0 s1 s2 s3 : Key)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h03 : s0 ≠ s3)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (l : CampaignLedgerB3)
    (hsalts : (notesB3 l).map (fun n => n.salt) = [s0, s1, s2, s3]) :
    findPairB3 l = none := by
  unfold findPairB3
  cases h : notesB3 l with
  | nil => simp [h] at hsalts
  | cons n0 r0 =>
    cases r0 with
    | nil => simp [h] at hsalts; cases hsalts
    | cons n1 r1 =>
      cases r1 with
      | nil => simp [h] at hsalts; cases hsalts
      | cons n2 r2 =>
        cases r2 with
        | nil => simp [h] at hsalts; cases hsalts
        | cons n3 r3 =>
          cases r3 with
          | cons _ _ => simp [h] at hsalts; cases hsalts
          | nil =>
            simp only [h, List.map_cons, List.map_nil] at hsalts
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsalts
            simp [List.product]
            exact ⟨fun _ => h01, fun _ => h02, fun _ => h03,
              fun _ => h01.symm, fun _ => h12, fun _ => h13,
              fun _ => h02.symm, fun _ => h12.symm, fun _ => h23,
              fun _ => h03.symm, fun _ => h13.symm, fun _ => h23.symm⟩

private theorem inputs_eq (x : X) (sw : Live.Tape 2 2)
    (hown_ne : recipOwner ≠ V2.Redirect2.owner (x 0))
    (hnf : (entry0 x).pub.nullifier ≠ (entry1 x).pub.nullifier) :
    inputs chainGame chainRecovery (x, sw) = [target1.input d1 x, target0.input d1 x, targetChg1.input d1 x] := by
  have hans : ∀ i : Fin 2, answers chainGame chainRecovery (x, sw) i = none := fun _ => rfl
  unfold inputs
  have htar : targets chainGame x (view chainGame chainRecovery (x, sw)) =
      [target1, target0, targetChg1] := by
    change [target1, target0] ++
      ((if recipOwner = owner (x 0) then [targetRec] else []) ++
       (if (entry0 x).pub.nullifier ≠ (entry1 x).pub.nullifier then [targetChg1] else [])) = _
    rw [ite_eq_right hown_ne, ite_eq_left hnf]
    rfl
  rw [htar]
  simp [hans]

private theorem collision_triple (a b c : V2.Redirect.Input20)
    (hab : nf a ≠ nf b) (hac : nf a ≠ nf c) (hbc : nf b ≠ nf c) :
    Redirect3.collision [a, b, c] = none := by
  simp [Redirect3.collision, List.product, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

private theorem salts_eq (x : X) (sw : Live.Tape 2 2)
    (hnf : (entry0 x).pub.nullifier ≠ (entry1 x).pub.nullifier) :
    (notesB3 (chainBook.ledger (x, sw))).map (fun n => n.salt) =
      [salt0, recSalt0 x, chgSalt0 x, chgSalt1 x] := by
  have hk0 : (entry0 x).pub.kind = .privateTransfer := rfl
  have hk1 : (entry1 x).pub.kind = .withdrawal := rfl
  simp [chainBook, chainLedger, settled, notesB3, createdNotesB3, hk0, hk1, hnf]; rfl

private theorem keys_nf2 : nf (targetChg1.input d1 keys) = dig ChainCert.nf2 := by
  change modelPoseidon24Ops.nullifierHash (dig sk) (chgSalt1 keys) = _
  rw [keys_chgSalt1]; exact nf2Eq

private theorem keys_chgCM1 : chgCM1 keys = dig ChainCert.chgCM1 := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((76 : ℕ) : M) 77 (chgSalt1 keys) = _
  rw [pkEq, keys_chgSalt1]; exact chgCM1Eq

private theorem nobind_of (x : X) (sw : Live.Tape 2 2) (d0 d1 d2 : Digest24)
    (ha0 : (Opening.mk (x 0) salt0 1000 77).digest = d0)
    (ha1 : (Opening.mk (x 0) (chgSalt0 x) 363 77).digest = d1)
    (ha2 : (Opening.mk (x 0) (chgSalt1 x) 76 77).digest = d2)
    (hd01 : d0 ≠ d1) (hd02 : d0 ≠ d2) (hd12 : d1 ≠ d2)
    (hown_ne : recipOwner ≠ V2.Redirect2.owner (x 0))
    (hnf : (entry0 x).pub.nullifier ≠ (entry1 x).pub.nullifier) :
    ¬ bindingHitB3 chainGame chainRecovery chainBook chainEntries (x, sw) := by
  have hleft := spentOpenings_eq x sw
  have hright := targetOpenings_eq x sw hown_ne hnf
  simp only [bindingHitB3, success, B3.findOpening, hleft, hright, B3.tabulateOpening,
    List.map_cons, List.map_nil, List.product, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.cons_append, List.find?_cons, List.find?_nil,
    ha0, ha1, ha2, hd01, hd01.symm, hd02, hd12]
  simp

private theorem settled_nobind (sw : Live.Tape 2 2) :
    ¬ bindingHitB3 chainGame chainRecovery chainBook chainEntries (keys, sw) :=
  nobind_of keys sw (dig ChainCert.inCM0) (dig ChainCert.chgCM0) (dig ChainCert.chgCM1)
    keys_cm0 keys_chgCM0 keys_chgCM1
    (fun h => m_ne (by decide) (congrFun h 0))
    (fun h => m_ne (by decide) (congrFun h 0))
    (fun h => m_ne (by decide) (congrFun h 0))
    keys_own_ne keys_nf_ne

private theorem settled_no_salt_hit (sw : Live.Tape 2 2) :
    ¬ saltHitB3 chainGame chainRecovery chainBook (keys, sw) := by
  have hfp := findPairB3_none4 salt0 (recSalt0 keys) (chgSalt0 keys) (chgSalt1 keys)
    keys_s01 keys_s02 keys_s03 keys_s12 keys_s13 keys_s23 _ (salts_eq keys sw keys_nf_ne)
  unfold saltHitB3 success
  rw [Function.comp_apply, reduceSaltB3, hfp]
  simp

private theorem settled_no_owner_hit (sw : Live.Tape 2 2) :
    ¬ ownerHit chainGame chainRecovery (keys, sw) := by
  simp [ownerHit, guessed, answers, chainRecovery]

private theorem settled_nogames (sw : Live.Tape 2 2) :
    ¬ gamesB3 chainGame chainRecovery chainBook (keys, sw) := by
  have h01 : nf (target1.input d1 keys) ≠ nf (target0.input d1 keys) := by
    change (entry1 keys).pub.nullifier ≠ (entry0 keys).pub.nullifier
    exact keys_nf_ne.symm
  have h02 : nf (target1.input d1 keys) ≠ nf (targetChg1.input d1 keys) := by
    change (entry1 keys).pub.nullifier ≠ nf (targetChg1.input d1 keys)
    rw [keys_nf1, keys_nf2]; intro h; exact m_ne (by decide) (congrFun h 0)
  have h12 : nf (target0.input d1 keys) ≠ nf (targetChg1.input d1 keys) := by
    change (entry0 keys).pub.nullifier ≠ nf (targetChg1.input d1 keys)
    rw [keys_nf0, keys_nf2]; intro h; exact m_ne (by decide) (congrFun h 0)
  have hcol := collision_triple _ _ _ h01 h02 h12
  have hnnf : ¬ nfHit chainGame chainRecovery (keys, sw) := by
    unfold nfHit success
    rw [Function.comp_apply, inputs_eq keys sw keys_own_ne keys_nf_ne, hcol]
    simp
  rintro (h | h | h)
  · exact settled_no_owner_hit sw h
  · exact hnnf h
  · exact settled_no_salt_hit sw h

/-- Unconditional post-payment B3 ledger validity for the concrete certified
`deposit (1000) -> transfer (600, 363, fee 37) -> withdrawal (250, 76, fee 37)` chain
against `chainBook.ledger (keys, sw) = settled keys` (including `entry1` and all 4 notes),
with continuous append-tree state, distinct nullifiers, distinct salts, no double-spend,
and zero pointwise game (`ownerHit`, `nfHit`, `saltHitB3`) or binding hits. -/
theorem concrete_settled_valid (sw : Live.Tape 2 2) :
    chainBook.ledger (keys, sw) = settled keys ∧
    LedgerValidB3 d1 (chainBook.ledger (keys, sw)) ∧
    ¬ repeatedB3 (chainBook.ledger (keys, sw)) ∧
    ¬ Settlement.spentTwice (chainBook.ledger (keys, sw)) ∧
    ¬ gamesB3 chainGame chainRecovery chainBook (keys, sw) ∧
    ¬ bindingHitB3 chainGame chainRecovery chainBook chainEntries (keys, sw) := by
  have hbook := chainBook_at_keys sw
  have hng := settled_nogames sw
  have hnb := settled_nobind sw
  refine ⟨hbook, ?_, ?_, ?_, hng, hnb⟩
  · rw [hbook]; exact settled_valid
  · rw [hbook]; exact settled_norep
  · rw [hbook]; exact settled_notwice

#print axioms reply_controls_branch
#print axioms reply_retained
#print axioms experiment
#print axioms positiveCouple
#print axioms proof_format_checked
#print axioms couple_goodKey_nontrivial
#print axioms chainBook_at_keys
#print axioms concrete_settled_valid
end V2Model.B3Witness.Chain
