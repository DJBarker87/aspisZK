import b3witness.ChainFixture
import front.Fixture

noncomputable section
namespace B3Chain2RefProbe
open V2Model V2Model.B3 V2Model.B3Witness V2Model.B3Witness.Chain V2Model.B3Witness.ChainFixture
open V2Model.D1Route V2Model.D1Route.Concrete V2Model.Redirect3 V2Model.FG
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.ZK3
open V2.ZK5.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- 1. `V2Model.B3.GoodKey` (used by `coupleGame`, `fixtureGame`, `positiveCouple`,
`off_key_enabled_and_accepted`) is literally `True`, NOT `D1Route.GoodKey`
(the sentinel check on commitments). -/
theorem b3_goodKey_is_literally_true (x : Keys 1) :
    V2Model.B3.GoodKey x = True :=
  rfl

/-- 2. A trivially forged 65,372-byte blob: `"ASPIS5F5" ++ [2]` followed by
65,363 zero bytes (all-zero Merkle roots, sumcheck polynomials, evaluations,
and authentication paths). -/
def fakeProof : Exchange.Bytes :=
  "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 65363 0

private theorem fakeProof_len : fakeProof.length = 65372 := by
  unfold fakeProof
  rw [List.length_append, List.length_append, List.length_replicate]
  have h1 : ("ASPIS5F5".toUTF8.data.toList).length = 8 := by decide
  rw [h1]
  rfl

private theorem fakeProof_take16 :
    fakeProof.take 16 = "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
  have h : ("ASPIS5F5".toUTF8.data.toList ++ [2]).length = 9 := by decide
  have hr : (List.replicate 65363 (0 : UInt8)).take 7 = List.replicate 7 0 := by
    rw [List.take_replicate, Nat.min_eq_left (by decide)]
  calc fakeProof.take 16
      = (("ASPIS5F5".toUTF8.data.toList ++ [2]) ++ List.replicate 65363 0).take 16 := rfl
    _ = ("ASPIS5F5".toUTF8.data.toList ++ [2]) ++ (List.replicate 65363 0).take (16 - 9) := by
          rw [List.take_append, List.take_of_length_le (by omega), h]
    _ = "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
          change ("ASPIS5F5".toUTF8.data.toList ++ [2]) ++ (List.replicate 65363 (0 : UInt8)).take 7 = _
          rw [hr]

private theorem fakeProof_get_zero (k : ℕ) (hk : 9 ≤ k) :
    fakeProof[k]?.getD 0 = 0 := by
  have h : ("ASPIS5F5".toUTF8.data.toList ++ [2]).length = 9 := by decide
  have heq : fakeProof[k]? = (List.replicate 65363 (0 : UInt8))[k - 9]? := by
    change (("ASPIS5F5".toUTF8.data.toList ++ [2]) ++ List.replicate 65363 0)[k]? = _
    rw [List.getElem?_append_right (by omega), h]
  rw [heq]
  by_cases hlt : k - 9 < 65363
  · rw [List.getElem?_replicate, ite_eq_left hlt]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl

private theorem fakeProof_slice_wordsOK (o n : ℕ) (ho : 9 ≤ o) (hbound : o + n ≤ 65372) :
    wordsOK (slice fakeProof o n) n := by
  refine ⟨?_, ?_⟩
  · simp [slice, fakeProof_len]; omega
  · intro i hi
    have hword : ∀ j : ℕ, (slice fakeProof o n)[j]?.getD 0 = 0 := by
      intro j
      unfold slice
      rw [List.getElem?_take]
      split
      · rw [List.getElem?_drop]; exact fakeProof_get_zero (o + j) (by omega)
      · rfl
    change Payload.word (slice fakeProof o n) (4 * i) < V2.Sound.p
    unfold Payload.word
    rw [hword (4 * i), hword (4 * i + 1), hword (4 * i + 2), hword (4 * i + 3)]
    change 0 < V2.Sound.p
    decide

theorem fakeProof_passes_formatB3 :
    V2.ZK5.Campaign.Seeded.Online.Wire.Format (.proof 0 fakeProof) := by
  refine ⟨fakeProof_len, fakeProof_take16, ?_⟩
  intro i hi
  constructor
  · exact fakeProof_slice_wordsOK (12952 + 928 * i) 672 (by omega) (by omega)
  · exact fakeProof_slice_wordsOK (12952 + 928 * i + 736) 160 (by omega) (by omega)

/-- Even a forged all-zero-payload blob (`fakeProof`) passes `formatAccept` and inserts
`.inr 0` into `(fixturePool fakeProof b1).slots x v` for every key `x`, every trace `v`,
and every second-slot payload `b1`. -/
theorem fakeProof_accepted_in_fixturePool
    (x : Keys 1) (v : View (Fin 2)) (b1 : Exchange.Bytes) :
    (fixtureGame fakeProof b1).accept v.1 ((plan (fixtureGame fakeProof b1) x).submit v 0) ∧
    (fixturePool fakeProof b1).slots x v = [.inr 0] ∧
    Sum.inr (0 : Fin 2) ∈ (fixturePool fakeProof b1).slots x v := by
  have hval : Payment.validate (Build.request (x 0)).data =
      some (Build.request (x 0)).data.toStatement :=
    (Payment.validated _ _).mpr ⟨(Build.request (x 0)).valid, rfl⟩
  have hacc : (fixtureGame fakeProof b1).accept v.1 ((plan (fixtureGame fakeProof b1) x).submit v 0) :=
    ⟨hval, fakeProof_passes_formatB3⟩
  have hslots : (fixturePool fakeProof b1).slots x v = [.inr 0] := by
    change (if (fixtureGame fakeProof b1).accept v.1 ((plan (fixtureGame fakeProof b1) x).submit v 0)
      then [Sum.inr (0 : Fin 2)] else []) = [Sum.inr (0 : Fin 2)]
    exact ite_eq_left hacc
  exact ⟨hacc, hslots, by rw [hslots]; exact List.mem_singleton.mpr rfl⟩

/-- `formatAccept` completely ignores the exchange trace `tr` (zero oracle queries checked)
and ignores `att` (hardcodes `.proof 0`). -/
theorem formatAccept_ignores_trace (tr1 tr2 : Exchange.Trace) (a : Offer) :
    formatAccept tr1 a ↔ formatAccept tr2 a :=
  Iff.rfl

/-- `fixturePool.slots` ignores the second offer bytes `b1` entirely. -/
theorem fixturePool_ignores_b1 (x : Keys 1) (v : View (Fin 2)) (b0 b1 b1' : Exchange.Bytes) :
    (fixturePool b0 b1).slots x v = (fixturePool b0 b1').slots x v :=
  rfl

/-- 3. `coupleGame` runs ONLY the zero-change withdrawal `Build.wData` (rejected by
PIN-5's `change.value == 0` guard at `f5w24_trace.rs` lines 392 and 454), submits empty
proof bytes that fail its own `formatAccept`, and is distinct from `chainGame`. -/
theorem coupleGame_zero_change_and_empty_offers
    (x : Keys 1) (v : View (Fin 2)) (i : Fin 2) :
    coupleGame.wallet x i = Build.request (x 0) ∧
    ¬ Build.passesChange (Build.wTraceLog (x 0)) ∧
    ((plan coupleGame x).submit v i).proof = [] ∧
    ¬ coupleGame.accept v.1 ((plan coupleGame x).submit v i) ∧
    coupleGame.inventory x v = [] ∧
    coupleGame.wallet x 0 ≠ chainGame.wallet x 0 := by
  refine ⟨rfl, Build.rejected (x 0), ?_, ?_, rfl, ?_⟩
  · fin_cases i <;> rfl
  · rintro ⟨_, hfmt⟩
    have hlen : ((plan coupleGame x).submit v i).proof.length = 65372 := hfmt.1
    fin_cases i <;> simp [plan, coupleGame, coupleOffer] at hlen
  · intro eq
    have ht := congrArg (fun p => p.data.transfer) eq
    exact Bool.false_ne_true ht

/-- `fixtureGame` also uses only zero-change `Build.wData`, and its `submit` bytes are
fixed external parameters `b0, b1` independent of any prover output; with empty bytes it
accepts nothing. -/
theorem fixtureGame_zero_change_and_external_bytes
    (b0 b1 : Exchange.Bytes) (x : Keys 1) (v : View (Fin 2)) (i : Fin 2) :
    (fixtureGame b0 b1).wallet x i = Build.request (x 0) ∧
    ¬ Build.passesChange (Build.wTraceLog (x 0)) ∧
    ((plan (fixtureGame b0 b1) x).submit v i).proof = (if i = 0 then b0 else b1) ∧
    ¬ (fixtureGame [] []).accept v.1 ((plan (fixtureGame [] []) x).submit v 0) := by
  refine ⟨rfl, Build.rejected (x 0), ?_, ?_⟩
  · fin_cases i <;> rfl
  · rintro ⟨_, hfmt⟩
    have hlen : ([] : Exchange.Bytes).length = 65372 := hfmt.1
    cases hlen

/-- 4. `chainGame` itself has NO verifier and accepts empty-proof offers `offerOf`. -/
theorem chainGame_accepts_empty_proofs (x : Chain.X) (v : View (Fin 2)) :
    chainGame.accept v.1 (offerOf (req0 x)) ∧ (offerOf (req0 x)).proof = [] ∧
    chainGame.accept v.1 (offerOf (req1 x)) ∧ (offerOf (req1 x)).proof = [] :=
  ⟨⟨x, Or.inl rfl⟩, rfl, ⟨x, Or.inr rfl⟩, rfl⟩

/-- `chainRecovery` returns a hardcoded schedule `[1, 0]` and `none` on all queries,
and `chainBook.ledger` depends only on `x` (ignoring the campaign tape `sw`). -/
theorem chainGame_hardcoded_recovery_and_tape_independent
    (x : Chain.X) (sw1 sw2 : Live.Tape 2 2) (i : Fin 2) :
    (chainRecovery.observe (plan chainGame x) sw1).2 = [1, 0] ∧
    chainRecovery.recover (plan chainGame x) sw1 i = none ∧
    chainBook.ledger (x, sw1) = chainBook.ledger (x, sw2) :=
  ⟨rfl, rfl, rfl⟩

/-- 5. `front.Fixture.NB` STILL has zero `.inr` accepted campaign slots after the `h = 2` lift. -/
theorem front_fixture_still_zero_inr (x : Keys 2) (v : View Unit) (i : Fin 2) :
    Sum.inr i ∉ NB.slots x v := by
  change Sum.inr i ∉
    (if x 0 = V2Model.D1Inst.Chain.keys 0 then
      [.inl V2Model.D1Route.ExternalCert.extSpend, .inl (V2Model.D1Inst.entry false)] else [])
  split <;> simp

/-- `front.Fixture.NG` still disables every key vector whose slot 0 differs from `keys 0`;
the second key coordinate `x 1` is never read anywhere in `NG`, `NB`, or `NS`. -/
theorem front_fixture_slot0_disabled_and_slot1_unused
    (x x' : Keys 2) (h0 : x 0 = x' 0) (v : View Unit) (z : NZ) (i : Fin 2) :
    (x 0 ≠ V2Model.D1Inst.Chain.keys 0 → ¬ GoodKey NG (fun _ _ => 1000) x) ∧
    NG.wallet x = NG.wallet x' ∧
    NG.inventory x = NG.inventory x' ∧
    (GoodKey NG (fun _ _ => 1000) x ↔ GoodKey NG (fun _ _ => 1000) x') ∧
    NB.slots x v = NB.slots x' v ∧
    ((plan NG x).submit v i).proof = [] ∧
    Redirect3.answers NG (recovery NG NW) z i = none := by
  refine ⟨fun hne hg => hne ((goodKey_iff x).mp hg), ?_, ?_, ?_, ?_, ?_, nondeg_answers_none z i⟩
  · funext _
    simp only [NG, nondegGame, h0]
    congr 1
    simp only [offKeyReq, offKeyPay, h0]
  · funext _; simp [NG, nondegGame, h0]
  · rw [goodKey_iff, goodKey_iff, h0]
  · simp [NB, nondegPool, h0]
  · fin_cases i <;> rfl

/-- 6. Append-tree sanity check: `pay1.after 0 = Payment.emptyAt 0` (cleared carry bit 0),
while `pay1.frontier 0 = leaf1 x`. -/
theorem pay1_frontier_and_cleared_bit0 (x : Chain.X) :
    (pay1 x).frontier 0 = leaf1 x ∧ (pay1 x).after 0 = Payment.emptyAt 0 :=
  ⟨rfl, rfl⟩

#print axioms b3_goodKey_is_literally_true
#print axioms fakeProof_passes_formatB3
#print axioms fakeProof_accepted_in_fixturePool
#print axioms formatAccept_ignores_trace
#print axioms fixturePool_ignores_b1
#print axioms coupleGame_zero_change_and_empty_offers
#print axioms fixtureGame_zero_change_and_external_bytes
#print axioms chainGame_accepts_empty_proofs
#print axioms chainGame_hardcoded_recovery_and_tape_independent
#print axioms front_fixture_still_zero_inr
#print axioms front_fixture_slot0_disabled_and_slot1_unused
#print axioms pay1_frontier_and_cleared_bit0
end B3Chain2RefProbe
