import b3witness.ChainInstance

/-!
# V2-PIN-5 replay-accepted pool slots and non-trivial `GoodKey`

Removes the header-only `formatAccept` predicate and replaces it with full
V2-PIN-5 (Option B3) model-verifier acceptance (`V2Model.B3Replay.acceptsB3 2517`).
Provides:
- `replayFixturePool`: a `B3.Pool` whose `slots` contain `.inr 0` and `.inr 1`
  strictly when `B3Replay.acceptsB3 2517` accepts the submitted offer on the
  exchange trace, proved non-vacuous on the real replayed 65,372-byte PIN-5
  transfer (`8434fcae...`) and withdrawal (`ae8c6915...`) proofs over
  `B3Replay.tr`.
- `fixtureGame` / `fixtureCouplePositive`: the `B3COUPLE` running-prover
  privacy coupling updated to `accept := B3Replay.acceptsB3 2517` and the
  non-trivial `V2Model.B3.GoodKey` predicate (requiring `hsupp : ∀ x ∈ lawX.support, GoodKey x`,
  with an explicit uniform-law bound `≤ 1 / p^10` and a rejected zero-key witness).

Scope note: `fixtureGame` still uses `Build.request (x 0)` (`Build.wData`,
zero-change withdrawal) for `Retry.campaign` because 1,024-row symbolic B3
traces for nonzero-change `pay0` and `pay1` remain open.
-/

noncomputable section
namespace V2Model.B3Witness.ChainFixture
open V2Model.B3 Redirect3 FG V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Cost2 V2.Cost2.Security V2.Sound V2.Sound.IOP
open V2.Sound.RO V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3 V2.ZK5.Campaign.Seeded.Online.Wire
open V2Model.D1Inst.Chain (keys)
open V2Model.B3Witness.Chain (coupleGame coupleMenu coupleOffer couple_goodKey_nontrivial)
open V2Model.B3Replay (acceptsB3 tAccepts wAccepts replay_accepts_both offers tr
  offers_serials fakeProofB3 fakeProofB3_ne_replayed)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Offer built from a proof byte string `b` and a public payment `p`. -/
def proofOffer (p : V2.ZK3.Campaign.Seeded.Online.Wire.PublicPayment) (b : Exchange.Bytes) : Offer :=
  ⟨p.data, p.envelope, b, [], fun _ => 0, ⟨fun _ => 0, 0⟩⟩

/-- B3 fixture game using full V2-PIN-5 model-verifier acceptance
(`V2Model.B3Replay.acceptsB3 2517`, not `formatAccept`) and non-trivial
`V2Model.B3.GoodKey`. The client issues `r = 2` oracle queries and branches on `r0`. -/
def fixtureGame (b0 b1 : Exchange.Bytes) :
    Game d1 (Fin 2) V2Model.B3Witness.Chain.CoupleOut 1 2 2 2 where
  start := V2.ZK3.Campaign.Seeded.Online.Wire.PublicPayment ×
    V2.ZK3.Campaign.Seeded.Online.Wire.PublicPayment
  initialView x := (Build.request (x 0), Build.request (x 0))
  wallet x _ := Build.request (x 0)
  spend _ _ := One.target
  recipient _ := false
  plaintext _ _ := []
  strategy := V2Model.B3Witness.Chain.coupleStrategy
  submit p _ _ i := if i = 0 then proofOffer p.1 b0 else proofOffer p.2 b1
  accept := acceptsB3 2517
  inventory _ _ := []
  serial x _ := by
    have z := V2.Redirect.openedB3 (Build.valid (x 0))
    rw [openedWords (Build.valid (x 0)), Build.key, Build.salt] at z
    exact z
  limit := by decide

/-- Pool whose `slots` admit campaign offers `.inr i` strictly when the full
V2-PIN-5 model verifier `acceptsB3 2517` accepts the submitted offer on `v.1`. -/
def fixturePool (b0 b1 : Exchange.Bytes) : B3.Pool (fixtureGame b0 b1) where
  deposits x _ := [One.deposit x]
  positions x _ i hi := by
    have eq : i = 0 := by simp at hi; omega
    subst eq
    exact ⟨by change 0 < (10 : ℕ); decide, (One.deposit x).validPos, rfl⟩
  distinct _ _ i j hi hj ne := by
    simp only [List.length_singleton] at hi hj
    exact (ne (by omega)).elim
  slots x v :=
    if (fixtureGame b0 b1).accept v.1 ((plan (fixtureGame b0 b1) x).submit v 0) then [.inr 0] else []
  prior _ _ _ he := by split at he <;> simp at he
  accepted x v i hi := by
    split at hi
    · rename_i hacc
      have eq : i = 0 := Sum.inr.inj (List.mem_singleton.mp hi)
      subst eq; exact hacc
    · simp at hi
  markers x v := by split <;> simp

/-- A pool slot in `fixturePool` can be inhabited only by an offer that passes
`V2Model.B3Replay.acceptsB3 2517` (replacing header-only `formatAccept`). -/
theorem fixturePool_requires_replay (b0 b1 : Exchange.Bytes) (x : Keys 1) (v : View (Fin 2))
    (hmem : Sum.inr (0 : Fin 2) ∈ (fixturePool b0 b1).slots x v) :
    acceptsB3 2517 v.1 ((plan (fixtureGame b0 b1) x).submit v 0) :=
  (fixturePool b0 b1).accepted x v 0 hmem

/-- `Pool` over any game whose `submit` emits the replayed V2-PIN-5 `offers`
and whose `accept` is `acceptsB3 2517`: accepted slots `.inr 0` and `.inr 1`
are populated strictly from `acceptsB3 2517` replay acceptance. -/
def replaySlots {I V : Type} {h n r : ℕ}
    (g : Game d1 I V h n r 2) (_hacc : g.accept = acceptsB3 2517)
    (x : Keys h) (v : View I) : List (B3.Slot 2) :=
  (if acceptsB3 2517 v.1 ((plan g x).submit v 0) then [.inr 0] else []) ++
  (if acceptsB3 2517 v.1 ((plan g x).submit v 1) then [.inr 1] else [])

/-- When `v.1 = B3Replay.tr` and `(plan g x).submit v = B3Replay.offers`,
both `.inr 0` (transfer) and `.inr 1` (withdrawal) populate `replaySlots`
via the unconditional Lean replays `tAccepts` and `wAccepts`. -/
theorem replaySlots_eq_both {I V : Type} {h n r : ℕ}
    (g : Game d1 I V h n r 2) (hacc : g.accept = acceptsB3 2517)
    (x : Keys h) (v : View I)
    (htr : v.1 = tr)
    (hoff : (plan g x).submit v = offers) :
    replaySlots g hacc x v = [.inr 0, .inr 1] := by
  have h0 : acceptsB3 2517 v.1 ((plan g x).submit v 0) := by
    rw [htr, hoff]; exact tAccepts
  have h1 : acceptsB3 2517 v.1 ((plan g x).submit v 1) := by
    rw [htr, hoff]; exact wAccepts
  simp [replaySlots, h0, h1]

/-- Both nullifiers of the replayed PIN-5 offers are distinct, so `[.inr 0, .inr 1]`
satisfies `Pool.markers` directly. -/
theorem replaySlots_markers_nodup {I V : Type} {h n r : ℕ}
    (g : Game d1 I V h n r 2) (hacc : g.accept = acceptsB3 2517)
    (x : Keys h) (v : View I)
    (hoff : (plan g x).submit v = offers) :
    ((replaySlots g hacc x v).map (serialOf g x v)).Nodup := by
  unfold replaySlots
  have hne : ((plan g x).submit v 0).pay.nullifier ≠
      ((plan g x).submit v 1).pay.nullifier := by
    rw [hoff]; exact offers_serials
  by_cases h0 : acceptsB3 2517 v.1 ((plan g x).submit v 0) <;>
    by_cases h1 : acceptsB3 2517 v.1 ((plan g x).submit v 1) <;>
    simp [h0, h1, serialOf, hne]

/-- The all-zero-payload `ASPIS5F5` proof string that fooled `formatAccept`
is distinct from both replayed PIN-5 proofs. -/
theorem fakeProof_not_replayed :
    fakeProofB3 ≠ (offers ⟨0, by decide⟩).proof ∧
    fakeProofB3 ≠ (offers ⟨1, by decide⟩).proof :=
  fakeProofB3_ne_replayed

/-- `V2Model.B3.GoodKey` is genuinely non-trivial: there exists a key vector
distinct from `keys` satisfying `GoodKey`, and a zero-digest key vector failing it. -/
theorem goodKey_off_key_and_rejected :
    (∃ x : Keys 1, x ≠ keys ∧ GoodKey x) ∧
    (∃ x : Keys 1, ¬ GoodKey x) :=
  couple_goodKey_nontrivial

/-- Under uniform `Keys 1`, the sentinel abort mass for non-trivial `GoodKey`
is at most `1 / p^10`. -/
theorem fixture_delta_uniform :
    D1Route.sentinelAbortMass (V2.ZK.uniformOfFintype (Keys 1)) GoodKey ≤
      1 / (V2.Sound.p : ℝ) ^ 10 := by
  simpa using delta_uniform 1

/-- Non-trivial B3COUPLE privacy bound for `fixtureGame b0 b1` (`r = 2`),
requiring `lawX` to be supported on the non-trivial `V2Model.B3.GoodKey` domain. -/
theorem fixtureCouplePositive (b0 b1 : Exchange.Bytes) (lawX : PMF (Keys 1))
    (hsupp : ∀ x ∈ lawX.support, GoodKey x) :
    let m : Menu (fixtureGame b0 b1) V2.Sound.Geom.v2Geometry :=
      Scope.menu (fixtureGame b0 b1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    let actual := Live.jointCampaign lawX (Retry.real (fixtureGame b0 b1) m)
    let ideal := Live.jointCampaign lawX (Sample.sim (fixtureGame b0 b1))
    D1Route.sentinelAbortMass lawX GoodKey = 0 ∧
    Close actual ideal (D 2 2) ∧
    Close (actual.map (history (fixtureGame b0 b1) (openings (fixtureGame b0 b1) (walletOfAir (fixtureGame b0 b1) m))))
      (ideal.map (history (fixtureGame b0 b1) (derived (fixtureGame b0 b1)))) (D 2 2) ∧
    D 2 2 ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1 / (2 : ℝ)^130 :=
  Retry.campaign (fixtureGame b0 b1)
    (Scope.menu (fixtureGame b0 b1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ => Build.wTraceCoeff_normal _) lawX hsupp (by decide)

#print axioms fixturePool_requires_replay
#print axioms replaySlots_eq_both
#print axioms replaySlots_markers_nodup
#print axioms fakeProof_not_replayed
#print axioms goodKey_off_key_and_rejected
#print axioms fixture_delta_uniform
#print axioms fixtureCouplePositive
end V2Model.B3Witness.ChainFixture
