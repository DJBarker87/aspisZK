import joint.ReplayInstance
import joint3.Combined

/-!
# Superseded PIN-4 replay wrapper (see `b3replay/Joint3Wired.lean` for V2-PIN-5)

Historical V2-PIN-4 (`ASPIS5F4`, `...-fg4`, `141` links, `215` active rows)
wrapper that wired `D1Replay.offers` into `D1Route.secureD1Adaptive` (not
`V2Model.B3.Joint3.joint`) and used the hardcoded two-proof lookup in
`joint/ReplayInstance.lean`. Superseded by `docs/v2-128/b3replay/Joint3Wired.lean`
against V2-PIN-5 (`ASPIS5F5`, `...-fg5`, `138` links, `213` active rows,
`pair_leaf_compress_24`).

Do not place this module and `b3replay`/`b3sound` on the same `LEAN_PATH`.
-/

noncomputable section
namespace V2Model.B3.Joint3.ReplayWired
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2Model.FG V2Model.Redirect3 V2Model.D1Route V2Model.D1Route.Linked V2Model.D1Replay
open V2Model.B3.Together.Replay
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pool-wide conservation across the replayed PIN-4 chain (`1,000 = 600 + 250 + 76 + 37 + 37`). -/
theorem pool_conserved :
    (Together.Replay.ledger.deposits.map fun d => d.value.val).sum =
      600 + 250 + withdrawalEntry.wit.changeValue.val +
      transferEntry.pub.feeAmount.val + withdrawalEntry.pub.feeAmount.val ∧
    (Together.Replay.ledger.deposits.map fun d => d.value.val).sum = 1000 :=
  ⟨ledger_conserved.1.trans (by
    rw [ledger_conserved.2.2.1, ledger_conserved.2.2.2.1]),
   ledger_conserved.2.1⟩

/-- Verified real-proof `Game` carrying `V2.Campaign.Pin3.accepts 2535`, the two real
65,372-byte offers `D1Replay.offers`, and the two real public payments. -/
def replayAccept : Trace → Offer → Prop := V2.Campaign.Pin3.accepts 2535

theorem replay_accepts_both (i : Fin 2) : replayAccept tr (offers i) :=
  acceptedPair.replay i

theorem replay_extract_nonempty (i : Fin 2) :
    ∃ e, extractFromTrace tr (offers i) = some e ∧
      ProfileSpendRelation (profile d1) e.pub e.wit ∧
      e.wit.changeValue.val ≠ 0 := by
  obtain ⟨e, he, _, hsp, hchg⟩ := replayed_acceptance_and_extraction.2.2.2.1 i
  exact ⟨e, he, hsp, hchg⟩

theorem replay_extract_rejects_empty (i : Fin 2) :
    extractFromTrace tr { offers i with proof := [] } = none :=
  extractFromTrace_rejects_empty_proof i

/-- Concrete PIN-4 `Pool` wiring for any `Linked.Scenario 2535` accepting `D1Replay.offers`
on `D1Replay.tr`: builds `Linked.Witness` directly from `D1Replay.acceptedPair` and
instantiates `D1Route.secureD1Adaptive` directly, proving slot settlement `[.inr 0, .inr 1]`,
valid two-spend ledger, the combined soundness/privacy bound, and pool-wide conservation
(`1,000 = 600 + 250 + 76 + 37 + 37`). -/
theorem wired_pin4_instance
    {S O : Type} [Fintype S] {Q u : ℕ} {curve : ℕ → ℚ}
    (g : Linked.Scenario 2535) (W : D1Route.Wallet g)
    (law : PMF (Keys 1)) (x : Keys 1) (v : View (Fin 2))
    (base : Redirect3.Pin.Pool g) (start : Linked.Initial g base x v)
    (w : Linked.Witness g W law x v)
    (reg : Registry g W (Linked.settle g W w base))
    (a : D1Route.Meter g W law Q)
    (checks : D1Route.Checks g W (Linked.settle g W w base) reg law Q u curve)
    (ideal : D1Route.Model (Live.simTapeJoint law 2 2535) (D1Route.candidates g W) S O 2 (Q + u)) :
    let p := Linked.settle g W w base
    let K := keyCost (1 + 5 * 2) 1 2 (Q + u) 6
    let F := fullBound 2 Q u 6 K curve
    let actual := D1Route.run g W law
    (p.slots x v = [.inr 0, .inr 1] ∧ ∀ i, g.accept v.1 ((plan g x).submit v i)) ∧
    (∀ sw, Redirect3.view g (D1Route.recovery g W) (x, sw) = v → (D1Route.recovery g W).ok x sw →
      let L := D1Route.ledger g W p (x, sw)
      LedgerValid (profile d1) L ∧
      L.spends = [D1Route.entry g W (x, sw) (.inr 0), D1Route.entry g W (x, sw) (.inr 1)]) ∧
    mass actual (D1Route.event (D1Route.unsound g W)) ≤ min 1 (Work.error 2 Q) ∧
    mass actual (D1Route.event (D1Route.joint g W p)) ≤ F ∧
    (Together.Replay.ledger.deposits.map fun d => d.value.val).sum = 1000 ∧
    (Together.Replay.ledger.deposits.map fun d => d.value.val).sum =
      600 + 250 + withdrawalEntry.wit.changeValue.val +
      transferEntry.pub.feeAmount.val + withdrawalEntry.pub.feeAmount.val := by
  let p := Linked.settle g W w base
  obtain ⟨hsound, _, _, _, hjoint, _⟩ := D1Route.secureD1Adaptive g W p law reg a checks ideal
  exact ⟨Linked.ordered g W w base start,
    fun sw seen ok => Linked.twoEntries g W w base start sw seen ok,
    hsound, hjoint, pool_conserved.2, pool_conserved.1⟩

/-- Witness that the imported `V2.Cost3` byte reader matches `V2-PIN-4` (`ASPIS5F4`)
and rejects `V2-PIN-5` (`ASPIS5F5`). -/
theorem reader_matches_pin4_not_pin5 :
    V2.Cost3.magicPrefix = "ASPIS5F4".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 ∧
    V2.Cost3.magicPrefix ≠ "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
  decide

#print axioms pool_conserved
#print axioms replay_accepts_both
#print axioms replay_extract_nonempty
#print axioms replay_extract_rejects_empty
#print axioms wired_pin4_instance
#print axioms reader_matches_pin4_not_pin5
end V2Model.B3.Joint3.ReplayWired
