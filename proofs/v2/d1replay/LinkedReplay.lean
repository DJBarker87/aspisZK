import d1replay.TAccept
import d1replay.WAccept
import d1route.Audit

/-!
# Linked `AcceptedPair` and `V2Model.D1Route.secureD1Adaptive` instantiation

Combines the two unconditional PIN-4 model-verifier accepted replays on the common
2,535-query trace `tr` (`tAccepts`, `wAccepts`) into `V2Model.D1Route.Linked.AcceptedPair`,
records the linked arithmetic chain (1,000 -> transfer 600 + change 363 + fee 37 ->
withdraw 250 + change 76 + fee 37), and instantiates `V2Model.D1Route.secureD1Adaptive`
at `h = 1`, `n = 2`, `r = 2535`, `k = 2` on the settled pool snapshot.
-/

noncomputable section
namespace V2Model.D1Replay
open V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3.Campaign.Seeded.Online.Wire (Result)
open V2Model.FG V2Model.Redirect3 V2Model.D1Route V2Model.D1Route.Linked
open V2.Campaign V2.Redirect2 V2.SimSound3 V2.ZK3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Both linked PIN-4 fixtures (`transfer 1a8abaac...`, `withdrawal 049373489...`)
are accepted by the model verifier on the same 2,535-query trace `tr`. -/
theorem acceptedPair : Linked.AcceptedPair 2535 tr offers where
  firstStatement := transfer_publicBytes_eq
  firstProof := rfl
  secondStatement := withdrawal_publicBytes_eq
  secondProof := rfl
  firstKind := rfl
  secondKind := rfl
  amount := rfl
  serials := offers_serials
  replay i := by
    fin_cases i
    · exact tAccepts
    · exact wAccepts

/-- Exact arithmetic consistency between the two concrete offers and `Linked.route`
(1,000 -> transfer 600 + change 363 + fee 37 -> withdraw 250 + change 76 + fee 37). -/
theorem linkedChainFacts :
    Linked.route.inVal 0 = (1000 : Fin (2 ^ 30)) ∧
    Linked.route.outVal 0 = (600 : Fin (2 ^ 30)) ∧
    Linked.route.chgVal 0 = (363 : Fin (2 ^ 30)) ∧
    Linked.route.feeVal 0 = (37 : Fin (2 ^ 30)) ∧
    Linked.route.inVal 1 = Linked.route.chgVal 0 ∧
    Linked.route.outVal 1 = (250 : Fin (2 ^ 30)) ∧
    Linked.route.chgVal 1 = (76 : Fin (2 ^ 30)) ∧
    Linked.route.feeVal 1 = (37 : Fin (2 ^ 30)) ∧
    transferPay.transfer = true ∧
    transferPay.asset = 77 ∧
    transferPay.fee = 37 ∧
    transferPay.amount = 0 ∧
    transferEnv.anchorSequence.val = 0 ∧
    withdrawalPay.transfer = false ∧
    withdrawalPay.asset = 77 ∧
    withdrawalPay.fee = 37 ∧
    withdrawalPay.amount = 250 ∧
    withdrawalEnv.anchorSequence.val = 1 ∧
    Linked.route.outVal 1 ≠ D1Inst.Chain.route.outVal 1 ∧
    Linked.route.chgVal 1 ≠ D1Inst.Chain.route.chgVal 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Linked.different.1, Linked.different.2⟩

/-- Assemble a `Linked.Witness` using the proved `acceptedPair` whenever the view
records `tr` and submits `offers`. -/
theorem mkWitness {g : Linked.Scenario 2535} {W : D1Route.Wallet g}
    {law : PMF (Keys 1)} {x : Keys 1} {v : View (Fin 2)}
    (htr : v.1 = tr)
    (hoffers : (plan g x).submit v = offers)
    (uniform : WalletKeysIndependentUniform law)
    (records : Linked.Records [] (g.strategy (g.initialView x)))
    (requests : v.2 = [1, 0])
    (outcomes : (x, Outcome.run (v.1, v.2, Result.proof 0 transferProof.data,
      Result.proof 0 withdrawalProof.data)) ∈ (run g W law).support)
    (first : g.spend x 0 = Linked.input)
    (second : g.spend x 1 = Linked.change)
    (values : W.value x = Linked.route.inVal)
    (requested : ∀ i, sameBytes ((plan g x).submit v i) (g.wallet x i)) :
    Linked.Witness g W law x v where
  uniform := uniform
  records := records
  requests := requests
  outcomes := outcomes
  first := first
  second := second
  values := values
  requested := requested
  accepted := by
    rw [htr, hoffers]
    exact acceptedPair

/-- Instantiate `V2Model.D1Route.secureD1Adaptive` at `h = 1`, `n = 2`, `r = 2535`, `k = 2`
using the settled pool snapshot from the proved linked accepted replays. The remaining
campaign-level hypotheses (`Wallet`, `Registry`, `Meter`, `Checks`, `Model`, and the
supported wallet outcome / initial deposit history) remain explicit premises. -/
theorem secureD1Linked
    {S O : Type} [Fintype S] {Q u : ℕ} {curve : ℕ → ℚ}
    (g : Linked.Scenario 2535) (W : D1Route.Wallet g)
    (law : PMF (Keys 1)) (x : Keys 1) (v : View (Fin 2))
    (base : Redirect3.Pin.Pool g) (start : Linked.Initial g base x v)
    (htr : v.1 = tr)
    (hoffers : (plan g x).submit v = offers)
    (uniform : WalletKeysIndependentUniform law)
    (records : Linked.Records [] (g.strategy (g.initialView x)))
    (requests : v.2 = [1, 0])
    (outcomes : (x, Outcome.run (v.1, v.2, Result.proof 0 transferProof.data,
      Result.proof 0 withdrawalProof.data)) ∈ (run g W law).support)
    (first : g.spend x 0 = Linked.input)
    (second : g.spend x 1 = Linked.change)
    (values : W.value x = Linked.route.inVal)
    (requested : ∀ i, sameBytes ((plan g x).submit v i) (g.wallet x i))
    (reg : Registry g W (Linked.settle g W (mkWitness htr hoffers uniform records requests outcomes first second values requested) base))
    (a : Meter g W law Q)
    (checks : Checks g W (Linked.settle g W (mkWitness htr hoffers uniform records requests outcomes first second values requested) base) reg law Q u curve)
    (ideal : Model (Live.simTapeJoint law 2 2535) (candidates g W) S O 2 (Q + u)) :
    let w := mkWitness htr hoffers uniform records requests outcomes first second values requested
    let p := Linked.settle g W w base
    let K := keyCost (1 + 5 * 2) 1 2 (Q + u) 6
    let F := fullBound 2 Q u 6 K curve
    let actual := run g W law
    let δ := sentinelAbortMass law (good g W)
    1 ≤ (2 : ℕ) ∧
    (p.slots x v = [.inr 0, .inr 1] ∧ ∀ i, g.accept v.1 ((plan g x).submit v i)) ∧
    (∀ sw, view g (recovery g W) (x, sw) = v → (recovery g W).ok x sw →
      let L := ledger g W p (x, sw)
      LedgerValid (profile d1) L ∧
      L.spends = [entry g W (x, sw) (.inr 0), entry g W (x, sw) (.inr 1)]) ∧
    (∀ t, 11 ≤ t → keyCost (1 + 5 * 2) 1 2 t 6 = ((22 * t + 3 : ℕ) : ℝ) / ((V2.Sound.p ^ 6 : ℕ) : ℝ)) ∧
    (mass actual (event (unsound g W)) ≤ min 1 (Work.error 2 Q) ∧
    mass actual (event (win g)) ≤ bound 2 Q u 6 K ∧
    Close actual (matched g W law) (pin3PrivacyBound 2 2535 0 0) ∧
    mass actual (event (D1.joint g (recovery g W) (history g W p reg) (spends g W))) ≤ F ∧
    mass actual (event (joint g W p)) ≤ F ∧
    mass actual isAbort = δ ∧
    Close actual (alwaysRun g law) (pin3PrivacyBound 2 2535 0 0 + δ) ∧
    mass actual (fun z => event (joint g W p) z ∨ isAbort z) ≤ min 1 (F + δ) ∧
    mass actual (event fun x v => altered g x v ∨ joint g W p x v) ≤
      min 1 (F + mass actual (event (conflict g)))) := by
  let w := mkWitness htr hoffers uniform records requests outcomes first second values requested
  let p := Linked.settle g W w base
  exact ⟨by decide,
    Linked.ordered g W w base start,
    fun sw seen ok => Linked.twoEntries g W w base start sw seen ok,
    fun _ ht => pairKey ht,
    D1Route.secureD1Adaptive g W p law reg a checks ideal⟩

#print axioms acceptedPair
#print axioms linkedChainFacts
#print axioms mkWitness
#print axioms secureD1Linked
end V2Model.D1Replay
