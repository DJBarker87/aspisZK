import extract7.Example

/-!
# Adaptation of `Extract6RefProbe.probe_gap_example_is_nonadaptive` to `V2Model.Extract7.Example`

Each of the seven conjuncts from `Extract6RefProbe.probe_gap_example_is_nonadaptive`
is stated separately against `V2Model.Extract7.Example` and `V2Model.Extract7.Example.exampleRoute`
so Lean reports the exact failure on each conjunct.
-/

noncomputable section
namespace Extract7NonAdaptiveCheck
open V2Model V2Model.B3 V2Model.B3.Hist V2Model.B3Replay V2Model.Redirect3 V2Model.FG
open V2Model.Extract7 V2Model.B3Witness.ChainFixture
open V2.Sound V2.Sound.RO V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

-- Conjunct 1: wallet is no longer constant `Build.request (x 0)`.
theorem c1_wallet_is_build_request (x : Keys 1) (i : Fin 2) :
    Example.game.wallet x i = Build.request (x 0) :=
  rfl

-- Conjunct 2: payment kind differs from `Build.request (x 0)` (`chainGame.wallet`
-- slot 0 is a transfer with change 363; `Build.request` is a zero-change withdrawal).
theorem c2_wallet0_is_withdrawal (x : Keys 1) :
    (Example.game.wallet x 0).data.transfer = (Build.request (x 0)).data.transfer :=
  rfl

-- Conjunct 3: initial submit is no longer constant `B3Replay.offers`.
theorem c3_submit_is_constant
    (iv : Unit) (v : View (Fin 2)) (ds : List V2Model.Redirect3.Disclosure) :
    Example.game.submit iv v ds = B3Replay.offers :=
  rfl

-- Conjunct 4: adaptive `send` is no longer constant `B3Replay.offers`.
theorem c4_send_is_constant
    (iv : Unit) (v : View (Fin 2)) (ds : List V2Model.Redirect3.Disclosure)
    (y : Example.Reply) :
    Example.send iv v ds y = B3Replay.offers :=
  rfl

-- Conjunct 5: solver trace is no longer independent of `x` and `t`.
theorem c5_trace_is_constant (x x' : Keys 1) (t t' : Live.Tape 2 2) :
    Example.logs.trace (plan (Hist.extended Example.game Example.send) x) t =
      Example.logs.trace (plan (Hist.extended Example.game Example.send) x') t' :=
  rfl

-- Conjunct 6: answers are no longer constant `Extract6.Example.fixed`.
theorem c6_answers_is_constant (x : Keys 1) (t : Live.Tape 2 2) :
    answers (Hist.extended Example.game Example.send)
      (recovery (Hist.extended Example.game Example.send)
        (batch (Hist.extended Example.game Example.send) Example.logs
          (Joint3Wired.validateOf Example.game rfl))) (x, t) =
      Extract6.Example.fixed :=
  rfl

-- Conjunct 7: ideal guesser is no longer `fun _ _ _ _ => none`.
theorem c7_guess_is_none :
    Example.exampleRoute.guess = (fun _ _ _ _ => none) :=
  rfl

end Extract7NonAdaptiveCheck
