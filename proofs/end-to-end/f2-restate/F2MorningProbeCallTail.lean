import F2MorningProbeView
import AspisRRRealSwap

/-! The original structural honest-call bound makes the simulator's
fallback seed outside the sampled call window unread on every branch. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble AspisRR.RealSwap
open AspisE2E.F2Count
open AspisE2E.WitnessHardnessN1 (Key)

variable {Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Pub Q A Ctx Seed)

/-- A verifier refusal still consumes the honest-call ordinal. The
original `CallsOK` predicate therefore bounds both branches uniformly. -/
theorem qrunJ_view_callsBelow (v w : WView Q A Seed) (x0 : Public) (n : Nat)
    (hO : v.oracle = w.oracle)
    (hSim : ∀ i < n, ∀ c r x ss,
      simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i) =
        simPhaseCall RP i c r x ss (w.simSamplerCoins i) (w.simCodeCoins i))
    (hOwn : ∀ i c x witness, E.ownProve c x witness (v.ownCoins i) = E.ownProve c x witness (w.ownCoins i))
    (p : Campaign Public Witness Req Pub Q A Ctx) (c : Ctx) (st : Store) (ss : SimStore)
    (i j o : Nat) (s : OracleState Q A) (h : CallsOK (fun k => k < n) p i) :
    qrunJ RP E v x0 p c st ss i j o s = qrunJ RP E w x0 p c st ss i j o s := by
  induction p generalizing c st ss i j o s with
  | stop => rfl
  | call r d k ih =>
    simp only [qrunJ]
    split <;> simp only [hSim i h.1, hO, ih, h.2]
  | ask _ _ ih | prove _ _ _ ih | submit _ _ ih =>
    simp only [qrunJ, hO, hOwn]
    congr 1
    apply ih
    exact h _
  | advance _ _ ih =>
    simp only [qrunJ]
    congr 1
    exact ih _ _ _ _ _ _ _ h

/-- Replace both simulator seed functions outside the finite replay
window. Own-prover seeds and the SHA table are retained here. -/
def withCallTail (v : WView Q A Seed) (n : Nat) (tail : Seed) : WView Q A Seed where
  oracle := v.oracle
  simSamplerCoins i := if i < n then v.simSamplerCoins i else tail
  simCodeCoins i := if i < n then v.simCodeCoins i else tail
  ownCoins := v.ownCoins

/-- Only the real projection needs to preserve the actual witness
journal. The key-recovery program still runs on arbitrary KDF replies. -/
theorem advTree_real_tail (v : WView Q A Seed) (n : Nat) (tail : Seed) (x0 : Public)
    (ctx : Ctx) (p : Explicit Public Witness Req Pub Q A Ctx) (F : Point → Key)
    (O : Ctx → Req → Option Public) (h : CallsBelow n (forget F p)) :
    (advTree RP E ctx x0 v p).eval (Function.uncurry O) F =
      (advTree RP E ctx x0 (withCallTail v n tail) p).eval (Function.uncurry O) F := by
  rw [← qeval_erase O F, ← qeval_erase O F]
  simp only [advTree, erase_compileJ]
  have hj := qrunJ_view_callsBelow RP E v (withCallTail v n tail) x0 n rfl
    (fun i hi _ _ _ _ => by simp only [withCallTail, ite_eq_left hi])
    (fun _ _ _ _ => rfl) (forget F p) ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty h
  rw [hj]

#print axioms qrunJ_view_callsBelow
#print axioms advTree_real_tail
end AspisE2E.F2Morning.Probe
