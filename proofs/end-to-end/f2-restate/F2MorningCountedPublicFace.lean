import F2MorningResolvedProvider
import AspisRRIndepGeneric

/-! The counted replay depends only on the used public callbacks. The
literal model own-prover callback returns bottom on both relation branches. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.Indep
open AspisE2E.F2Count AspisE2E.F2Reduction

variable {Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP RP' : ProgProvider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample)
variable (env : Environment Public Witness Pub Q A Ctx Seed)

private theorem own_program_bottom (b : Bool) {R : Type} (p : Program Q A (Option R))
    (h : p = .done none) : (if b then p else .done none) = .done none := by
  rw [h]
  exact ite_self _

/-- Unlike equality of whole providers, these premises only compare
the observations and actions that the actual counted replay uses. -/
theorem compileJ_public_face
    (hAllowed : ∀ c r, RP.base.allowed c r ↔ RP'.base.allowed c r)
    (hObs : RP.base.observeRead = RP'.base.observeRead)
    (hSimObs : RP.base.simObserveRead = RP'.base.simObserveRead)
    (hOwn : ∀ c x w sd, env.ownProve c x w sd = .done none)
    (O : Ctx × Req → Option Public) (v : WView Q A Seed) (x0 : Public)
    (hSim : ∀ i c r ss, RP.base.allowed c r →
      simPhaseCall RP i c r ((O (c,r)).getD x0) ss (v.simSamplerCoins i) (v.simCodeCoins i) =
      simPhaseCall RP' i c r ((O (c,r)).getD x0) ss (v.simSamplerCoins i) (v.simCodeCoins i))
    (p : Explicit Public Witness Req Pub Q A Ctx) (c : Ctx) (st : Store) (ss : SimStore)
    (i j o : Nat) (s : OracleState Q A) :
    (compileJ RP env v x0 p c st ss i j o s).toKQ O =
      (compileJ RP' env v x0 p c st ss i j o s).toKQ O := by
  have hx (R : Type) := external_eq_of_observe RP.base RP'.base hObs hSimObs (R := R)
  induction p generalizing c st ss i j o s with
  | stop => rfl
  | call r deliver next ih =>
    simp only [compileJ]
    have hEq := decide_eq_of_iff (RP.base.allowedDecidable c r) (RP'.base.allowedDecidable c r) (hAllowed c r)
    rw [← hEq]
    letI := RP.base.allowedDecidable c r
    by_cases h : RP.base.allowed c r
    · simp only [decide_eq_true h, ↓reduceIte, Inter.toKQ, hSim i c r ss h]
      rw [toKQ_push, toKQ_push, ih]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      rw [toKQ_push, toKQ_push, ih]
  | prove x w _ ih =>
    have h1 := own_program_bottom (@decide _ (RP.base.relationDecidable x w))
      (env.ownProve c x w (v.ownCoins o)) (hOwn c x w _)
    have h2 := own_program_bottom (@decide _ (RP'.base.relationDecidable x w))
      (env.ownProve c x w (v.ownCoins o)) (hOwn c x w _)
    simp only [compileJ, h1, h2, hx, toKQ_push, ih]
  | ask _ _ ih | submit _ _ ih | advance _ _ ih =>
    simp only [compileJ, hObs, hSimObs, hx, toKQ_push, ih]
  | kdf _ _ ih =>
    simp only [compileJ, Inter.toKQ, ih]

#print axioms compileJ_public_face
end AspisE2E.F2Morning.Probe
