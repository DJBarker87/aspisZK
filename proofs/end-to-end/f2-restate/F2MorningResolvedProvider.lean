import F2MorningCountedSelectedStep

/-! A change of simulator code only at the resolved public statement
preserves the entire counted query program. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.IdealKeyRecovery AspisE2E.F2WitnessIdeal

private theorem kq_map_comp {R S T : Type} (p : KQ R) (f : R → S) (g : S → T) :
    (p.map f).map g = p.map (fun r => g (f r)) := by
  induction p with
  | ret => rfl
  | query _ _ ih =>
    simp only [QProg.map, QProg.bind]
    congr 1
    funext y
    exact ih y

theorem toKQ_push {Ctx Req Public R S : Type} (O : Ctx × Req → Option Public)
    (p : Tree Ctx Req Public R) (f : R → S) :
    (push p f).toKQ O = (p.toKQ O).map (fun z => (f z.1,z.2)) := by
  induction p with
  | done => rfl
  | pub q k ih =>
    simp only [push, Inter.toKQ, ih, kq_map_comp]
  | kdf q k ih =>
    simp only [push, Inter.toKQ, QProg.map, QProg.bind]
    congr 1
    funext y
    exact ih y

variable {Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP RP' : ProgProvider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Pub Q A Ctx Seed)

/-- Compare only the public replies that the supplied public oracle
actually returns. All KDF branches remain open in the resulting tree. -/
theorem compileJ_resolved_congr (hBase : RP.base = RP'.base)
    (O : Ctx × Req → Option Public) (v : WView Q A Seed) (x0 : Public)
    (hSim : ∀ i c r ss, RP.base.allowed c r →
      simPhaseCall RP i c r ((O (c,r)).getD x0) ss (v.simSamplerCoins i) (v.simCodeCoins i) =
      simPhaseCall RP' i c r ((O (c,r)).getD x0) ss (v.simSamplerCoins i) (v.simCodeCoins i))
    (p : Explicit Public Witness Req Pub Q A Ctx) (c : Ctx) (st : Store) (ss : SimStore)
    (i j o : Nat) (s : OracleState Q A) :
    (compileJ RP E v x0 p c st ss i j o s).toKQ O =
      (compileJ RP' E v x0 p c st ss i j o s).toKQ O := by
  induction p generalizing c st ss i j o s with
  | stop => rfl
  | call r deliver next ih =>
    simp only [compileJ]
    letI := RP.base.allowedDecidable c r
    by_cases h : RP.base.allowed c r
    · have hd := decide_eq_true h
      simp only [← hBase, hd, ↓reduceIte, Inter.toKQ, hSim i c r ss h]
      rw [toKQ_push, toKQ_push, ih]
    · have hd := decide_eq_false h
      simp only [← hBase, hd, Bool.false_eq_true, ↓reduceIte]
      rw [toKQ_push, toKQ_push, ih]
  | prove x w _ ih =>
    have hd := congrArg (fun (base : Provider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample) =>
      @decide (base.relation x w) (base.relationDecidable x w)) hBase
    simp only [compileJ, hd, hBase, toKQ_push, ih]
  | ask _ _ ih | submit _ _ ih | advance _ _ ih =>
    simp only [compileJ, hBase, toKQ_push, ih]
  | kdf _ _ ih =>
    simp only [compileJ, Inter.toKQ, ih]

#print axioms compileJ_resolved_congr
end AspisE2E.F2Morning.Probe
