import PlatformWord
import AllPayStore
import CpAlignPrecheck
import CpAlignNoTermAbstract

/-!
# CpAlign Part 1c: Complete `Terminal21` Classification & `hNoTerm` Discharge (`CpAlignNoTerm`)

Instantiates `CpAlignNoTermAbstract.rowQuickInputAllSlots_ne_terminal_arithmetic` on `compiledRow c`
via `AllPay.original_at_store` (keeping concrete compiler records opaque) and combines with
`CpAlignPrecheck.callCode21_env_safe` to prove:
- `attemptCode21_ne_terminal_arithmetic`: all 8 Aspis-code / arithmetic / allocation `Terminal21`
  constructors are IMPOSSIBLE on every attempt `k`, every `store`, every `pc`, every `H`.
- `honestCall21_terminal_only_env`: `honestCall21` can ONLY terminate on `.entropyOS`,
  `.entropyZero`, or `.reservation`.
- `honestCall21_no_terminal`: complete discharge of `hNoTerm` under `FreshCallEnvOk c pc`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Repair
open PTOP.ComposeTerminal31P PTOP.ComposeCheckZero
open PTOP.AspisPrivacyCertificate50P
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open V1Close
open CpLink

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private theorem witnessClear_of_original
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool}
    (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (st0 : WalletStore)
    (h0 : OriginalHypotheses (ManySpend.AdaptivePublic.candidateData P aw ae w x st0)) :
    witnessValidClear_added pivot P.g P.base (protocolLayout P) P.words P.tower
      w.pre w.index w.variant P.terminal :=
  ⟨h0.nodes_distinct_added, h0.helper_balance_added, h0.material_degree_added,
   h0.material_cube_clear_added, h0.padding_support_added, h0.padding_total_added⟩

theorem attemptCode21_ne_terminal_arithmetic
    (c : CompiledPayment)
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (pc : PC50) (H : Hash) (k : Nat) (store : Store)
    (tag : Terminal21) (hArith : arithmeticClass31 tag) :
    (eval H (attemptCode21 (attemptInput c pc) k store)).2.outcome ≠ .terminal tag := by
  have h0 := AllPay.original_at_store c.effects c.payment c.compiled
    platform reserve htz returned haw hae ⟨[], c.effects.history⟩
  have hw := witnessClear_of_original _ _ _ _ _ _ h0
  exact rowQuickInputAllSlots_ne_terminal_arithmetic Compile.maskPivot (compiledRow c)
    realModelGuard4 realModelNonDegenerateCheck pc hw haw hae H k store tag hArith

/-- Lifts single-attempt terminal exclusion across `callCode21`. -/
theorem callCode21_ne_terminal_of_attempt
    {C D : Type} (s : CallInputs21 C D) (H : Hash)
    (fuel k0 : Nat) (store0 : Store) (tag : Terminal21)
    (hstep : ∀ k store, (eval H (attemptCode21 s k store)).2.outcome ≠ .terminal tag) :
    (eval H (callCode21 s fuel k0 store0)).2.outcome ≠ .terminal tag := by
  induction fuel generalizing k0 store0 with
  | zero => simp [callCode_eval21, callAnswers21]
  | succ n ih =>
    rw [callCode_eval21]; dsimp only [callAnswers21]
    cases ho : (attemptAnswers21 H s k0 store0).2.outcome with
    | refused _ =>
      dsimp only [prependAttempt21]
      have htail := ih (k0 + 1) (attemptAnswers21 H s k0 store0).2.store
      rw [callCode_eval21] at htail
      exact htail
    | terminal why =>
      simp only [terminalCall21, terminalOutcome21, ho]
      intro heq
      have htag : why = tag := CallOutcome21.terminal.inj heq
      subst htag
      exact hstep k0 store0 ho
    | published _ =>
      simp only [terminalCall21, terminalOutcome21, ho]
      intro h; cases h

/-- **Unconditional classification of `Terminal21` on `honestCall21`**:
NONE of the 8 Aspis-code / arithmetic / allocation terminal tags can occur; the ONLY terminal
outcomes `honestCall21` can return are `.entropyOS`, `.entropyZero`, or `.reservation`. -/
theorem honestCall21_terminal_only_env
    (c : CompiledPayment)
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (pc : PC50) (store : Store) (H : Hash) (why : Terminal21)
    (hterm : (eval H (honestCall21 (attemptInput c pc) store)).2.outcome = .terminal why) :
    why = .entropyOS ∨ why = .entropyZero ∨ why = .reservation := by
  by_cases hA : arithmeticClass31 why
  · exfalso
    exact callCode21_ne_terminal_of_attempt (attemptInput c pc) H 8 0 store why
      (fun k st => attemptCode21_ne_terminal_arithmetic c platform reserve
        htz returned haw hae pc H k st why hA)
      hterm
  · cases why with
    | entropyOS => exact Or.inl rfl
    | entropyZero => exact Or.inr (Or.inl rfl)
    | reservation => exact Or.inr (Or.inr rfl)
    | helperPublic | padding | helperLength | helperSum | boundary _ | terminal
    | weightsAllocation | evaluationAllocation => exact absurd trivial hA

/-- **Complete Discharge of `hNoTerm` under `FreshCallEnvOk c pc`**:
for every compiled payment `c`, total allocations (`haw`, `hae`), and environment-ok coins
(`FreshCallEnvOk c pc`), `honestCall21 (attemptInput c pc) []` NEVER returns `.terminal why`. -/
theorem honestCall21_no_terminal
    (c : CompiledPayment)
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (pc : PC50)
    (hEnv : FreshCallEnvOk c pc)
    (H : Hash) :
    ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why := by
  rintro ⟨why, hterm⟩
  have hcls := honestCall21_terminal_only_env c platform reserve
    htz returned haw hae pc [] H why hterm
  obtain ⟨hnoOS, hnoZero, hnoRes⟩ :=
    callCode21_env_safe c pc hEnv H 8 0 (by omega) [] (by intro _ h; cases h)
  rcases hcls with rfl | rfl | rfl
  · exact hnoOS hterm
  · exact hnoZero hterm
  · exact hnoRes hterm

#print axioms attemptCode21_ne_terminal_arithmetic
#print axioms honestCall21_terminal_only_env
#print axioms honestCall21_no_terminal

end CpAlign
end
