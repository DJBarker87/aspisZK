import SatEpsInstance
import R2LRepairHelperModel

/-!
# CpAlign Part 1b (Abstract): Arithmetic/Allocation `Terminal21` Exclusion (`CpAlignNoTermAbstract`)

Proves `rowQuickInputAllSlots_ne_terminal_arithmetic` strictly abstractly (zero concrete
compiler records, zero `ProverAspis.Funs` import): for ANY `row : ManySpend.Multi.Row pivot F E`
with `witnessValidClear_added` and total allocations (`haw`, `hae`), NONE of the 8 non-prelude
`Terminal21` constructors (`.helperPublic`, `.padding`, `.helperLength`, `.helperSum`,
`.boundary r`, `.terminal`, `.weightsAllocation`, `.evaluationAllocation`) can EVER occur on
ANY attempt `k`, ANY `store`, ANY `pc`, and ANY oracle `H`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open scoped BigOperators
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttempt PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeTerminal31P PTOP.ComposeCheckZero
open PTOP.AspisPrivacyCertificate50P
open PTOP.R2L.Repair
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open V1Close

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

theorem rowQuickInputAllSlots_ne_terminal_arithmetic
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool)
    (row : ManySpend.Multi.Row pivot F E)
    (g4 ndCheck : PublicChallenges7 → Bool)
    (pc : PC50)
    (wClear : witnessValidClear_added pivot row.protocol.g row.protocol.base
      (protocolLayout row.protocol) row.protocol.words row.protocol.tower
      row.witness.pre row.witness.index row.witness.variant row.protocol.terminal)
    (haw : ∀ m k, row.aw m k = true)
    (hae : ∀ q, row.ae q = true)
    (H : Hash) (k : Nat) (store : Store)
    (tag : Terminal21) (checked : arithmeticClass31 tag) :
    (eval H (attemptCode21
      (withCoins50 { rowQuickInputAllSlots (fun _ : Fin 1 => row) g4 0 with publicCheck := ndCheck } pc)
      k store)).2.outcome ≠ .terminal tag := by
  let P := row.protocol
  let R := canonicalRep22 P.base P.words P.tower
  let s := withCoins50 { rowQuickInputAllSlots (fun _ : Fin 1 => row) g4 0 with publicCheck := ndCheck } pc
  let S := instance23 pivot P.g P.base (protocolLayout P) P.words P.tower R P.ext
    row.witness.pre row.witness.index row.witness.variant P.terminal
    s.data row.publicInput row.wallet.history P.domain P.queryPoint P.foldPoint
    realModelEarlyGuard P.traceGuard g4 row.aw row.ae
  apply attempt_no_checked_of_arithmetic_clear s rfl
  · intro lam chi
    exact helperAllSlots23_ne_publicError pivot P.g (protocolLayout P) R
      row.witness.pre row.witness.index row.witness.variant lam chi
  · intro ready lam chi raw hh
    have hh23 : S.helper lam chi = .ok raw :=
      helperAllSlots23_ok_imp_helper23_ok pivot P.g (protocolLayout P) R
        row.witness.pre row.witness.index row.witness.variant lam chi raw hh
    obtain ⟨hs, hp, hl⟩ := eps_padding_length pivot P.g P.base (protocolLayout P)
      P.words P.tower P.ext row.witness.pre row.witness.index row.witness.variant P.terminal
      s.data row.publicInput row.wallet.history P.domain P.queryPoint P.foldPoint
      realModelEarlyGuard P.traceGuard g4 row.aw row.ae wClear ready lam chi raw hh23
    have hsum := eps_helper_total pivot P.g P.base (protocolLayout P)
      P.words P.tower P.ext row.witness.pre row.witness.index row.witness.variant P.terminal
      s.data row.publicInput row.wallet.history P.domain P.queryPoint P.foldPoint
      realModelEarlyGuard P.traceGuard g4 row.aw row.ae wClear ready lam chi raw hs hh23 hp
    exact ⟨hs, hp, hl, hsum⟩
  · intro mat alpha ⟨raw, hraw⟩ hlen
    have hh23 : ∃ raw', S.helper mat.semantic.lambda mat.semantic.chi = .ok raw' :=
      ⟨raw, helperAllSlots23_ok_imp_helper23_ok pivot P.g (protocolLayout P) R
        row.witness.pre row.witness.index row.witness.variant _ _ raw hraw⟩
    have bi : ∀ v q, S.arith4.boundaryOk v q = decide (boundaryValue23 P.g R v = R q) := fun _ _ => rfl
    change (liftArith421 S.arith4).boundaryOk _ _ = true
    dsimp only [liftArith421]
    rw [bi]
    exact decide_eq_true (eps_boundaries pivot P.g P.base (protocolLayout P)
      P.words P.tower P.ext row.witness.pre row.witness.index row.witness.variant P.terminal
      s.data row.publicInput row.wallet.history P.domain P.queryPoint P.foldPoint
      realModelEarlyGuard P.traceGuard g4 row.aw row.ae wClear mat alpha hh23 hlen)
  · intro mat alpha ⟨raw, hraw⟩ hlen
    have hh23 : ∃ raw', S.helper mat.semantic.lambda mat.semantic.chi = .ok raw' :=
      ⟨raw, helperAllSlots23_ok_imp_helper23_ok pivot P.g (protocolLayout P) R
        row.witness.pre row.witness.index row.witness.variant _ _ raw hraw⟩
    have ti : ∀ z sem alpha q, (liftArith421 S.arith4).terminalOk z sem alpha q =
        decide (oracle23 P.g R P.terminal z (alpha.map R) = R q) := fun _ _ _ _ => rfl
    change (liftArith421 S.arith4).terminalOk _ _ _ _ = true
    rw [ti]
    exact decide_eq_true (eps_terminal_equality pivot P.g P.base (protocolLayout P)
      P.words P.tower P.ext row.witness.pre row.witness.index row.witness.variant P.terminal
      s.data row.publicInput row.wallet.history P.domain P.queryPoint P.foldPoint
      realModelEarlyGuard P.traceGuard g4 row.aw row.ae wClear mat alpha hh23 hlen)
  · intro m kap
    change (if row.aw m kap then some _ else none) ≠ none
    simp only [haw m kap, ite_true, ne_eq, reduceCtorEq, not_false_eq_true]
  · intro q
    change (if row.ae q then some _ else none) ≠ none
    simp only [hae q, ite_true, ne_eq, reduceCtorEq, not_false_eq_true]
  · exact checked

#print axioms rowQuickInputAllSlots_ne_terminal_arithmetic

end CpAlign
end
