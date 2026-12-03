import AspisRRTableDispatch
import AspisRRFixCSwap
import RplPremBridge

/-! Abstract table-provider seam (`tbl3`, Item 3: `ProviderPatchCapBelow`):
for ANY provider `T` with `RowDispatch prm T`:
- `abs_providerPatchCapBelow_120`: sharp O(1) cap `120` (constant in `m`);
- `abs_providerPatchCapBelow_10464`: cap `10464`;
- `abs_providerPatchCapBelow_mul`: cap `m * 10464` (using `0 < m` from `disp.lookup a.statement`).

Dispatches directly to `ManySpend.RplPrem.hPatchCap` at row `j := disp.lookup a.statement`
using `disp.sampler_eq`, `disp.code_eq`, and `disp.simProj_simOf`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.Table

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealHidden AspisRR.BlitzGlue AspisRR.FixC.Swap
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.T1AssemblyPivot PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl

section AbsCap

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (prm : Fin m → RowParams pivot F E)
    {TSeed Sample TSim : Type}
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (disp : RowDispatch prm T)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

private def dummyRplProviderCap (j : Fin m) (c : Unit) (r : ManySpend.Request) :
    ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore (RowSeed (prm j)) PC50 (PC50 × RowTape (prm j)) :=
  let p := prm j
  ManySpend.Rpl.provider pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
    (fun _ => (0, 0)) (fun _ _ => false) (fun _ => false) p.serialize p.variant p.available
    (fun _ => T.base.witnessFor () c r) (fun _ => False)
    (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
    T.base.initial T.base.simInitial T.base.cost T.base.charges T.exposed

include disp

private theorem abs_preTrace_eq_row
    (i : Nat) (c : Unit) (r : ManySpend.Request) (x : AspisRR.Public)
    (ss : WalletStore) (sc cc : TSeed) :
    let j := disp.lookup x
    preTrace T i c r x ss sc cc =
      preTrace (dummyRplProviderCap prm T j c r) i c r x ss (disp.proj j sc) (disp.proj j cc) := by
  dsimp only [preTrace]
  rw [disp.sampler_eq i c r x ss sc]
  change PTrace.mark (.samplerStarts i)
      (PTrace.mark (.codeStarts i)
        (plift (.simulator i .code) (T.simulateP.code i c r x (disp.simOf sc) ss cc))) =
    PTrace.mark (.samplerStarts i)
      (PTrace.mark (.codeStarts i)
        (plift (.simulator i .code)
          ((prm (disp.lookup x)).phases.code i c r x
            ((disp.proj (disp.lookup x) sc).simCoins, (disp.proj (disp.lookup x) sc).publicTape)
            ss (disp.proj (disp.lookup x) cc))))
  rw [disp.code_eq i c r x (disp.simOf sc) ss cc, disp.simProj_simOf (disp.lookup x) sc]

/-- (3a) Sharp O(1) `ProviderPatchCapBelow` (`P = 120`, constant in `m`) for any `T` with `RowDispatch`. -/
theorem abs_providerPatchCapBelow_120 (n : Nat) :
    ProviderPatchCapBelow T n 120 :=
  fun i _ a =>
    let j := disp.lookup a.statement
    let p := prm j
    let hrow := ManySpend.RplPrem.hPatchCap pivot p.g p.base p.words p.layout p.tower p.ext
      p.terminal p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
      (fun _ => (0, 0)) (fun _ _ => false) (fun _ => false) p.serialize p.variant p.available
      (fun _ => T.base.witnessFor () a.context a.request) (fun _ => False)
      (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
      T.base.initial T.base.simInitial T.base.cost T.base.charges T.exposed i
      ⟨a.context, a.request, a.statement, a.store,
        disp.proj j a.samplerCoins, disp.proj j a.codeCoins, a.oracle, a.state⟩
    Eq.mp
      (congrArg (fun pt => ((pt.runFrom a.oracle a.state).result.1.2).length ≤ 120)
        (abs_preTrace_eq_row prm T disp i a.context a.request a.statement a.store
          a.samplerCoins a.codeCoins).symm)
      hrow

/-- (3b) O(1) `ProviderPatchCapBelow` at `10464`. -/
theorem abs_providerPatchCapBelow_10464 (n : Nat) :
    ProviderPatchCapBelow T n 10464 :=
  fun i hi a =>
    Nat.le_trans
      (abs_providerPatchCapBelow_120 prm T disp n i hi a)
      (Nat.le_add_right 120 10344)

/-- (3c) `ProviderPatchCapBelow` at `m * 10464` (using `0 < m` from `disp.lookup a.statement : Fin m`). -/
theorem abs_providerPatchCapBelow_mul (n : Nat) :
    ProviderPatchCapBelow T n (m * 10464) :=
  fun i hi a =>
    Nat.le_trans
      (abs_providerPatchCapBelow_10464 prm T disp n i hi a)
      (Nat.one_mul 10464 ▸
        Nat.mul_le_mul_right 10464
          (Nat.succ_le_of_lt
            (Nat.lt_of_le_of_lt (Nat.zero_le (disp.lookup a.statement).val)
              (disp.lookup a.statement).isLt)))

end AbsCap

#check @abs_providerPatchCapBelow_120
#check @abs_providerPatchCapBelow_10464
#check @abs_providerPatchCapBelow_mul

#print axioms abs_providerPatchCapBelow_120
#print axioms abs_providerPatchCapBelow_10464
#print axioms abs_providerPatchCapBelow_mul

end AspisRR.Table
