import AspisRRTableDispatch
import AspisRRFixBProv
import RplPremLabels
import RplRootData

/-! Abstract table-provider seam (`tbl3`, Item 2a: `absLabels` and `PatchAnswersCoinOnly`):
for ANY provider `T` with `RowDispatch prm T`:
- `absLabels`: coin-only combined per-call label list across all `m` rows
  (`allAttemptLabels` 960 + `fixedCallTargets` 9504 = 10464 per row, total `m * 10464`, linear in `m`);
- `absLabels_length`: exact length `m * 10464`;
- `allAttemptLabels_mem_absLabels`, `fixedCallTargets_mem_absLabels`;
- `abs_patchAnswersCoinOnly`: `AspisRR.FixB.PatchAnswersCoinOnly T n (m * 10464) (absLabels prm T disp)`.

Kept separate from `AspisRRTableAbsCall` (`AspisRRSeam2Call`) to stay comfortably below `-M5000`. -/

set_option autoImplicit false
set_option linter.all false
noncomputable section
open Classical

namespace AspisRR.Table

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.FixB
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
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root
open ManySpend.RplPrem.Labels

private theorem list_flatMap_length_eq_lbl {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) : ∀ (xs : List α), (xs.flatMap f).length = xs.length * k
  | [] => (Nat.zero_mul k).symm
  | x :: xs =>
    Eq.trans List.length_append
      (Eq.trans (congrArg (· + (xs.flatMap f).length) (hf x))
        (Eq.trans (congrArg (k + ·) (list_flatMap_length_eq_lbl f k hf xs))
          (Eq.trans (Nat.add_comm k (xs.length * k)) (Nat.succ_mul xs.length k).symm)))

private theorem combAllOut_lbl {Q A R : Type} {P₁ P₂ P₃ : R → Prop}
    (h : ∀ w, P₁ w → P₂ w → P₃ w) :
    ∀ (prog : HonestCall.Program Q A R),
      ManySpend.RplPrem.AllOut P₁ prog →
      ManySpend.RplPrem.AllOut P₂ prog →
      AspisRR.RealReuse.AllOut P₃ prog
  | .done w, h1, h2 => h w h1 h2
  | .ask _ next, h1, h2 => fun a => combAllOut_lbl h (next a) (h1 a) (h2 a)

section AbsLabels

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (prm : Fin m → RowParams pivot F E)
    {TSeed Sample TSim : Type}
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (disp : RowDispatch prm T)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Coin-only combined label list across all `m` rows (`m * 10464` states, linear in `m`):
for each row `rIdx : Fin m`, the 960 attempt patch labels plus 9504 below-root frontier targets
of `(disp.proj rIdx sc).publicTape`. -/
def absLabels (_ : Nat) (sc _ : TSeed) : List State :=
  (List.finRange m).flatMap fun rIdx =>
    let p := prm rIdx
    allAttemptLabels pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
      p.queryPoint p.foldPoint (disp.proj rIdx sc).publicTape ++
    fixedCallTargets pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
      p.queryPoint p.foldPoint (disp.proj rIdx sc).publicTape

theorem absLabels_length (i : Nat) (sc cc : TSeed) :
    (absLabels prm T disp i sc cc).length = m * 10464 :=
  Eq.trans
    (list_flatMap_length_eq_lbl
      (fun rIdx : Fin m =>
        let p := prm rIdx
        allAttemptLabels pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
          p.queryPoint p.foldPoint (disp.proj rIdx sc).publicTape ++
        fixedCallTargets pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
          p.queryPoint p.foldPoint (disp.proj rIdx sc).publicTape)
      10464
      (fun rIdx =>
        let p := prm rIdx
        Eq.trans List.length_append
          (Eq.trans
            (congrArg (· + (fixedCallTargets pivot p.g p.base p.words p.layout p.tower p.ext
              p.terminal p.queryPoint p.foldPoint (disp.proj rIdx sc).publicTape).length)
              (allAttemptLabels_length pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
                p.queryPoint p.foldPoint (disp.proj rIdx sc).publicTape))
            (congrArg (960 + ·)
              (fixedCallTargets_length pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
                p.queryPoint p.foldPoint (disp.proj rIdx sc).publicTape))))
      (List.finRange m))
    (congrArg (· * 10464) List.length_finRange)

theorem allAttemptLabels_mem_absLabels (i : Nat) (sc cc : TSeed) (rIdx : Fin m) :
    let p := prm rIdx
    ∀ y ∈ allAttemptLabels pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint (disp.proj rIdx sc).publicTape,
      y ∈ absLabels prm T disp i sc cc :=
  fun _ hy =>
    List.mem_flatMap.mpr ⟨rIdx, List.mem_finRange rIdx, List.mem_append.mpr (Or.inl hy)⟩

theorem fixedCallTargets_mem_absLabels (i : Nat) (sc cc : TSeed) (rIdx : Fin m) :
    let p := prm rIdx
    ∀ y ∈ fixedCallTargets pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint (disp.proj rIdx sc).publicTape,
      y ∈ absLabels prm T disp i sc cc :=
  fun _ hy =>
    List.mem_flatMap.mpr ⟨rIdx, List.mem_finRange rIdx, List.mem_append.mpr (Or.inr hy)⟩

/-- (2a) `PatchAnswersCoinOnly` for abstract table provider `T` at `absLabels` with
`P := m * 10464` (linear in `m`). -/
theorem abs_patchAnswersCoinOnly (n : Nat) :
    AspisRR.FixB.PatchAnswersCoinOnly T n (m * 10464) (absLabels prm T disp) :=
  And.intro
    (fun i _ sc cc => Nat.le_of_eq (absLabels_length prm T disp i sc cc))
    (fun i _ c r x ss sc cc => by
      rw [disp.sampler_eq i c r x ss sc]
      change AspisRR.RealReuse.AllOut _ (T.simulateP.code i c r x (disp.simOf sc) ss cc)
      rw [disp.code_eq i c r x (disp.simOf sc) ss cc, disp.simProj_simOf (disp.lookup x) sc]
      let rIdx := disp.lookup x
      let p := prm rIdx
      exact combAllOut_lbl
        (fun w h1 h2 qa hqa =>
          match hw : w.1.1 with
          | none => False.elim (List.not_mem_nil (h2 hw ▸ hqa))
          | some pub =>
            allAttemptLabels_mem_absLabels prm T disp i sc cc rIdx qa.2 (h1 pub hw qa hqa))
        (p.phases.code i c r x ((disp.proj rIdx sc).simCoins, (disp.proj rIdx sc).publicTape) ss
          (disp.proj rIdx cc))
        (provider_publish_labels_coin_only pivot p.g p.base p.words p.layout p.tower p.ext
          p.terminal p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
          (fun _ => (0, 0)) (fun _ _ => false) (fun _ => false) p.serialize p.variant p.available
          (fun _ => T.base.witnessFor () c r) (fun _ => False)
          (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
          T.base.initial T.base.simInitial T.base.cost T.base.charges T.exposed
          i c r x ((disp.proj rIdx sc).simCoins, (disp.proj rIdx sc).publicTape) ss (disp.proj rIdx cc))
        (provider_failed_empty_patch pivot p.g p.base p.words p.layout p.tower p.ext
          p.terminal p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
          (fun _ => (0, 0)) (fun _ _ => false) (fun _ => false) p.serialize p.variant p.available
          (fun _ => T.base.witnessFor () c r) (fun _ => False)
          (fun _ h => False.elim h.2) (fun _ h => False.elim h.2) (fun _ h => False.elim h.2)
          T.base.initial T.base.simInitial T.base.cost T.base.charges T.exposed
          i c r x ((disp.proj rIdx sc).simCoins, (disp.proj rIdx sc).publicTape) ss (disp.proj rIdx cc)))

end AbsLabels

#check @absLabels
#check @absLabels_length
#check @abs_patchAnswersCoinOnly

#print axioms absLabels_length
#print axioms abs_patchAnswersCoinOnly

end AspisRR.Table
