import E2ETheoremB5
import E2ETheoremB5RealCompile
import E2ETheoremA4WitnessV6

/-!
# E2ETheoremB5WitnessV6 — Pool-Executing, Positive-Query, Real-HKDF Witnesses for Theorems B5 and B6

Instantiates **EVERY hypothesis** of `AspisE2E.TheoremB5.theoremB5_inMemory` (3-round trace) and
`AspisE2E.TheoremB6.theoremB6_inMemory` (4-round trace with `AS8I` `SourceStart`, no `frameFacts`)
directly addressing every `AUDIT-B5` finding:

1. **Real Pool execution (`poolExecRunner`) and `PoolTreeStateInv` (`s0_v6`)**:
   - `s0_v6` satisfies `PoolTreeStateInv` (before and after fee debit) with all five release
     account sizes (`384` B master, 8 × `768` B lanes, `8,256` B root page, `208` B occupied
     marker, `0` B Pool-owned vault).
   - `poolExecRunner` genuinely executes `processTraceAt7S solanaSpec` and applies `fold32` on
     every committed Pool root, DISCHARGING `RuntimeFaithfulPool33S`,
     `AgaveExecutesPoolEntrypointRow` (Row 2), `PreprocessFeePayerOwnerRow` (Row 1),
     `preprocess13`, `FailedTransactionRow43`, `hNoLoadDep`, `hNoLoadRej`, `hNatRent`, and
     `hNatInit`.
2. **Genuine deposit and withdrawal commits**:
   - Deposit `cDep` (`AS8D`) genuinely commits (`txDep.1.committed = true`) and updates account
     state via `fold32 ... logDep`.
   - Withdrawal `cWdr` (`ASQ8`) genuinely commits at accepting oracle `H0`
     (`txWdr.1.committed = true`), updates account state via `fold32 ... logWdr`, appends its
     nullifier `nWdr` into `committedNullifiersForMaster ks.pool ks.master (fullTs ... H0)`
     (`≠ []`), and populates `extractedPoolCalls ks.pool ...` (`≠ []`).
   - Rejected `[0, 0, 0, 0]` `cRej` unconditionally rolls back (`txRej.1.committed = false`).
3. **Every query count strictly positive**:
   - `NU = 2 > 0`, `nNotes = 2 > 0`, `nPre = 1 > 0` (B5) / `nPre = 2 > 0` (B6), `nCamp = 2 > 0`;
   - `b = { work := 1588, submissions := 3, calls := 1, total := 1592 }` (B5) /
     `{ work := 1588, submissions := 4, calls := 1, total := 1593 }` (B6), with 1 explicit
     attacker SHA-256 query (`attQuery6`) and 1 explicit attacker KDF-oracle query
     (`attKdfPoint6`) in `witnessUadv6` before `cRej`;
   - `t = 1024 > 0`, `Q_hkdf = 8 > 0`, `QA = 1 > 0`, `Q_P_adv = 1 > 0`, `Q_P_hon = 10000 > 0`.
4. **Real HKDF-SHA256 wallet key law (`Phi_real := realWalletPhi6 ≠ Phi_ideal`)**:
   - Proves `realWalletPhi6 ≠ idealKeyProduct (point ()) 2` via `realWalletPhi6_ne_ideal` and
     uses the adopted HKDF-SHA256 PRF assumption at `(t = 1024, Q_hkdf = 8)` (no `Phi_real =
     Phi_ideal` degeneracy).
5. **Real frozen-release compiler (`realCompiledPayment`)**:
   - Column 8 length = `1024`, `I3.CompileReturn32` PROVED from `std : StdRows3` alone.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.TheoremB5WitnessV6

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open ProverAspis PVQM31
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.NativeSol AspisRefine.BorrowFix43
open AspisSequenceInvariants.PoolSeq4 AspisSequenceInvariants.PoolSeq4.PortS
open AspisSequenceInvariants.PoolSeq58V3 (NullifierWords)
open AspisR1 OraclePortStoredExperimentC4 SpendRelation AspisWideTower CompPoly
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisE2E.ForestBase (HasNonzeroByte)
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G3
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded
open AspisE2E.TheoremA
open AspisE2E.TheoremB2Repair
open AspisE2E.TheoremB3 (toHonestProg toV8Prog callReceiptContext extractedPoolCalls)
open AspisE2E.TheoremB3.UnifiedAdversary (lookupShaHist)
open AspisE2E.TheoremB4
open AspisE2E.TheoremB5
open AspisE2E.TheoremB5.RealCompile
open AspisE2E.PoolExecWitness
open AspisE2E.TheoremA4WitnessV6
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2WitnessIdeal (KDFRandomOracle realKDF)
open AspisE2E.F2Keyed
open AspisE2E.F2Fac (wordsOf typed erase mask)
open AspisE2E.F2Night (traceInputKey traceInputSalt)
open AspisE2E.F2Morning (traceMaskSalts PreparedWalletPlan)
open AspisE2E.F2Morning.Driver (OwnDriver)
open AspisE2E.HKDFKeyIndep (HKDFKeyIndependence epsSha256Prf idealKeyProduct pushLaw)
open AspisE2E.F2Average AspisE2E.F2Morning.Probe
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure PTOP.R2L.FixWrap
open PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.R2L.Inhab3 (StdRows3)
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P (PC50)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem ManySpend.RrFix
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRREnv AspisRROwnFree AspisRRIdxGame AspisRRIdxFinal
open AspisRRPage AspisRRFastDec AspisRRPageOut AspisRRPageOut2Call AspisRRPageOut3Call AspisRRPageOut3Final7

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal compiledRow
  compactProofVecOfPublication Finset.univ Fintype.card Finset.biUnion idxTableCarrier
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
  MultiTable.provider MultiRpl.provider restoreView witnessPacket
  campaignEscapes Law.sigmaD AspisE2E.HKDFKeyIndep.uniformKeys idealKeyProduct pushLaw
  observeTheftPkProbeQAlg5 observeTheftCollisionStrategy5 observeCommonLaw
  realWalletPhi6 deriveRealWalletKey

/-! ## 1. Real-Compiler Schedule, Positive-Query Adversary, and Factored Mask Plan -/

abbrev WitnessI6 := Unit × (Fin 2 → Key)
abbrev WitnessViewAux6 := Unit ⊕ Key

def defaultState6 : State := fun _ => 0

def witnessBaseLaw6 : Law Unit := point ()
def witnessKey6 (i : WitnessI6) (u : Fin 2) : Key := i.2 u

/-- **Real frozen-release compiled payment schedule** (column 8 length = 1,024, `CompileReturn32`
proved from `std : StdRows3`). -/
def witnessSched6 (std : StdRows3) (salt0 : Key) (i : WitnessI6) : List CompiledPayment :=
  [realCompiledPayment std (i.2 0) salt0]

def witnessOwnerOf6 (std : StdRows3) (salt0 : Key) (i : WitnessI6) :
    Fin (witnessSched6 std salt0 i).length → Fin 2 := fun _ => 0

def witnessExtra6 (salt1 : Key) (i : WitnessI6) : List (Key × Key) :=
  [(i.2 1, salt1)]

lemma witnessSched6_pos (std : StdRows3) (salt0 : Key) (i : WitnessI6) :
    0 < (witnessSched6 std salt0 i).length := by
  simp [witnessSched6]

private lemma witnessSched6_j_zero (std : StdRows3) (salt0 : Key) (i : WitnessI6)
    (j : Fin (witnessSched6 std salt0 i).length) : j.val = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)

lemma witnessSched6_distinct (std : StdRows3) (salt0 : Key) (i : WitnessI6) :
    Function.Injective (fun j : Fin (witnessSched6 std salt0 i).length =>
      (compiledRows (witnessSched6 std salt0 i) j).publicInput) := by
  intro a b _
  exact Fin.ext (by
    have ha := witnessSched6_j_zero std salt0 i a
    have hb := witnessSched6_j_zero std salt0 i b
    omega)

theorem witnessSched6_returned (std : StdRows3) (salt0 : Key) (i : WitnessI6)
    (j : Fin (witnessSched6 std salt0 i).length) :
    I3.CompileReturn32
      ((witnessSched6 std salt0 i)[j.val]'j.isLt).payment
      ((witnessSched6 std salt0 i)[j.val]'j.isLt).compiled := by
  have hj := witnessSched6_j_zero std salt0 i j
  simp only [hj, witnessSched6, List.getElem_cons_zero]
  exact realCompiledPayment_compileReturn32 std (i.2 0) salt0

theorem witnessSched6_col8_length (std : StdRows3) (salt0 : Key) (i : WitnessI6) :
    ((witnessSched6 std salt0 i)[0]'(witnessSched6_pos std salt0 i)).compiled.semantic_c1.c1.val[8]!.val.length =
      1024 :=
  realCompiledPayment_col8_length std (i.2 0) salt0

lemma witnessSched6_avail (std : StdRows3) (salt0 : Key) (i : WitnessI6)
    (j : Fin (witnessSched6 std salt0 i).length) (k : Fin 8) :
    (((witnessSched6 std salt0 i)[j.val]'j.isLt).effects.data k.val).available =
      fullAttemptAvail5 k.val := by
  have hj := witnessSched6_j_zero std salt0 i j
  simp only [hj, witnessSched6, List.getElem_cons_zero]; rfl

lemma witnessSched6_wt (std : StdRows3) (salt0 : Key) (i : WitnessI6)
    (j : Fin (witnessSched6 std salt0 i).length) (m k) :
    ((witnessSched6 std salt0 i)[j.val]'j.isLt).effects.allocateWeights m k = true := by
  have hj := witnessSched6_j_zero std salt0 i j
  simp only [hj, witnessSched6, List.getElem_cons_zero]; rfl

lemma witnessSched6_et (std : StdRows3) (salt0 : Key) (i : WitnessI6)
    (j : Fin (witnessSched6 std salt0 i).length) (q) :
    ((witnessSched6 std salt0 i)[j.val]'j.isLt).effects.allocateEvaluation q = true := by
  have hj := witnessSched6_j_zero std salt0 i j
  simp only [hj, witnessSched6, List.getElem_cons_zero]; rfl

lemma witnessSched6_mu (std : StdRows3) (salt0 : Key) (i : WitnessI6)
    (j : Fin (witnessSched6 std salt0 i).length) :
    ((witnessSched6 std salt0 i)[j.val]'j.isLt).effects.mu = walletMu := by
  have hj := witnessSched6_j_zero std salt0 i j
  simp only [hj, witnessSched6, List.getElem_cons_zero]; rfl

lemma witnessSched6_nu (std : StdRows3) (salt0 : Key) (i : WitnessI6)
    (j : Fin (witnessSched6 std salt0 i).length) :
    ((witnessSched6 std salt0 i)[j.val]'j.isLt).effects.nu = walletNu := by
  have hj := witnessSched6_j_zero std salt0 i j
  simp only [hj, witnessSched6, List.getElem_cons_zero]; rfl

lemma witnessSched6_guards (std : StdRows3) (salt0 : Key) (i : WitnessI6)
    (j : Fin (witnessSched6 std salt0 i).length) :
    ((witnessSched6 std salt0 i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
    ((witnessSched6 std salt0 i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
    ((witnessSched6 std salt0 i)[j.val]'j.isLt).effects.guard4 =
      fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch := by
  have hj := witnessSched6_j_zero std salt0 i j
  simp only [hj, witnessSched6, List.getElem_cons_zero]
  exact ⟨rfl, rfl, rfl⟩

def witnessView6 (u : Fin 2) (i : WitnessI6) : WitnessViewAux6 :=
  match u with
  | ⟨0, _⟩ => Sum.inl ()
  | ⟨1, _⟩ => Sum.inr (i.2 0)

def witnessSaltsOf6 (salt0 : Key) (_ : WitnessViewAux6) : List Key := [salt0]

def witnessPlanOf6 (std : StdRows3) (salt0 : Key) (v : WitnessViewAux6) (pk : Key) :
    PreparedWalletPlan :=
  match v with
  | Sum.inl () =>
    let skRep : Key := if h : ∃ sk : Key, R0P.ownerKey sk = pk then Classical.choose h else 0
    ⟨[salt0],
     { size := 1
       pos := by decide
       row := fun r =>
         (erase (typed (realCompiledPayment std skRep salt0)) (some 0),
          userMaskIndex (fun _ : Fin 1 => (0 : Fin 2)) 0 r) }⟩
  | Sum.inr k0 =>
    ⟨[salt0],
     { size := 1
       pos := by decide
       row := fun r =>
         (erase (typed (realCompiledPayment std k0 salt0)) none,
          userMaskIndex (fun _ : Fin 1 => (0 : Fin 2)) 1 r) }⟩

lemma witness6_hViewIndep (u : Fin 2) (b0 : Unit) (ks ks' : Fin 2 → Key)
    (hagree : ∀ v, v ≠ u → ks v = ks' v) :
    (witnessView6 u (b0, ks), ()) = (witnessView6 u (b0, ks'), ()) := by
  fin_cases u
  · rfl
  · have h0 : ks 0 = ks' 0 := hagree 0 (by decide)
    simp [witnessView6, h0]

lemma witness6_hSaltsOf (std : StdRows3) (salt0 : Key) (u : Fin 2) (i : WitnessI6) :
    witnessSaltsOf6 salt0 (witnessView6 u i) = traceMaskSalts (witnessSched6 std salt0 i) := by
  simp only [witnessSaltsOf6, traceMaskSalts, witnessSched6, List.map_cons, List.map_nil,
    realCompiledPayment_traceInputSalt]

lemma witness6_hPlanOf (std : StdRows3) (salt0 : Key) (u : Fin 2) (i : WitnessI6) :
    witnessPlanOf6 std salt0 (witnessView6 u i) (R0P.ownerKey (witnessKey6 i u)) =
      userMaskPlan (witnessSched6 std salt0) (witnessSched6_pos std salt0)
        (witnessOwnerOf6 std salt0) u i := by
  unfold userMaskPlan
  have hS : [salt0] = traceMaskSalts (witnessSched6 std salt0 i) :=
    witness6_hSaltsOf std salt0 u i
  fin_cases u
  · dsimp only [witnessView6, witnessPlanOf6, witnessKey6]
    rw [← hS]
    congr 1
    unfold mask
    congr 1
    funext r
    rcases r with ⟨r, hr⟩
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
    subst hr0
    have hex : ∃ sk : Key, R0P.ownerKey sk = R0P.ownerKey (i.2 0) := ⟨i.2 0, rfl⟩
    have hOwn : R0P.ownerKey (if h : ∃ sk : Key, R0P.ownerKey sk = R0P.ownerKey (i.2 0)
        then Classical.choose h else 0) = R0P.ownerKey (i.2 0) := by
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    have hErase := realCompiledPayment_erase_factors_through_ownerKey std _ (i.2 0) salt0 hOwn
    change (erase (typed (realCompiledPayment std _ salt0)) (some 0),
        userMaskIndex (fun _ : Fin 1 => (0 : Fin 2)) 0 ⟨0, by decide⟩) =
      (erase (typed (realCompiledPayment std (i.2 0) salt0))
        (userMaskIndex (witnessOwnerOf6 std salt0 i) 0 ⟨0, witnessSched6_pos std salt0 i⟩),
       userMaskIndex (witnessOwnerOf6 std salt0 i) 0 ⟨0, witnessSched6_pos std salt0 i⟩)
    have hIdx : userMaskIndex (witnessOwnerOf6 std salt0 i) 0 ⟨0, witnessSched6_pos std salt0 i⟩ = some 0 := by
      unfold userMaskIndex witnessOwnerOf6; rfl
    have hIdx2 : userMaskIndex (fun _ : Fin 1 => (0 : Fin 2)) 0 ⟨0, by decide⟩ = some 0 := by
      unfold userMaskIndex; rfl
    rw [hIdx, hIdx2]
    exact Prod.ext hErase rfl
  · dsimp only [witnessView6, witnessPlanOf6, witnessKey6]
    rw [← hS]
    congr 1
    unfold mask
    congr 1
    funext r
    rcases r with ⟨r, hr⟩
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
    subst hr0
    have hIdx : userMaskIndex (witnessOwnerOf6 std salt0 i) 1 ⟨0, witnessSched6_pos std salt0 i⟩ = none := by
      unfold userMaskIndex witnessOwnerOf6; simp
    have hIdx2 : userMaskIndex (fun _ : Fin 1 => (0 : Fin 2)) 1 ⟨0, by decide⟩ = none := by
      unfold userMaskIndex; simp
    change (erase (typed (realCompiledPayment std (i.2 0) salt0)) none,
        userMaskIndex (fun _ : Fin 1 => (0 : Fin 2)) 1 ⟨0, by decide⟩) =
      (erase (typed (realCompiledPayment std (i.2 0) salt0))
        (userMaskIndex (witnessOwnerOf6 std salt0 i) 1 ⟨0, witnessSched6_pos std salt0 i⟩),
       userMaskIndex (witnessOwnerOf6 std salt0 i) 1 ⟨0, witnessSched6_pos std salt0 i⟩)
    rw [hIdx, hIdx2]

/-! ## 2. Positive-Query Unified Adversary (`ask` + `derive`, `QA = 1`, `b.work = 1588`) -/

/-- Concrete KDF-oracle probe point issued by `witnessUadv6` so `QA = 1 > 0` is genuinely exercised
(making `OwnDriver.Within ... 0` unprovable!). -/
def attKdfPoint6 : AspisE2E.F2Count.Point := (0, none)

/-- **Positive-query `UnifiedAdversary4`**:
- issues 1 honest wallet call (`req0`, `b.calls = 1 > 0`);
- submits honest withdrawal `cWdr` (`ASQ8`);
- issues 1 explicit attacker SHA-256 query (`attQuery6`, `b.work = 1588 > 1587`);
- issues 1 explicit attacker KDF-oracle query (`attKdfPoint6`, `QA = 1 > 0`);
- submits rejected attacker instruction `cRej` (`[0, 0, 0, 0]`). -/
def witnessUadv6 (req0 : ManySpend.Request) (cWdr cRej : TerminalCall Unit) : UnifiedAdversary4 Unit :=
  .call req0 true (fun _ =>
    .submitPool (.done (.terminal cWdr)) (fun _ _ =>
      .ask attQuery6 (fun _ =>
        .derive attKdfPoint6 (fun _ =>
          .submitPool (.done (.terminal cRej)) (fun _ _ => .stop true)))))

theorem witnessInterpOK6 :
    InterpOK (K := WideExact) AspisR1.GSConcreteInterpolation.initial :=
  fun pts hs _ => AspisR1.GSConcreteInterpolation.initial_exists pts hs

lemma le_two_pow_100_of_le6 (n : Nat) (h : n ≤ 2 ^ 25) : n ≤ 2 ^ 100 :=
  le_trans h (Nat.pow_le_pow_right Nat.zero_lt_two (by decide))

lemma le_two_pow_114_of_le6 (n : Nat) (h : n ≤ 2 ^ 18) : n ≤ 2 ^ 114 :=
  le_trans h (Nat.pow_le_pow_right Nat.zero_lt_two (by decide))

lemma ownCampBounded_mono6 {W : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    {q1 q2 k n : Nat} (hle : q1 ≤ q2)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (h : OwnCampBounded own q1 k n C) : OwnCampBounded own q2 k n C := by
  induction C generalizing q1 q2 k n with
  | stop _ => trivial
  | ask _ _ ih =>
    cases q1 with
    | zero => exact False.elim h
    | succ q1' =>
      cases q2 with
      | zero => omega
      | succ q2' => exact fun a => ih a (by omega) (h a)
  | call _ _ _ ih =>
    cases n with
    | zero => exact False.elim h
    | succ n' => exact fun r => ih r hle (h r)
  | prove _ _ _ ih =>
    rcases h with ⟨w, qRem, hle', hw, hnext⟩
    exact ⟨w, qRem + (q2 - q1), by omega, hw, fun r => ih r (by omega) (hnext r)⟩
  | submit _ _ ih =>
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨w, qRem, hle', hw, hnext⟩
      exact ⟨w, qRem + (q2 - q1), by omega, hw, fun b => ih b (by omega) (hnext b)⟩
  | advance _ _ ih => exact ih hle h

lemma ownCampBounded_progBindDriver6 {W α : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (k : α → OwnDriver W EntryContext Unit)
    (q1 q2 sub calls : Nat)
    (hp : ProgReadsBounded q1 (toHonestProg p))
    (hk : ∀ a, OwnCampBounded own q2 sub calls ((k a).project realKDF)) :
    OwnCampBounded own (q1 + q2) sub calls ((UnifiedAdversary4.progBindDriver p k).project realKDF) := by
  induction p generalizing q1 with
  | done r => exact ownCampBounded_mono6 own (Nat.le_add_left q2 q1) _ (hk r)
  | ask q f ih =>
    cases q1 with
    | zero => exact False.elim hp
    | succ q1' =>
      rw [Nat.succ_add]
      intro a
      exact ih a q1' (hp a)

lemma ownDriver_within_progBindDriver6 {W α : Type}
    (own : Nat → Unit → AspisRR.Public → W → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (k : α → OwnDriver W EntryContext Unit) (QA : Nat)
    (hk : ∀ a, OwnDriver.Within own (k a) QA) :
    OwnDriver.Within own (UnifiedAdversary4.progBindDriver p k) QA := by
  induction p with
  | done r => exact hk r
  | ask _ _ ih => intro a; exact ih a

lemma terminalCall_noLoad_readsBounded_zero6 (dc : DataCells) (lc : LamportCells)
    (c : TerminalCall Unit)
    (hNotTerm : ¬ hasTerminalMagic c.data) :
    ProgReadsBounded 0 (toHonestProg (c.canonicalProgram dc lc)) := by
  have hNo : ¬ ∃ inputs, AspisX2.pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs) := by
    rintro ⟨inputs, hL⟩
    exact hNotTerm (AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hL)
  unfold TerminalCall.canonicalProgram
  rw [dite_eq_right hNo]
  trivial

theorem not_hasTerminalMagic_rejected (data : Slice U8) (h : data = rejectedPayload) :
    ¬ hasTerminalMagic data := by
  rw [h]
  intro hT
  have h0 : (0#u8 : U8) = 65#u8 := by
    have := congrArg (fun l => l[0]?) hT
    simp [rejectedPayload] at this
  exact absurd h0 (by decide)

/-! ## 3. Exact Frame-List Characterization for `driver4` (3-Round B5 and 4-Round B6) -/

private theorem canonicalShaCampaign_step_eval6 {S : Type} (dc : DataCells) (lc : LamportCells)
    (sel : S → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (H : Bytes → State) (k : Nat) (s : S) (own : ShaHistory)
    (c : ShaCall Unit)
    (hSel : (eval H (sel s own)).2 = c) :
    let own1 := (eval H (sel s own)).1
    (eval H (canonicalShaCampaign dc lc sel step (k + 1) s own)).2 =
    ⟨c, c.run dc lc H, own1, (eval H (c.canonicalProgram dc lc)).1⟩ ::
      (eval H (canonicalShaCampaign dc lc sel step k (step s c (c.run dc lc H)) (own ++ own1))).2 := by
  intro own1
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  have hPair : eval H (sel s own) = (own1, c) := Prod.ext rfl hSel
  rw [hPair]
  dsimp only
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [eval_bind]
  dsimp only
  simp only [eval]
  rw [(ShaCall.canonicalProgram_spec dc lc H c).1]

private theorem eval_bind_const_done {α β : Type} (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α) (x : β) :
    (eval H (AspisV8R19.OracleProgramOps.bind p (fun _ => .done x))).2 = x := by
  rw [eval_bind]; rfl

private theorem eval_bind_const_ask_done {α β : Type} (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (q : Bytes) (hist : ShaHistory) (x : β) :
    (eval H (AspisV8R19.OracleProgramOps.bind p (fun _ =>
      match lookupShaHist hist q with
      | some _ => .done x
      | none => .ask q (fun _ => .done x)))).2 = x := by
  rw [eval_bind]
  cases lookupShaHist hist q <;> rfl

/-- On the 3-round `UnifiedAdversary4` (`cDep`, `cWdr`, `cRej`), `driver` emits EXACTLY the 3
visible calls `[cDep, cWdr, cRej]` (with their `H`-answers) for EVERY `(i, seeds, rc, H)`. -/
theorem driver_threeRound6_visible (dc : DataCells) (lc : LamportCells)
    (sched : List CompiledPayment) (hpos : 0 < sched.length)
    (rngCap : Nat → Nat) (aC : Nat)
    (base program : Fin 1 → State) (seeds : Fin 1 → Fin 8 → Seed32) (rc : Fin 1 → PC50)
    (own : Nat → Unit → AspisRR.Public → Unit → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (req0 : ManySpend.Request) (cDep cWdr cRej : TerminalCall Unit)
    (H : Bytes → State) :
    let preSel : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun _ _ => .done (.terminal cDep)
    let preSt : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSel preSt 1 0 [] (witnessUadv6 req0 cWdr cRej)
    let sel := UnifiedAdversary4.select4 sched hpos rngCap aC (fun _ => true) (fun _ => ())
      base program seeds rc own otherProgId () fullAdv
    let drv := canonicalShaCampaign dc lc sel UnifiedAdversary4.step4 (1 + 2) [] []
    ∃ own0 own1 own2,
      (eval H drv).2.map ShaFrame.visible =
      [ ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own0⟩,
        ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own1⟩,
        ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, own2⟩ ] := by
  intro preSel preSt fullAdv sel drv
  have hS0 : ∀ hist, (eval H (sel [] hist)).2 = .terminal cDep := by
    intro hist; rfl
  have hS1 : ∀ p0 hist, (eval H (sel [p0] hist)).2 = .terminal cWdr := by
    intro p0 hist
    rcases p0 with ⟨c0, a0⟩
    dsimp only [sel, UnifiedAdversary4.select4, fullAdv, UnifiedAdversary4.withPreHistory,
      preSel, preSt, UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4, witnessUadv6,
      AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, replayV8Prog]
    exact eval_bind_const_done H _ (ShaCall.terminal cWdr)
  have hS2 : ∀ p0 p1 hist, (eval H (sel [p0, p1] hist)).2 = .terminal cRej := by
    intro p0 p1 hist
    rcases p0 with ⟨c0, a0⟩
    rcases p1 with ⟨c1, a1⟩
    dsimp only [sel, UnifiedAdversary4.select4, fullAdv, UnifiedAdversary4.withPreHistory,
      preSel, preSt, UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4, witnessUadv6,
      AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, replayV8Prog]
    rw [eval_bind]
    dsimp only
    rw [UnifiedAdversary4.replayToNextPoolCall4.eq_def]
    dsimp only
    cases lookupShaHist hist attQuery6 <;> rfl
  dsimp only [drv]
  rw [canonicalShaCampaign_step_eval6 dc lc sel UnifiedAdversary4.step4 H 2 [] [] (.terminal cDep) (hS0 _)]
  dsimp only [UnifiedAdversary4.step4, List.nil_append]
  rw [canonicalShaCampaign_step_eval6 dc lc sel UnifiedAdversary4.step4 H 1 _ _ (.terminal cWdr) (hS1 _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_eval6 dc lc sel UnifiedAdversary4.step4 H 0 _ _ (.terminal cRej) (hS2 _ _ _)]
  simp only [canonicalShaCampaign, eval, List.map_cons, List.map_nil, ShaFrame.visible]
  exact ⟨_, _, _, rfl⟩

/-- On the 4-round `UnifiedAdversary4` (`cInit`, `cDep`, `cWdr`, `cRej`), `driver` emits EXACTLY
the 4 visible calls `[cInit, cDep, cWdr, cRej]` for EVERY `(i, seeds, rc, H)`. -/
theorem driver_fourRound6_visible (dc : DataCells) (lc : LamportCells)
    (sched : List CompiledPayment) (hpos : 0 < sched.length)
    (rngCap : Nat → Nat) (aC : Nat)
    (base program : Fin 1 → State) (seeds : Fin 1 → Fin 8 → Seed32) (rc : Fin 1 → PC50)
    (own : Nat → Unit → AspisRR.Public → Unit → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (req0 : ManySpend.Request) (cInit cDep cWdr cRej : TerminalCall Unit)
    (H : Bytes → State) :
    let preSel : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => if s = 0 then .done (.terminal cInit) else .done (.terminal cDep)
    let preSt : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSel preSt 2 0 [] (witnessUadv6 req0 cWdr cRej)
    let sel := UnifiedAdversary4.select4 sched hpos rngCap aC (fun _ => true) (fun _ => ())
      base program seeds rc own otherProgId () fullAdv
    let drv := canonicalShaCampaign dc lc sel UnifiedAdversary4.step4 (2 + 2) [] []
    ∃ own0 own1 own2 own3,
      (eval H drv).2.map ShaFrame.visible =
      [ ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩,
        ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩,
        ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own2⟩,
        ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, own3⟩ ] := by
  intro preSel preSt fullAdv sel drv
  have hS0 : ∀ hist, (eval H (sel [] hist)).2 = .terminal cInit := by
    intro hist; rfl
  have hS1 : ∀ p0 hist, (eval H (sel [p0] hist)).2 = .terminal cDep := by
    intro p0 hist; rcases p0 with ⟨c0, a0⟩; rfl
  have hS2 : ∀ p0 p1 hist, (eval H (sel [p0, p1] hist)).2 = .terminal cWdr := by
    intro p0 p1 hist
    rcases p0 with ⟨c0, a0⟩; rcases p1 with ⟨c1, a1⟩
    dsimp only [sel, UnifiedAdversary4.select4, fullAdv, UnifiedAdversary4.withPreHistory,
      preSel, preSt, UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4, witnessUadv6,
      AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, replayV8Prog]
    exact eval_bind_const_done H _ (ShaCall.terminal cWdr)
  have hS3 : ∀ p0 p1 p2 hist, (eval H (sel [p0, p1, p2] hist)).2 = .terminal cRej := by
    intro p0 p1 p2 hist
    rcases p0 with ⟨c0, a0⟩; rcases p1 with ⟨c1, a1⟩; rcases p2 with ⟨c2, a2⟩
    dsimp only [sel, UnifiedAdversary4.select4, fullAdv, UnifiedAdversary4.withPreHistory,
      preSel, preSt, UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4, witnessUadv6,
      AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, replayV8Prog]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    dsimp only [UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4]
    rw [eval_bind]
    dsimp only
    rw [UnifiedAdversary4.replayToNextPoolCall4.eq_def]
    dsimp only
    cases lookupShaHist hist attQuery6 <;> rfl
  dsimp only [drv]
  rw [canonicalShaCampaign_step_eval6 dc lc sel UnifiedAdversary4.step4 H 3 [] [] (.terminal cInit) (hS0 _)]
  dsimp only [UnifiedAdversary4.step4, List.nil_append]
  rw [canonicalShaCampaign_step_eval6 dc lc sel UnifiedAdversary4.step4 H 2 _ _ (.terminal cDep) (hS1 _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_eval6 dc lc sel UnifiedAdversary4.step4 H 1 _ _ (.terminal cWdr) (hS2 _ _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_eval6 dc lc sel UnifiedAdversary4.step4 H 0 _ _ (.terminal cRej) (hS3 _ _ _ _)]
  simp only [canonicalShaCampaign, eval, List.map_cons, List.map_nil, ShaFrame.visible]
  exact ⟨_, _, _, _, rfl⟩

/-- Helper: `AgaveExecutesPoolEntrypointRow` on ANY single committed step under `poolExecRunner`
whenever the call `c` has a valid `processTraceAt7S solanaSpec` log. -/
theorem agaveExec_step6
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (c : TerminalCall Unit)
    (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTrace : processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] = .ok (.Ok (), log)) :
    let runner := poolExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let tx := (stepTx pool runner st ⟨.terminal c, ans, own⟩).1
    tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnvOf6 envOf r) r := by
  intro runner tx _ r hr ix infos sg b a ok body hEq _ _
  dsimp only [tx, stepTx] at hr
  rcases List.mem_singleton.mp hr with rfl
  cases hEq
  dsimp only [rootEnvOf6]
  rw [vecOfSlice_slice]
  exact (processAt7V_logged_iff solanaSpec (envOf c.data) pool c.accounts c.data (.Ok ())).mpr ⟨log, hTrace⟩

/-! ## 4. Full-Hypothesis Pool-Executing Witness for `theoremB5_inMemory` -/

/-- **Pool-executing, positive-query, real-HKDF witness instantiating EVERY hypothesis of
`theoremB5_inMemory` (and hence `theoremB5_unified`)**:
- `Phi_real := realWalletPhi6` (proved `realWalletPhi6 ≠ idealKeyProduct witnessBaseLaw6 2`);
- `s0_v6` satisfies `PoolTreeStateInv` (before and after fee debit);
- `poolExecRunner` executes `processTraceAt7S solanaSpec` + `fold32`, discharging Row 1
  (`hFeePayer`), Row 2 (`hPoolExec`), `RuntimeFaithfulPool33S`, `preprocess13`,
  `FailedTransactionRow43`, `hNoLoadDep`, `hNoLoadRej`, `hNatRent`, and `hNatInit`;
- Deposit `cDep` (`AS8D`) and withdrawal `cWdr` (`ASQ8`, at `H0`) genuinely COMMIT, producing
  nonempty `committedNullifiersForMaster` and nonempty `extractedPoolCalls`;
- EVERY query count strictly positive: `NU = 2`, `nNotes = 2`, `nPre = 1`, `nCamp = 2`,
  `b = { work := 1588, submissions := 3, calls := 1 }`, `t = 1024`, `Q_hkdf = 8`, `QA = 1`,
  `Q_P_adv = 1`, `Q_P_hon = 10000`. -/
theorem nonvacuity_theoremB5_pool_exec
    (std : StdRows3) (salt0 salt1 : Key)
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (padding : EntryContext)
    (cDep cWdr cRej : TerminalCall Unit)
    (logDep logWdr : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (mAcc : solana_account_info.AccountInfo)
    (inputsWdr : pair_forest.TerminalInputsV1) (nWdr : NullifierWords)
    (H0 : Bytes → State)
    (req0 : ManySpend.Request)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : WitnessI6 → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (rest : ∀ i : WitnessI6, MultiCampaign.Rest (MultiTable.protocols (compiledRows (witnessSched6 std salt0 i))))
    -- Initial state `s0_v6` non-zero master metadata:
    (hMasterBytesNz : masterBytes.val ≠ List.replicate 32 (0#u8))
    (hMasterNz : HasNonzeroByte mB.val)
    -- Concrete Pool execution witnesses for `cDep` (`AS8D`), `cWdr` (`ASQ8`), and `cRej` (`[0,0,0,0]`):
    (hDepPool : cDep.pool = ks.pool)
    (hDepMagic : cDep.data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
    (hDepTrace : processTraceAt7S solanaSpec (envOf cDep.data) ks.pool cDep.accounts cDep.data [] =
      .ok (.Ok (), logDep))
    (hWdrPool : cWdr.pool = ks.pool)
    (hWdrIdx0 : cWdr.accounts.index_usize 0#usize = .ok mAcc)
    (hWdrMaster : mAcc.key = ks.master)
    (hWdrLoad : pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr))
    (hWdrNull : inputsWdr.request.public.nullifier = .ok nWdr)
    (hWdrTrace : processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
      .ok (.Ok (), logWdr))
    (hWdrAcceptH0 : terminalCallSucceeded ks.pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true)
    (hWdrDepth : ProgReadsBounded 1587 (toHonestProg (cWdr.canonicalProgram dc lc)))
    (hRejData : cRej.data = rejectedPayload)
    (hPayerPres : ∀ st (tc : TerminalCall Unit) log,
      (st ks.payer).copied_owner = ks.system →
      tc.pool = ks.pool →
      processTraceAt7S solanaSpec (envOf tc.data) ks.pool tc.accounts tc.data [] = .ok (.Ok (), log) →
      (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) log ks.payer).copied_owner = ks.system) :
    let b : Budget := { work := 1588, submissions := 3, calls := 1, total := 1592, total_eq := rfl }
    let sched := witnessSched6 std salt0
    let preSelect : WitnessI6 → Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun _ _ _ => .done (.terminal cDep)
    let preStep : WitnessI6 → Nat → (c : ShaCall Unit) → c.Answer → Nat := fun _ s _ _ => s + 1
    let ownDrv : List TypedPublic → Unit → Nat → Unit → AspisRR.Public → Unit →
        AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI) := fun _ _ _ _ _ _ => .done none
    let uadv : List TypedPublic → Unit → UnifiedAdversary4 Unit := fun _ _ => witnessUadv6 req0 cWdr cRej
    let fullAdv0 : UnifiedAdversary4 Unit :=
      UnifiedAdversary4.withPreHistory (preSelect ((), fun _ => 0)) (preStep ((), fun _ => 0)) 1 0 []
        (witnessUadv6 req0 cWdr cRej)
    let fullDrvFn : List TypedPublic → Unit → OwnDriver Unit EntryContext Unit :=
      fun _ _ => fullAdv0.toOwnDriver4 dc lc padding
    let rngCap := rngCapOf5 avail
    let own := fun xs a o c x w => (ownDrv xs a o c x w).sha realKDF
    let base : WitnessI6 → Fin 1 → State := fun _ _ => defaultState6
    let program : WitnessI6 → Fin 1 → State := fun _ _ => defaultState6
    let select := fun (i : WitnessI6) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      UnifiedAdversary4.select4 (sched i) (witnessSched6_pos std salt0 i) rngCap (aCap fullAttemptAvail5)
        (fun _ => true) (fun _ => ()) (base i) (program i) seeds rc
        (own (publicSchedule (sched i)) ()) ks.system ()
        (UnifiedAdversary4.withPreHistory (preSelect i) (preStep i) 1 0 []
          (uadv (publicSchedule (sched i)) ()))
    let driver := fun (i : WitnessI6) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      canonicalShaCampaign dc lc (select i seeds rc) UnifiedAdversary4.step4 (1 + 2) [] []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := fun (i : WitnessI6) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      replayAdversary (project (driver i seeds rc) contexts) padding
    let runner0 := poolExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let runner : WitnessI6 → CampaignValidatorRunner ks.pool := fun _ => runner0
    let rootEnv : WitnessI6 → (Bytes → State) → Execution21 → InvocationSyscalls7 :=
      fun _ _ => rootEnvOf6 envOf
    let deployState := s0_v6 ks masterBytes bumps mB pB mkB
    let natives := [trackedVault ks.vault]
    let fullTs := fun i seeds rc H =>
      visibleTransactions (campaignTxLog ks.pool (runner i) deployState) (eval H (driver i seeds rc)).2
    let campTxs := fun i seeds rc H =>
      visibleTransactions (fun str => (campaignTxLog ks.pool (runner i) deployState str).drop 1) (eval H (driver i seeds rc)).2
    let serialize := payloadSerializer compactProofVecOfPublication
    let initial := emptyModelStore5 initHist
    let simInitial := emptyModelStore5 simInitHist
    let domCarrier : Finset Bytes :=
      Finset.univ.biUnion fun i : WitnessI6 =>
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
        let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
          walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        idxTableCarrier rows_i fb en side0 initial simInitial cost charges serialize exposed D d0 pad (rest i)
          (own (publicSchedule (sched i)) ()) (pageOutBudget b)
          (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
            rngCap (aCap fullAttemptAvail5) (fun _ => true) (fun _ => ())
            ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) 0 ())
    let rcSupp : Finset (Fin 1 → PC50) :=
      ((tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) 1).weights.map Prod.fst).toFinset
    let domF1 : Finset Bytes :=
      Finset.univ.biUnion fun i : WitnessI6 =>
        Finset.univ.biUnion fun seeds : Fin 1 → Fin 8 → Seed32 =>
          rcSupp.biUnion fun rc =>
            domV D d0 (adv i seeds rc) 3
    let dom : Finset Bytes := domCarrier ∪ domF1
    let outside : Bytes → State := fun _ => defaultState6
    let lawPage := fun i : WitnessI6 =>
      uploadLawInd (MultiTable.protocols (compiledRows (sched i))) dom 1 (rest i) (base i) (program i)
    let lawSeed := fun i : WitnessI6 =>
      uploadSeedLaw (MultiTable.protocols (compiledRows (sched i))) dom 1 (rest i) (base i) (program i)
    let f1Strat : WitnessI6 × ((Fin 1 → Fin 8 → Seed32) × (Fin 1 → PC50) × CampaignSample) →
        Bounded.Queries NotePreimage :=
      fun z => f1CollisionStrategy D d0 ContractAny (adv z.1 z.2.1 z.2.2.1) 3 dc lc
        cellBytes1 refBytes borrow deref ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports
        (fullTs z.1 z.2.1 z.2.2.1) 1 2 z.2.2.2
    let Phi_ideal := pushLaw (idealKeyProduct witnessBaseLaw6 2) id
    let inSupp := fun i : WitnessI6 =>
      i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ realWalletPhi6.weights.map Prod.fst
    let protectedKeys := fun i => ((List.finRange 2).map (witnessKey6 i), protectedInputs (sched i) (witnessExtra6 salt1 i))
    let theftContractWin := fun (i : WitnessI6)
        (d : Draw Unit Bytes State (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
        let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
          walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        HonestNoteTheftContractFor wireIStatement (protectedKeys i)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb inMemoryPairKeyStore avail (failure i) true)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) ()) (0, []) ()
            ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) d)
      else False
    -- Relative runtime rows (adopted root rows + Rows 3–4; Row 1, Row 2, and `hNatInit` are DISCHARGED!):
    (∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H r) r) →
    (∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Standard bounded cryptographic assumptions (ALL strictly positive query counts!):
    Bounded.CollisionBound
      (fun E => unifiedSeedMass 1 realWalletPhi6 lawSeed
        (fun i x coins => E (i, (x.1, x.2.1, x.2.2.oracle, coins))))
      NotePreimage.commit 3 (1 + 10000 + 64 * (1 + 2) + 8000 * (1 + 2)) (f1CollisionAllowance 1 2) f1Strat →
    HKDFKeyIndependence (Law.sigmaD realWalletPhi6 lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf 2 1024 8 (fun z => theftContractWin z.1 z.2) →
    (∀ s c' u,
      KDFRandomOracle (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s))
        (fun z => witnessKey6 z.1 u)
        (fun z => ((witnessView6 u z.1, ()), z.2))
        (observeTheftPkProbeQAlg5 Phi_ideal sched (witnessSaltsOf6 salt0) (witnessPlanOf6 std salt0)
          (fun _ : List (State × State) => ()) (fun _ => true) (fun _ => ()) []
          fullAttemptAvail5 rngCap initial simInitial D d0 x0
          AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 ownDrv fullDrvFn b (Nat.le_refl 1)
          dom outside s c' 1)) →
    (∀ s c',
      Bounded.CollisionBound
        (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s)).mass
        nullifierPair 2 (1 + 10000 + 8000 * b.submissions) (theftCollisionAllowance 2 2 b.submissions)
        (observeTheftCollisionStrategy5 Phi_ideal sched (witnessSched6_pos std salt0) witnessKey6
          (witnessExtra6 salt1) (fun _ => ()) (fun _ : List (State × State) => ()) (fun _ => true)
          (fun _ => ()) [] contents_exact htz fullAttemptAvail5 rngCap initial simInitial cost charges
          exposed D d0 x0 AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 rest ownDrv fullDrvFn
          b dom outside
          (fun i _ => witnessSched6_distinct std salt0 i)
          (fun i _ => witnessSched6_returned std salt0 i)
          (fun i _ => witnessSched6_wt std salt0 i)
          (fun i _ => witnessSched6_et std salt0 i)
          (fun i _ => witnessSched6_mu std salt0 i)
          (fun i _ => witnessSched6_nu std salt0 i) s c')) →
    let after := fun i seeds rc H =>
      campaignFinalState ks.pool (runner i) deployState ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let calls := fun i seeds rc H =>
      extractedPoolCalls ks.pool ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let poolTheftWin := fun (i : WitnessI6)
        (x : UploadSeedSample 1 (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
        let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
          walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        E2EPoolHonestNoteTheft5 (protectedKeys i) (calls i x.1 x.2.1 x.2.2.oracle)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb inMemoryPairKeyStore avail (failure i) true)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) ()) (0, []) ()
            ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) x.2.2)
      else False
    let unifiedBad5 := fun (i : WitnessI6)
        (x : UploadSeedSample 1 (MultiTable.Seed (compiledRows (sched i))))
        (coins : GSConcreteByteDecoderBank.RawCoins) =>
      TheoremA3Bad D d0 ContractAny (adv i x.1 x.2.1) 3 dc lc cellBytes1 refBytes borrow deref
        ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports
        (fullTs i x.1 x.2.1) (campTxs i x.1 x.2.1) natives x.2.2.oracle coins ∨
      poolTheftWin i x
    -- Conclusions:
    -- (1) Real wallet key law is strictly distinct from ideal uniform keys:
    realWalletPhi6 ≠ idealKeyProduct witnessBaseLaw6 2 ∧
    -- (2) `PoolTreeStateInv` on `deployState` (and post-fee state) + real compiler col 8 = 1024:
    PoolTreeStateInv ks.pool ks.master masterBytes ks.laneKeys (fun _ => []) [] [] deployState ∧
    (∀ i : WitnessI6,
      ((sched i)[0]'(witnessSched6_pos std salt0 i)).compiled.semantic_c1.c1.val[8]!.val.length = 1024) ∧
    -- (3) Genuine deposit + withdrawal commits, nonempty nullifiers, nonempty `extractedPoolCalls`:
    (∀ i seeds rc, ∃ txDep txWdr txRej,
      fullTs i seeds rc H0 = [txDep, txWdr, txRej] ∧
      txDep.1.committed = true ∧
      txWdr.1.committed = true ∧
      nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master (fullTs i seeds rc H0) ∧
      calls i seeds rc H0 ≠ [] ∧
      txRej.1.committed = false) ∧
    -- (4) All `theoremB5_inMemory` conclusions at strictly positive `(t=1024, Q_hkdf=8, QA=1, Q_P_adv=1, Q_P_hon=10000)`:
    (∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds rc H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds rc H,
      NativeVaultShape ks.pool (after i seeds rc H ks.vault) ∧
      890880 ≤ (after i seeds rc H ks.vault).copied_lamports.val) ∧
    unifiedSeedMass 1 realWalletPhi6 lawSeed unifiedBad5 ≤
      b5ExactBound 2 (1588 + honestCallShaCap * 1) 3 (poseidonBudgetF1B5 1 10000 1 2) 1
        (poseidonBudgetTheftB5 1 10000 2 2 3) 1024 8 (pairStoreSeen []).card b ∧
    unifiedSeedMass 1 realWalletPhi6 lawSeed unifiedBad5 ≤
      b5D4Bound 2 (1588 + honestCallShaCap * 1) 3 (poseidonBudgetF1B5 1 10000 1 2) 1
        (poseidonBudgetTheftB5 1 10000 2 2 3) 1024 8 b := by
  intro b sched preSelect preStep ownDrv uadv fullAdv0 fullDrvFn rngCap own base program select driver
    contexts adv runner0 runner rootEnv deployState natives fullTs campTxs serialize initial simInitial
    domCarrier rcSupp domF1 dom outside lawPage lawSeed f1Strat Phi_ideal inSupp protectedKeys
    theftContractWin hRoots hRetAttr hCopyVis hF1CR hHKDF hROM hCR
    after calls poolTheftWin unifiedBad5
  have hTreeInv := s0_v6_poolTreeStateInv ks masterBytes bumps mB pB mkB hMasterBytesNz hMasterNz
  have hInitPayer : (deployState ks.payer).copied_owner = ks.system := by
    simp [deployState, s0_v6]
  have hPreAll := fun i seeds rc H => poolExecRunner_all_tx_preprocessing ks.pool ks.system ks.payer
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
    rows.systemId deployState hInitPayer hPayerPres ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
  have hAdoptedTx : ∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows ks.pool ks.system (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx := by
    intro i hi seeds rc H tx htx
    unfold AdoptedTxRows
    cases hCom : tx.1.committed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hPreAll i seeds rc H tx htx).2 hCom
    | true =>
      simp only [↓reduceIte]
      exact ⟨((hPreAll i seeds rc H tx htx).1 hCom).2, hRoots i hi seeds rc H tx htx hCom⟩
  have hFeePayer : ∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → PreprocessFeePayerOwnerRow ks.system tx.1 :=
    fun i _ seeds rc H tx htx hCom => ((hPreAll i seeds rc H tx (List.mem_of_mem_drop htx)).1 hCom).1
  have hVis3 : ∀ i seeds rc H, ∃ own0 own1 own2,
      (eval H (driver i seeds rc)).2.map ShaFrame.visible =
      [ ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own0⟩,
        ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own1⟩,
        ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, own2⟩ ] := fun i seeds rc H =>
    driver_threeRound6_visible dc lc (sched i) (witnessSched6_pos std salt0 i) rngCap
      (aCap fullAttemptAvail5) (base i) (program i) seeds rc
      (own (publicSchedule (sched i)) ()) ks.system req0 cDep cWdr cRej H
  -- DISCHARGE `AgaveExecutesPoolEntrypointRow` (Row 2) on EVERY committed root!
  have hPoolExec : ∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, AgaveExecutesPoolEntrypointRow ks.pool (rootEnv i H r) r := by
    intro i _ seeds rc H tx htx hCom r hr
    obtain ⟨own0, own1, own2, hV⟩ := hVis3 i seeds rc H
    dsimp only [fullTs, visibleTransactions] at htx
    rw [hV] at htx
    simp only [campaignTxLog, campaignRun, List.mem_cons, List.not_mem_nil, or_false] at htx
    rcases htx with rfl | rfl | rfl
    · exact agaveExec_step6 ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf _ cDep _ own0 logDep hDepTrace hCom r hr
    · exact agaveExec_step6 ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf _ cWdr _ own1 logWdr hWdrTrace hCom r hr
    · exact Bool.noConfusion
        ((poolExecRunner_rejected_rolls_back ks.pool ks.payer rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost envOf metasOf bodyOf _ cRej _ own2 hRejData).2.1.symm.trans hCom)
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; change 0 < 890880; decide
  -- DISCHARGE `hNatInit` at the post-deposit state `initialState H` via `poolExecRunner_deposit_preserves_vault_init`!
  have hNatInit : ∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      let initSt := campaignFinalState ks.pool (runner i) deployState
        (((eval H (driver i seeds rc)).2.map ShaFrame.visible).take 1)
      NativeVaultShape ks.pool (initSt nv.vaultKey) ∧ nv.rentMin ≤ (initSt nv.vaultKey).copied_lamports.val := by
    intro i hi seeds rc nv hnv H
    simp only [natives, List.mem_singleton] at hnv; subst hnv
    obtain ⟨own0, own1, own2, hV⟩ := hVis3 i seeds rc H
    dsimp only
    rw [hV]
    have hMem0 : (stepTx ks.pool runner0 deployState ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own0⟩).1 ∈
        fullTs i seeds rc H := by
      dsimp only [fullTs, visibleTransactions]
      rw [hV]
      exact List.mem_cons_self
    exact poolExecRunner_deposit_preserves_vault_init dc lc cellBytes1 ks masterBytes bumps mB pB mkB
      cellLamports rows envOf metasOf bodyOf H cDep _ own0 hDepMagic hPayerPres (rootEnv i H)
      (hAdoptedTx i hi seeds rc H _ hMem0) (hPoolExec i hi seeds rc H _ hMem0)
      (hRetAttr i hi seeds rc H _ hMem0) (hCopyVis i hi seeds rc H _ hMem0)
  have hNotesCap : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
      (protectedInputs (sched i) (witnessExtra6 salt1 i)).length ≤ 2 := by
    intro i _; simp [protectedInputs, sched, witnessSched6, witnessExtra6]
  have hC : ∀ i, inSupp i →
      OwnInClass (own (publicSchedule (sched i)) ()) b
        ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) := by
    intro i _
    have hDep0 := terminalCall_noLoad_readsBounded_zero6 dc lc cDep (not_hasTerminalMagic_of_deposit cDep.data hDepMagic)
    have hRej0 := terminalCall_noLoad_readsBounded_zero6 dc lc cRej (not_hasTerminalMagic_rejected cRej.data hRejData)
    change OwnCampBounded (own (publicSchedule (sched i)) ()) (0 + 1588) 3 1
      ((fullAdv0.toOwnDriver4 dc lc padding).project realKDF)
    dsimp only [fullAdv0, UnifiedAdversary4.withPreHistory, UnifiedAdversary4.bindV8,
      OracleProgramRecording.record, UnifiedAdversary4.toOwnDriver4, UnifiedAdversary4.scriptBindDriver,
      witnessUadv6]
    refine ownCampBounded_progBindDriver6 _ (cDep.canonicalProgram dc lc) _ 0 1588 3 1 hDep0 fun ans0 => ?_
    refine ⟨0, 1588, by omega, trivial, fun _ => ?_⟩
    intro _rep0
    change OwnCampBounded (own (publicSchedule (sched i)) ()) (1587 + 1) 2 0 _
    refine ownCampBounded_progBindDriver6 _ (cWdr.canonicalProgram dc lc) _ 1587 1 2 0 hWdrDepth fun ans1 => ?_
    refine ⟨0, 1, by omega, trivial, fun _ => ?_⟩
    intro _attAns
    change OwnCampBounded (own (publicSchedule (sched i)) ()) (0 + 0) 1 0 _
    refine ownCampBounded_progBindDriver6 _ (cRej.canonicalProgram dc lc) _ 0 0 1 0 hRej0 fun ans2 => ?_
    exact ⟨0, 0, by omega, trivial, fun _ => trivial⟩
  have hWithin : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
      OwnDriver.Within (ownDrv (publicSchedule (sched i)) ())
        (fullDrvFn (publicSchedule (sched i)) ()) 1 := by
    intro i _
    dsimp only [fullDrvFn, fullAdv0, UnifiedAdversary4.withPreHistory, UnifiedAdversary4.bindV8,
      OracleProgramRecording.record, UnifiedAdversary4.toOwnDriver4, UnifiedAdversary4.scriptBindDriver,
      witnessUadv6]
    apply ownDriver_within_progBindDriver6
    intro _
    refine ⟨0, 1, by omega, trivial, fun _ _ => ?_⟩
    apply ownDriver_within_progBindDriver6
    intro _
    refine ⟨0, 1, by omega, trivial, fun _ _ => ?_⟩
    refine ⟨by decide, fun _ => ?_⟩
    apply ownDriver_within_progBindDriver6
    intro _
    exact ⟨0, 0, by omega, trivial, fun _ => trivial⟩
  have hDomV : ∀ i ∈ realWalletPhi6.weights.map Prod.fst, ∀ seeds,
      ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) 1).weights.map Prod.fst,
      domV D d0 (adv i seeds rc) 3 ⊆ dom ∪ cwsSet (base i) (program i) seeds := by
    intro i _ seeds rc hrc x hx
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨seeds, Finset.mem_univ _, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨rc, List.mem_toFinset.mpr hrc, hx⟩
  have hdom : ∀ i (hi : i ∈ Phi_ideal.weights.map Prod.fst),
      let rows_i := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
      let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
        (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
        walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
      idxTableCarrier rows_i fb en side0 initial simInitial cost charges serialize exposed D d0 pad (rest i)
        (own (publicSchedule (sched i)) ()) (pageOutBudget b)
        (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap fullAttemptAvail5) (fun _ => true) (fun _ => ())
          ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) 0 ()) ⊆ dom := by
    intro i _ rows_i fb en side0 RP x hx
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  obtain ⟨hNodup, hVaults, _, hExact, hD4⟩ :=
    theoremB5_inMemory 2 dc lc D d0 pad ContractAny ContractReserve cellBytes1 refBytes borrow deref
      ks.pool ks.token ks.system cellLamports rows deployState natives
      realWalletPhi6 witnessBaseLaw6 id sched (witnessSched6_pos std salt0)
      (witnessOwnerOf6 std salt0) witnessKey6 (witnessExtra6 salt1) 2
      witnessView6 (witnessSaltsOf6 salt0) (witnessPlanOf6 std salt0) (fun _ => ())
      preSelect preStep (fun _ => 0) 1 2 padding runner rootEnv
      contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
      zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
      avail failure true initHist simInitHist cost charges exposed x0
      AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 rest
      ownDrv uadv b dom outside base program 1024 8 1 1 10000
      (by decide) (by decide) rfl
      (le_two_pow_100_of_le6 (1588 + 1526 * 1) (by decide)) (le_two_pow_100_of_le6 3 (by decide))
      (le_trans (by decide : 1 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.zero_lt_two (by decide))) (Nat.le_refl 1)
      hNotesCap fullDrvFn (fun _ _ => rfl) hDomV hAdoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit
      hF1CR
      (fun i _ => witnessSched6_avail std salt0 i)
      (fun i _ => witnessSched6_distinct std salt0 i)
      (fun i _ => witnessSched6_returned std salt0 i)
      (fun i _ => witnessSched6_wt std salt0 i)
      (fun i _ => witnessSched6_et std salt0 i)
      (fun i _ => witnessSched6_mu std salt0 i)
      (fun i _ => witnessSched6_nu std salt0 i)
      (fun i _ => witnessSched6_guards std salt0 i)
      hC hdom hWithin
      (fun _ _ _ => rfl)
      (fun i _ row => by
        rcases row with ⟨r, hr⟩
        have hr0 : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
        subst hr0
        exact realCompiledPayment_traceInputKey std (i.2 0) salt0)
      witness6_hViewIndep
      (fun u i _ => witness6_hPlanOf std salt0 u i)
      (fun u i _ => witness6_hSaltsOf std salt0 u i)
      (by
        dsimp only [b, lawPage, Phi_ideal, theftContractWin, inSupp, protectedKeys, initial,
          simInitial, serialize, own] at hHKDF ⊢
        convert hHKDF using 1
        funext z
        exact propext (by simp)) hROM hCR
  -- Concrete commit facts on `H0`:
  have hCommitH0 : ∀ i seeds rc, ∃ txDep txWdr txRej,
      fullTs i seeds rc H0 = [txDep, txWdr, txRej] ∧
      txDep.1.committed = true ∧
      txWdr.1.committed = true ∧
      nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master (fullTs i seeds rc H0) ∧
      calls i seeds rc H0 ≠ [] ∧
      txRej.1.committed = false := by
    intro i seeds rc
    obtain ⟨own0, own1, own2, hV⟩ := hVis3 i seeds rc H0
    let step0 := stepTx ks.pool runner0 deployState ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, own0⟩
    let step1 := stepTx ks.pool runner0 step0.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, own1⟩
    let step2 := stepTx ks.pool runner0 step1.2 ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H0, own2⟩
    have hFullEq : fullTs i seeds rc H0 = [step0.1, step1.1, step2.1] := by
      dsimp only [fullTs, visibleTransactions]; rw [hV]; rfl
    obtain ⟨_, hDepCom, _⟩ := poolExecRunner_deposit_commits ks.pool ks.payer rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf deployState cDep
      ((ShaCall.terminal cDep).run dc lc H0) own0 logDep hDepPool hDepMagic hDepTrace
    obtain ⟨hWdrCom, _, _, _, _, _, _, _, hSingle⟩ := poolExecRunner_withdrawal_commits
      ks.pool ks.payer ks.master rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
      envOf metasOf bodyOf step0.2 cWdr ((ShaCall.terminal cWdr).run dc lc H0) own1 logWdr
      mAcc inputsWdr nWdr hWdrPool hWdrIdx0 hWdrMaster hWdrLoad hWdrNull hWdrAcceptH0 hWdrTrace
    obtain ⟨_, hRejCom, _⟩ := poolExecRunner_rejected_rolls_back ks.pool ks.payer rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf step1.2 cRej
      ((ShaCall.terminal cRej).run dc lc H0) own2 hRejData
    have hNullMem : nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master (fullTs i seeds rc H0) := by
      rw [hFullEq]
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      right; left
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti at hSingle
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hSingle
      rw [hSingle]; exact List.mem_cons_self
    have hCallsNe : calls i seeds rc H0 ≠ [] := by
      dsimp only [calls]
      rw [hV]
      unfold extractedPoolCalls
      have hMagW : hasTerminalMagic cWdr.data := AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hWdrLoad
      have hDepNot : ¬ (cDep.pool = ks.pool ∧ hasTerminalMagic cDep.data ∧
          terminalCallSucceeded ks.pool cDep ((ShaCall.terminal cDep).run dc lc H0)) :=
        fun h => not_hasTerminalMagic_of_deposit cDep.data hDepMagic h.2.1
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [ite_eq_right hDepNot, ite_eq_left ⟨hWdrPool, hMagW, hWdrAcceptH0⟩]
      exact List.cons_ne_nil _ _
    exact ⟨step0.1, step1.1, step2.1, hFullEq, hDepCom, hWdrCom, hNullMem, hCallsNe, hRejCom⟩
  refine ⟨realWalletPhi6_ne_ideal, hTreeInv, fun i => witnessSched6_col8_length std salt0 i,
    hCommitH0, hNodup,
    fun i hi seeds rc H => hVaults i hi seeds rc (trackedVault ks.vault) List.mem_cons_self H,
    ?_, ?_⟩
  · refine le_trans ?_ hExact
    refine unifiedSeedMass_mono realWalletPhi6 lawSeed _ _ (fun i hi x coins h => ?_)
    rcases h with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ?_
      dsimp only [poolTheftWin] at h2
      rw [dite_eq_left (Or.inr hi)] at h2
      dsimp only [protectedKeys, calls, initial, simInitial, serialize, own] at h2 ⊢
      rw [dite_eq_left (Or.inr hi)]
      exact h2
  · refine le_trans ?_ (hD4 (le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.zero_lt_two (by decide)))
      (le_two_pow_114_of_le6 (poseidonBudgetTheftB5 1 10000 2 2 3)
        (by unfold poseidonBudgetTheftB5 theftCollisionAllowance; decide)))
    refine unifiedSeedMass_mono realWalletPhi6 lawSeed _ _ (fun i hi x coins h => ?_)
    rcases h with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ?_
      dsimp only [poolTheftWin] at h2
      rw [dite_eq_left (Or.inr hi)] at h2
      dsimp only [protectedKeys, calls, initial, simInitial, serialize, own] at h2 ⊢
      rw [dite_eq_left (Or.inr hi)]
      exact h2

#print axioms witnessSched6_returned
#print axioms witnessSched6_col8_length
#print axioms driver_threeRound6_visible
#print axioms driver_fourRound6_visible
#print axioms nonvacuity_theoremB5_pool_exec

end AspisE2E.TheoremB5WitnessV6
