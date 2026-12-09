import PlatformWord
import CpAlignModelSemHelpers

/-!
# CpAlign Stages 5–14 Model-to-Model Prefix Assembly (`CpAlignModelSemA`)

Part A of Stages 5–17 model-to-model alignment:
1. Compact non-inlining `g32*` definitions and `G32ZeroPadEnv` / `mkG32Env` bundle.
2. Small standalone helpers (`raw_payload_of_material_accepted`, `lastState3_treeCode_eq`,
   `attemptInput27_padding_eq`, `mask_pv_eq_rustSem_maskSum`).
3. `ModelSemPrefix` and `model_sem_prefix_aligned` (Stages 5–14: prelude, C1/C2 leaves and roots,
   challenges `lambda`/`chi`/`later[0..12]`, `OffPole`, helper column `h1`, `maskSum`, and
   state entering row 15).
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open AspisR1 hiding childIndex
open AspisR1.SemanticCoefficientCodec AspisR1.OraclePortCompactDraft
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFinalRowsW5 AspisRefine.HonestFrontW5
open AspisRefine.HonestFrontCausalW13 AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestConcreteCompleteW17 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32 AspisRefine.HonestExplicitAcceptW17
open AspisRefine.OpeningRustW12 AspisRefine.HonestOpeningCausalW13
open AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestOpeningClaims
open AspisRefine.HonestOpeningRows AspisRefine.HonestOpeningFolds
open AspisRefine.HonestWordPacking AspisRefine.HonestStoredRoots
open AspisRefine.NodeMerkleW14 AspisRefine.PayloadW10 AspisRefine.IdentifyW6
open AspisRefine.ComposeW8 AspisRefine.G37 AspisRefine.TraceLink
open AspisRefine.PublicWitnessW14 AspisRefine.HonestProviderW15
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal PVSim.ConsumerBridge
open PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords
open PTOP.TraceModelP PTOP.TracePhysP PTOP.ComposeArithmetic23P
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PTOP.ComposeReadback47P PTOP.ComposeReadback49P
open PTOP.AspisPrivacyCertificate50P
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

theorem rowOf_padding_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).padding =
      padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep := by
  dsimp only [rowOf, rowQuickInputAllSlots, PTOP.R2L.Asm3.rowQuickInput, ManySpend.input,
    PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  rfl

theorem rowOf_arith4_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).arith4 =
      arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard := by
  dsimp only [rowOf, rowQuickInputAllSlots, PTOP.R2L.Asm3.rowQuickInput, ManySpend.input,
    PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  rw [protocolLayout_eq_pvLayout c]
  rfl

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  pvG Native.domain NonVacuityW12.honestTrace honestReg extraCoefficients
  PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
  baseRuleCausal prefixOf HonestOpeningClaims.lowDot

/-! ## 1. Compact Zero-Padded G32 Context (`g32*` + `G32ZeroPadEnv`) -/

def g32Sw (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) :
    SourcePubWitness x w := chooseSourcePub x w hwh

def g32T (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) :
    R0P.Trace HonestSpend.M31 := honestTrace x w hwh.1

def g32Reg (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) :
    List (HelperColumnW8.RLink QM31Exact) := honestReg x (g32T x w hwh)

def g32Sorted (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) :
    List (Fin 1024) := ActiveW10.schedRows ((g32Reg x w hwh).map HelperColumnW8.RLink.row)

theorem g32Checks
    (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) :
    TerminalW10.PublicChecks (g32Sw x w hwh).sp :=
  PublicW12.publicChecks_of_wallet_w12
    (g32Sw x w hwh).sp x w hwh.1 (g32Sw x w hwh).hpub (g32Sw x w hwh).pc
    (g32Sw x w hwh).hprov (g32Sw x w hwh).hfeeCanon

def g32Rand (c : CompiledPayment) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    AttemptRandomness := (slicerOfPVSim H (runOfEmitted c pc H)).slice [] k8

def g32C (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    R0P.Trace HonestSpend.M31 := rustMaskedTrace (g32T x w hwh) (g32Rand c pc H k8).m

def g32DCol (c : CompiledPayment) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    Fin 1024 → QM31Exact := balancedD (g32Rand c pc H k8).dRaw

def g32PadQ (c : CompiledPayment) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    Fin 1024 → QM31Exact := HonestHelperW2.samplePad (g32Rand c pc H k8).padDraws

def g32C1w (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    LiteralTranscript.C1Word := rustC1Word (mBaseOf (g32C c x w hwh pc H k8)) (m28Of (g32DCol c pc H k8))

def g32R0 (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) : State :=
  root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 (g32C1w c x w hwh pc H k8)) (g32Rand c pc H k8).salts

def g32C2Rule (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    LiteralTranscript.Prefix → LiteralTranscript.C2Word :=
  c2RuleOfR (g32Rand c pc H k8).gCol (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8)

def g32VRule (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    LiteralTranscript.Prefix → LiteralTranscript.VWord :=
  vRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
    (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8)

def g32SemRaw
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    LiteralTranscript.Prefix → SemanticPrefixCodec.Full :=
  semRuleRawOfR AspisRR.RoundKS23.node H (g32Rand c pc H k8).salts
    (g32Sw x w hwh).pubR (g32Sw x w hwh).sp (g32Sw x w hwh).hsem (g32Sw x w hwh).pc
    (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
    (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (g32Checks x w hwh)

def g32SemRule
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    LiteralTranscript.Prefix → SemanticPrefixCodec.Full :=
  fun P => HonestStoredRoots.setRoot (g32SemRaw c x w hwh pc H k8 P)
    (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 P))
      (g32Rand c pc H k8).salts)

def g32OpenRaw (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    LiteralTranscript.Prefix → SelectedOpeningData.Payloads :=
  openRuleOfR AspisRR.RoundKS23.node H (g32Rand c pc H k8).salts
    (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
    (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8)

def g32OpenRule (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    LiteralTranscript.Prefix → SelectedOpeningData.Payloads :=
  fun P => HonestStoredRoots.setFoldedRoot (g32OpenRaw c x w hwh pc H k8 P)
    (root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (g32VRule c x w hwh pc H k8 P))
      (g32Rand c pc H k8).salts)

def g32B
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) :
    HonestTranscriptW5.Step :=
  baseRuleCausal (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
    (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)

def g32Pf
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8)
    (pub : AspisRR.Public) : Nat → LiteralTranscript.Prefix :=
  prefixOf [] H pub (g32B c x w hwh pc H k8)

/-- Compact bundle of the exact zero-padded G32 causal objects for attempt `k8`. -/
structure G32ZeroPadEnv
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8)
    (pub : AspisRR.Public) where
  sw : SourcePubWitness x w
  T : R0P.Trace HonestSpend.M31
  reg : List (HelperColumnW8.RLink QM31Exact)
  sorted : List (Fin 1024)
  checks : TerminalW10.PublicChecks sw.sp
  rand : AttemptRandomness
  C : R0P.Trace HonestSpend.M31
  dCol : Fin 1024 → QM31Exact
  padQ : Fin 1024 → QM31Exact
  c1w : LiteralTranscript.C1Word
  r0 : State
  c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word
  vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord
  semRaw : LiteralTranscript.Prefix → SemanticPrefixCodec.Full
  semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full
  openRaw : LiteralTranscript.Prefix → SelectedOpeningData.Payloads
  openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads
  B : HonestTranscriptW5.Step
  Pf : Nat → LiteralTranscript.Prefix

def mkG32Env
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8)
    (pub : AspisRR.Public) :
    G32ZeroPadEnv c x w hwh pc H k8 pub :=
  { sw := g32Sw x w hwh
    T := g32T x w hwh
    reg := g32Reg x w hwh
    sorted := g32Sorted x w hwh
    checks := g32Checks x w hwh
    rand := g32Rand c pc H k8
    C := g32C c x w hwh pc H k8
    dCol := g32DCol c pc H k8
    padQ := g32PadQ c pc H k8
    c1w := g32C1w c x w hwh pc H k8
    r0 := g32R0 c x w hwh pc H k8
    c2Rule := g32C2Rule c x w hwh pc H k8
    vRule := g32VRule c x w hwh pc H k8
    semRaw := g32SemRaw c x w hwh pc H k8
    semRule := g32SemRule c x w hwh pc H k8
    openRaw := g32OpenRaw c x w hwh pc H k8
    openRule := g32OpenRule c x w hwh pc H k8
    B := g32B c x w hwh pc H k8
    Pf := g32Pf c x w hwh pc H k8 pub }

/-! ## 2. Prefix Helpers -/

private theorem raw_payload_of_material_accepted
    (c : CompiledPayment) (pc : PC50) (H : Bytes → State) (k8 : Fin 8)
    (ns : Store) (readyRaw : PVSim.Prelude.Ready)
    (hmat : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
      ((rowOf c realModelGuard4).data k8.val).witness
      (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2 ns).outcome = .Accepted readyRaw)
    (i : Nat) :
    readyRaw.payload i =
      (c1Leaf23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant Native.domain
        (restrictReady21 readyRaw) i).val := by
  have hm' := hmat
  unfold PVSim.Prelude.material at hm'
  dsimp only at hm'
  generalize hm : (PVSim.Prelude.stream H false (PVSim.Prelude.answer H
    (PVSim.Prelude.maskFrame (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2.root))
    21345 PVSim.Prelude.initial).value = mv at hm'
  cases mv with
  | none => cases hm'
  | some ms =>
    dsimp only at hm'
    generalize hd : (PVSim.Prelude.stream H true (PVSim.Prelude.answer H (.dSeed
      (PVSim.Prelude.answer H (PVSim.Prelude.bindingFrame (runOfEmitted c pc H k8).1))
      (PVSim.Prelude.answer H (PVSim.Prelude.sourceFrame (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2.root))))
      4096 PVSim.Prelude.initial).value = dv at hm'
    cases dv with
    | none => cases hm'
    | some ds =>
      injection hm' with hacc_eq
      subst hacc_eq
      rw [rowOf_encoder_eq c realModelGuard4 k8.val]
      rfl

private theorem lastState3_treeCode_eq (pub : AspisRR.Public) (H : Bytes → State) (d : PModel.Input) :
    lastState3 (eval H (treeCode pub d 18)).2 =
      H (frameAddress pub (.start (PModel.foldRow pub H d 18 0))) := by
  rw [treeCode_eval]
  exact lastState3_run pub H d 18

private theorem attemptInput27_padding_eq
    (c : CompiledPayment) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (qReady readyRaw : PVSim.Prelude.Ready)
    (hacc : (eval H (preludeProgram14m (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)
      (backbone21 (attemptInput c pc)).publicInput)).2.outcome = .Accepted qReady)
    (hrr : restrictReady21 qReady = restrictReady21 readyRaw) :
    (attemptInput27 H (attemptInput c pc) k8.val st_k).padding =
      padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (restrictReady21 readyRaw) := by
  change paddingAt14m H (backbone21 (attemptInput c pc)) (padding21 (attemptInput c pc))
      (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) = _
  unfold paddingAt14m selectPadding14m
  rw [hacc]
  dsimp only [padding21]
  have hsp : (attemptInput c pc).padding = (rowOf c realModelGuard4).padding := rfl
  rw [hsp, rowOf_padding_eq c realModelGuard4]
  have hrr' : restrictReady21 (restrictReady qReady) = restrictReady21 readyRaw := hrr
  rw [hrr']

private theorem mask_pv_eq_rustSem_maskSum
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (hs : List Semantic.Q)
    (r : RustSem)
    (hC : r.C = rustMaskedTrace (honestTrace x w hwh.1) ((slicerOfPVSim H runOf).slice [] k8).m)
    (hg : r.g = ((slicerOfPVSim H runOf).slice [] k8).gCol)
    (hd : r.d = balancedD ((slicerOfPVSim H runOf).slice [] k8).dRaw)
    (hm : r.maskFn = honestMaskFn) :
    maskSum23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw) hs = q4OfQM31Exact r.maskSum := by
  let C_pv0 := columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
    (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw) 0 0
  let r0Mask : RustSem :=
    { C := rustMaskedTrace (honestTrace x w hwh.1) ((slicerOfPVSim H runOf).slice [] k8).m,
      h1 := fun b => qm31Equiv (C_pv0 26 (PTOP.TracePhysP.physEquiv b)),
      g := ((slicerOfPVSim H runOf).slice [] k8).gCol,
      d := balancedD ((slicerOfPVSim H runOf).slice [] k8).dRaw,
      pad := fun _ => 0, chQ := fun _ => 0,
      maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
  have hms_eq : r.maskSum = r0Mask.maskSum := by
    unfold RustSem.maskSum
    refine congrArg₂ LibraW6.maskSumRust (funext fun b => ?_) (by rw [hd])
    unfold RustSem.rowMask
    have h015 : (fun k : Fin 16 => r.cols (Fin.castLE RustSem.oracle._proof_4 k) b) =
        (fun k : Fin 16 => r0Mask.cols (Fin.castLE RustSem.oracle._proof_4 k) b) := by
      funext k
      unfold RustSem.cols
      rw [ite_eq_right (by dsimp only [Fin.castLE]; have := k.isLt; omega),
        ite_eq_right (by dsimp only [Fin.castLE]; have := k.isLt; omega),
        ite_eq_right (by dsimp only [Fin.castLE]; have := k.isLt; omega),
        ite_eq_right (by dsimp only [Fin.castLE]; have := k.isLt; omega),
        ite_eq_right (by dsimp only [Fin.castLE]; have := k.isLt; omega),
        ite_eq_right (by dsimp only [Fin.castLE]; have := k.isLt; omega), hC]
    have h1625 : (fun k : Fin 10 => r.cols ⟨16 + k.val, by omega⟩ b) =
        (fun k : Fin 10 => r0Mask.cols ⟨16 + k.val, by omega⟩ b) := by
      funext k
      unfold RustSem.cols
      rw [ite_eq_right (by dsimp only; have := k.isLt; omega), ite_eq_right (by dsimp only; have := k.isLt; omega),
        ite_eq_right (by dsimp only; have := k.isLt; omega), ite_eq_right (by dsimp only; have := k.isLt; omega),
        ite_eq_right (by dsimp only; have := k.isLt; omega), ite_eq_right (by dsimp only; have := k.isLt; omega), hC]
    have h27 : r.cols 27 b = r0Mask.cols 27 b := by
      unfold RustSem.cols; simp [hg, r0Mask]
    rw [hm, h015, h1625, h27]
  have hr0_cols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (r0Mask.cols l b) = C_pv0 l (PTOP.TracePhysP.physEquiv b) := by
    intro l b
    unfold RustSem.cols
    by_cases hl16 : l.val < 16
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hbase := rustMaskedTrace_eq_columnsAt23_base c x w hwh htrace H runOf [] k8 readyRaw hp_eq
        0 0 ⟨l.val, hl16⟩ b
      dsimp only at hbase
      have hl_eq : l = ⟨(⟨l.val, hl16⟩ : Fin 16).val, by omega⟩ := Fin.ext rfl
      rw [← hl_eq] at hbase
      exact (qm31Equiv_symm_embedQ _).trans hbase
    · by_cases hl26 : l.val < 26
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hk : l.val - 16 < 10 := by omega
        have hmo := rustMaskedTrace_eq_columnsAt23_maskOnly c x w hwh H runOf [] k8 readyRaw hp_eq
          0 0 ⟨l.val - 16, hk⟩ b
        dsimp only at hmo
        have hl_eq : l = ⟨16 + (⟨l.val - 16, hk⟩ : Fin 10).val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hl_eq] at hmo
        exact (qm31Equiv_symm_embedQ _).trans hmo
      · by_cases hl26e : l.val = 26
        · rw [ite_eq_left hl26e]
          have hl_eq : l = (26 : Fin 29) := Fin.ext hl26e
          rw [hl_eq]
          exact RingEquiv.symm_apply_apply qm31Equiv _
        · by_cases hl27 : l.val = 27
          · rw [ite_eq_right hl26e, ite_eq_left hl27]
            have hl_eq : l = (27 : Fin 29) := Fin.ext hl27
            rw [hl_eq]
            exact gCol_eq_columnsAt23 c H runOf [] k8 readyRaw hp_eq 0 0 b
          · have hl28 : l.val = 28 := by have := l.isLt; omega
            rw [ite_eq_right hl26e, ite_eq_right hl27, ite_eq_left hl28]
            have hl_eq : l = (28 : Fin 29) := Fin.ext hl28
            rw [hl_eq]
            exact balancedD_eq_columnsAt23 c H runOf [] k8 readyRaw hp_eq 0 0 b
  have hrow14_eq := rustSem_maskSum_eq_row14 r0Mask rfl C_pv0 hr0_cols
  rw [← hms_eq] at hrow14_eq
  apply MRep.injective
  rw [(qm31Equiv_mrep_of_q4_eq rfl).symm, hrow14_eq]
  unfold maskSum23
  refine Eq.trans (Equiv.apply_symm_apply MRep _) ?_
  have hg : (PR c).g = pvG := pvG_eq_PR_g c
  change row14 (PR c).g.w (extraCoefficients (PR c).g.order (PR c).g.first) C_pv0 =
    row14 pvG.w (extraCoefficients pvG.order pvG.first) C_pv0
  rw [hg]
  rfl

theorem g32SemRule_row1
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8)
    (P : LiteralTranscript.Prefix) :
    (g32SemRule c x w hwh pc H k8 P ⟨1, by omega⟩).val = .empty := by
  unfold g32SemRule g32SemRaw HonestStoredRoots.setRoot semRuleRawOfR PayloadW10.payloads
  simp only [show (1 : Nat) ≠ 2 by omega, ↓reduceDIte, show (1 : Nat) ≠ 14 by omega,
    show ¬ (15 ≤ (1 : Nat)) by omega]

theorem g32SemRule_row2
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8)
    (P : LiteralTranscript.Prefix) :
    (g32SemRule c x w hwh pc H k8 P ⟨2, by omega⟩).val =
      .c2Root (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 P))
        (g32Rand c pc H k8).salts) := by
  unfold g32SemRule HonestStoredRoots.setRoot
  simp only [↓reduceDIte]

theorem g32SemRule_empty_3_13
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8)
    (P : LiteralTranscript.Prefix) (i : Nat) (h3 : 3 ≤ i) (h13 : i ≤ 13) :
    (g32SemRule c x w hwh pc H k8 P ⟨i, by omega⟩).val = .empty := by
  unfold g32SemRule g32SemRaw HonestStoredRoots.setRoot semRuleRawOfR PayloadW10.payloads
  simp only [show i ≠ 2 by omega, ↓reduceDIte, show i ≠ 14 by omega, show ¬ (15 ≤ i) by omega]

theorem g32SemRule_row14
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8)
    (P : LiteralTranscript.Prefix) :
    (g32SemRule c x w hwh pc H k8 P ⟨14, by omega⟩).val =
      .maskSum (ComposeW8.lowOf (rustSemOfPrefixR (g32Sw x w hwh).pubR
        (g32Sw x w hwh).sp (g32Sw x w hwh).hsem (g32Sw x w hwh).pc (g32C c x w hwh pc H k8)
        (g32Rand c pc H k8).gCol (g32DCol c pc H k8) (g32Reg x w hwh) (g32Sorted x w hwh)
        (g32PadQ c pc H k8) (g32Checks x w hwh) P).maskSum) := by
  unfold g32SemRule g32SemRaw HonestStoredRoots.setRoot semRuleRawOfR PayloadW10.payloads
  simp only [show (14 : Nat) ≠ 2 by omega, ↓reduceDIte]

/-! ## 3. Stages 5–14 Prefix Theorem (`ModelSemPrefix` + `model_sem_prefix_aligned`) -/

structure ModelSemPrefix
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready) : Prop where
  hp_eq : pvPairOfRun H (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2 =
    readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw)
  hsalts : ∀ t : Fin 3, ∀ i < 2 ^ 18,
    (g32Rand c pc H k8).salts t.val i =
      if t.val = 0 then readyRaw.c1Salt i
      else if t.val = 1 then readyRaw.c2Salt i
      else PVSim.Prelude.answer H
        (PVSim.Prelude.saltFrame H (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2.saltSeed 0x72 i)
  offPole :
    let B := g32B c x w hwh pc H k8
    HonestCopyHelper.OffPole
      (PayloadW10.unlift (chalVal (chalAt [] H pub B 0)))
      (PayloadW10.unlift (chalVal (chalAt [] H pub B 1)))
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ (g32T x w hwh))
  c1_leaf_eq :
    ∀ i < 2 ^ 18, readyRaw.payload i = MixedLeafEncoding.encodeC1 (HonestWordPacking.c1 (g32C1w c x w hwh pc H k8) i)
  c2_leaf_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    ∀ i < 2 ^ 18,
      (backbone21 (attemptInput c pc)).encodeC2 (restrictReady q.ready) q.sem.helper i =
        MixedLeafEncoding.encodeC2 (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)) i)
  hfold_q :
    let d := attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k
    PModel.foldRow pub H (PVSim.PreludeJoin.input (nonceId d.coins.1) q.ready) 18 0 = g32R0 c x w hwh pc H k8
  hr1_c2 :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let d := attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k
    Semantic.root pub H (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper
      (fun _ => (backbone21 (attemptInput c pc)).encodeC2 (restrictReady q.ready))) 18 =
      root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)))
        (g32Rand c pc H k8).salts
  hlam :
    let B := g32B c x w hwh pc H k8
    q.sem.lambda = q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 0)))
  hchi :
    let B := g32B c x w hwh pc H k8
    q.sem.chi = q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 1)))
  hlater :
    let B := g32B c x w hwh pc H k8
    ∀ j : Fin 13, q.sem.later[j.val]? =
      some (q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (2 + j.val)))))
  hsem_st :
    let B := g32B c x w hwh pc H k8
    q.sem.state = (chalAt [] H pub B 14).2
  hh1_const :
    let Pf := g32Pf c x w hwh pc H k8 pub
    ∀ n, 2 ≤ n → n ≤ 33 →
      h1OfPrefix (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf n) =
        h1OfPrefix (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2)
  hmask_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let sw := g32Sw x w hwh
    let r14 := rustSemOfPrefixR sw.pubR sw.sp sw.hsem sw.pc
      (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
      (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8)
      (g32Checks x w hwh) (Pf 14)
    (backbone21 (attemptInput c pc)).maskSum (restrictReady q.ready) q.sem.helper = q4OfQM31Exact r14.maskSum
  hraw_pad :
    ∃ raw : List Q4,
      helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
        (WR c).pre (WR c).index (WR c).variant q.sem.lambda q.sem.chi = .ok raw ∧
      Semantic.applyPadding
        (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
          (restrictReady21 readyRaw)) raw = .ok q.sem.helper

theorem model_sem_prefix_aligned
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (hpub_eq : (attemptInput c pc).publicInput = pub)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (ns : Store) (readyRaw : PVSim.Prelude.Ready)
    (hmat : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
      ((rowOf c realModelGuard4).data k8.val).witness
      (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2 ns).outcome = .Accepted readyRaw)
    (hfin : finiteReady readyRaw = q.ready) :
    ModelSemPrefix c x w hwh pc H k8 st_k modelPub pub q readyRaw := by
  let s := attemptInput c pc
  let s7 := attemptInput27 H s k8.val st_k
  let d := attemptData7 (backbone21 s).data k8.val st_k
  let runOf := runOfEmitted c pc H
  let B := g32B c x w hwh pc H k8
  let Pf := g32Pf c x w hwh pc H k8 pub
  obtain ⟨_, _, _, hs0, hs1, hs2, hp_eq⟩ := slicerOfPVSim_of_material_accepted H
    (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
    ((rowOf c realModelGuard4).data k8.val).witness runOf ns [] k8 readyRaw hmat
  have hsalts : ∀ t : Fin 3, ∀ i < 2 ^ 18,
      (g32Rand c pc H k8).salts t.val i =
        if t.val = 0 then readyRaw.c1Salt i
        else if t.val = 1 then readyRaw.c2Salt i
        else PVSim.Prelude.answer H
          (PVSim.Prelude.saltFrame H (runOf k8).1 (runOf k8).2.saltSeed 0x72 i) := by
    intro t i _
    fin_cases t
    · simp only [↓reduceIte]; exact congrFun hs0 i
    · simp only [↓reduceIte]; exact congrFun hs1 i
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; exact hs2 i
  have hc1_leaf : ∀ i < 2 ^ 18, readyRaw.payload i = MixedLeafEncoding.encodeC1 (HonestWordPacking.c1 (g32C1w c x w hwh pc H k8) i) := by
    intro i hi
    rw [raw_payload_of_material_accepted c pc H k8 ns readyRaw hmat i]
    exact c1Leaf23_eq_encodeC1 c x w hwh htrace H runOf [] k8 readyRaw hp_eq ⟨i, hi⟩
  have hr0_raw : PModel.foldRow pub H ⟨k8.val, readyRaw.payload, readyRaw.c1Salt⟩ 18 0 = g32R0 c x w hwh pc H k8 :=
    root0_eq_of_slicerOfPVSim c x w hwh htrace pub H runOf ns [] k8 readyRaw hmat
  have hrr_eq : restrictReady21 q.ready = restrictReady21 readyRaw := by
    rw [← hfin]; exact restrictReady21_finiteReady readyRaw
  have hpad_eq : s7.padding = padding23 modelPivot (PR c).g MBase (protocolLayout (PR c))
      MWords MTower MRep (restrictReady21 readyRaw) :=
    attemptInput27_padding_eq c pc H k8 st_k q.ready readyRaw q.accepted hrr_eq
  have hsem_ev := q.semantic
  unfold semanticRun26 at hsem_ev
  dsimp only at hsem_ev
  rw [semanticCode_eval] at hsem_ev
  dsimp only at hsem_ev
  unfold semanticFrom3 at hsem_ev
  dsimp only at hsem_ev
  have hs7_pub : s7.publicInput = pub := hpub_eq
  have hs7_helper : s7.helper = helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (WR c).pre (WR c).index (WR c).variant := rfl
  have hs7_enc : ∀ r hs i, s7.encodeC2 r hs i =
      encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c))
        MWords MTower MRep (WR c).pre (WR c).index (WR c).variant Native.domain
        (restrictReady21 r) hs i := by
    intro r hs i
    change (rowOf c realModelGuard4).encodeC2 (restrictReady21 r) hs i = _
    rw [rowOf_encodeC2_eq c realModelGuard4]
  have hs7_mask : ∀ r hs, s7.maskSum r hs =
      maskSum23 modelPivot (PR c).g MBase (protocolLayout (PR c))
        MWords MTower MRep (WR c).pre (WR c).index (WR c).variant (restrictReady21 r) hs :=
    fun _ _ => rfl
  have hs7_enc_fn : s7.encodeC2 = fun r hs i =>
      encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c))
        MWords MTower MRep (WR c).pre (WR c).index (WR c).variant Native.domain
        (restrictReady21 r) hs i := funext fun r => funext fun hs => funext fun i => hs7_enc r hs i
  have hs7_mask_fn : s7.maskSum = fun r hs =>
      maskSum23 modelPivot (PR c).g MBase (protocolLayout (PR c))
        MWords MTower MRep (WR c).pre (WR c).index (WR c).variant (restrictReady21 r) hs :=
    funext fun r => funext fun hs => hs7_mask r hs
  rw [hs7_pub, hpad_eq, hs7_helper, hs7_enc_fn, hs7_mask_fn] at hsem_ev
  have hfold_q : PModel.foldRow pub H (PVSim.PreludeJoin.input (nonceId d.coins.1) q.ready) 18 0 = g32R0 c x w hwh pc H k8 := by
    rw [← hr0_raw]
    apply foldRow_congr_lt pub H _ _ 18
    · intro i _; rw [← hfin]; rfl
    · intro i hi; rw [← hfin]; exact PVSim.Causal.finiteSalts_lookup readyRaw.c1Salt (2 ^ 18) i hi
    · exact le_refl 18
    · decide
  have hlast_st : lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId d.coins.1) q.ready) 18)).2 =
      Semantic.initialState pub H k8.val readyRaw 18 := by
    rw [lastState3_treeCode_eq, hfold_q, ← hr0_raw]
    rfl
  rw [hlast_st] at hsem_ev
  set z0 := Semantic.step pub H (Semantic.initialState pub H k8.val readyRaw 18) 0 0 []
  set z1 := Semantic.step pub H z0.state 1 0 []
  cases hraw : helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (WR c).pre (WR c).index (WR c).variant z0.value z1.value with
  | error why => rw [hraw] at hsem_ev; cases hsem_ev
  | ok raw =>
    rw [hraw] at hsem_ev; dsimp only at hsem_ev
    cases hpad : Semantic.applyPadding
        (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
          (restrictReady21 readyRaw)) raw with
    | error why => rw [hpad] at hsem_ev; cases hsem_ev
    | ok hs =>
      rw [hpad] at hsem_ev; dsimp only at hsem_ev
      by_cases hlen : hs.length ≠ 1024
      · rw [ite_eq_left hlen] at hsem_ev; cases hsem_ev
      · rw [ite_eq_right hlen] at hsem_ev
        by_cases hsum : Semantic.sum hs ≠ Semantic.zero
        · rw [ite_eq_left hsum] at hsem_ev; cases hsem_ev
        · rw [ite_eq_right hsum] at hsem_ev
          have hsem_eq := Semantic.Outcome.success.inj hsem_ev
          have hlam_eq : q.sem.lambda = z0.value := (congrArg Semantic.Success.lambda hsem_eq).symm
          have hchi_eq : q.sem.chi = z1.value := (congrArg Semantic.Success.chi hsem_eq).symm
          have hhs_eq : q.sem.helper = hs := (congrArg Semantic.Success.helper hsem_eq).symm
          have hc2_eq : q.sem.c2 = Semantic.root pub H
              (Semantic.c2Input (nonceId d.coins.1) q.ready hs
                (fun _ => encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
                  (WR c).pre (WR c).index (WR c).variant Native.domain (restrictReady21 (restrictReady q.ready)))) 18 :=
            (congrArg Semantic.Success.c2 hsem_eq).symm
          set mask_pv := maskSum23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
            (WR c).pre (WR c).index (WR c).variant (restrictReady21 (restrictReady q.ready)) hs
          have hlater_eq : q.sem.later =
              (Semantic.rows pub H (Semantic.payloads q.sem.c2 mask_pv) 2 13 z1.state).values := by
            rw [hc2_eq]; exact (congrArg Semantic.Success.later hsem_eq).symm
          have hst_sem_eq : q.sem.state =
              (Semantic.rows pub H (Semantic.payloads q.sem.c2 mask_pv) 2 13 z1.state).state := by
            rw [hc2_eq]; exact (congrArg Semantic.Success.state hsem_eq).symm
          have hsem1 := g32SemRule_row1 c x w hwh pc H k8
          have hsem2 := g32SemRule_row2 c x w hwh pc H k8
          have hsem3_13 := g32SemRule_empty_3_13 c x w hwh pc H k8
          have h8 := stage8_row0_row1_eq c x w hwh htrace pub H runOf ns [] k8 readyRaw hmat
            (g32SemRule c x w hwh pc H k8) hsem1
            (g32C2Rule c x w hwh pc H k8) (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
          dsimp only at h8
          set lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
          set chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
          have hlam_q4 : q4OfQM31Exact lam = z0.value := h8.2.1.symm
          have hchi_q4 : q4OfQM31Exact chi = z1.value := h8.2.2.2.symm
          have hoff : HonestCopyHelper.OffPole lam chi
              (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ (g32T x w hwh)) := by
            have hnr := not_refusedPoleTest_of_helperAllSlots23 c x w hwh htrace hidx hvar
              lam chi z0.value z1.value hlam_q4 hchi_q4 raw hraw
            unfold RefusedPoleTest at hnr
            exact not_not.mp hnr
          have h13 := stage13_rows2_to_13_eq c x w hwh htrace hidx hvar pub H runOf ns [] k8 readyRaw hmat
            (g32SemRule c x w hwh pc H k8) hsem1 hsem2 hsem3_13
            (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8) raw hs mask_pv hraw hpad
          dsimp only at h13
          have h13_1 : PModel.foldRow pub (Semantic.c2Hash H)
              ⟨k8.val, encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
                (WR c).pre (WR c).index (WR c).variant Native.domain (restrictReady21 readyRaw) hs,
                readyRaw.c2Salt⟩ 18 0 =
              root1OfN AspisRR.RoundKS23.node H
                (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))) (g32Rand c pc H k8).salts := h13.1
          have hr1_d2 : q.sem.c2 = root1OfN AspisRR.RoundKS23.node H
              (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))) (g32Rand c pc H k8).salts := by
            rw [hc2_eq, ← h13_1]
            apply foldRow_congr_lt pub (Semantic.c2Hash H) _ _ 18
            · intro i _
              change encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
                (WR c).pre (WR c).index (WR c).variant Native.domain (restrictReady21 (restrictReady q.ready)) hs i = _
              rw [show restrictReady21 (restrictReady q.ready) = restrictReady21 readyRaw from hrr_eq]
            · intro i hi; rw [← hfin]; exact PVSim.Causal.finiteSalts_lookup readyRaw.c2Salt (2 ^ 18) i hi
            · exact le_refl 18
            · decide
          have hr1_c2 : Semantic.root pub H (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper
              (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18 =
              root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)))
                (g32Rand c pc H k8).salts := by
            rw [← hr1_d2, hc2_eq, hhs_eq]
            apply foldRow_congr_lt pub (Semantic.c2Hash H) _ _ 18
            · intro i _
              change (backbone21 s).encodeC2 (restrictReady q.ready) hs i = _
              exact hs7_enc (restrictReady q.ready) hs i
            · intro i _; rfl
            · exact le_refl 18
            · decide
          have hc2_leaf : ∀ i < 2 ^ 18,
              (backbone21 s).encodeC2 (restrictReady q.ready) q.sem.helper i =
                MixedLeafEncoding.encodeC2 (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)) i) := by
            intro i hi
            have henc_i : (backbone21 s).encodeC2 (restrictReady q.ready) q.sem.helper i =
                encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
                  (WR c).pre (WR c).index (WR c).variant Native.domain (restrictReady21 (restrictReady q.ready)) q.sem.helper i :=
              hs7_enc (restrictReady q.ready) q.sem.helper i
            rw [henc_i, show restrictReady21 (restrictReady q.ready) = restrictReady21 readyRaw from hrr_eq, hhs_eq]
            exact encodeC223_eq_encodeC2 c x w hwh htrace hidx hvar H runOf [] k8 readyRaw hp_eq
              (Pf 2) lam chi (prefixQ_eq_chalAt H pub B 2 0 (by omega))
              (prefixQ_eq_chalAt H pub B 2 1 (by omega))
              z0.value z1.value hlam_q4 hchi_q4 raw hs hraw hpad ⟨i, hi⟩
          have hh1_const : ∀ n, 2 ≤ n → n ≤ 33 →
              h1OfPrefix (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf n) =
                h1OfPrefix (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2) := by
            intro n hlo _
            have hPf_n : Pf n = prefixOf [] H pub B n := rfl
            have hPf_2 : Pf 2 = prefixOf [] H pub B 2 := rfl
            unfold h1OfPrefix
            rw [hPf_n, hPf_2, prefixQ_eq_chalAt H pub B n 0 (by omega), prefixQ_eq_chalAt H pub B n 1 (by omega),
              prefixQ_eq_chalAt H pub B 2 0 (by omega), prefixQ_eq_chalAt H pub B 2 1 (by omega)]
          set r14 := rustSemOfPrefixR (g32Sw x w hwh).pubR (g32Sw x w hwh).sp
            (g32Sw x w hwh).hsem (g32Sw x w hwh).pc (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol
            (g32DCol c pc H k8) (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8)
            (g32Checks x w hwh) (Pf 14)
          have hr14_mask : mask_pv = q4OfQM31Exact r14.maskSum := by
            have hmp : mask_pv = maskSum23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
                (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw) hs := by
              unfold mask_pv
              rw [show restrictReady21 (restrictReady q.ready) = restrictReady21 readyRaw from hrr_eq]
            rw [hmp]
            exact mask_pv_eq_rustSem_maskSum c x w hwh htrace H runOf k8 readyRaw hp_eq hs r14
              (by dsimp only [r14, rustSemOfPrefixR, g32C, g32T, g32Rand])
              (by dsimp only [r14, rustSemOfPrefixR, g32Rand])
              (by dsimp only [r14, rustSemOfPrefixR, g32DCol, g32Rand])
              (by dsimp only [r14, rustSemOfPrefixR])
          have h14 := stage14_row14_step_of_mask_eq pub H
            (g32SemRule c x w hwh pc H k8)
            (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
            (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
            q.sem.c2 mask_pv z1.state
            (by
              have hr1_eq' : q.sem.c2 = PModel.foldRow pub (Semantic.c2Hash H)
                  ⟨k8.val, encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
                    (WR c).pre (WR c).index (WR c).variant Native.domain (restrictReady21 readyRaw) hs,
                    readyRaw.c2Salt⟩ 18 0 := hr1_d2.trans h13.1.symm
              rw [hr1_eq']
              exact h13.2.1 12 (le_refl 12))
            r14.maskSum
            (g32SemRule_row14 c x w hwh pc H k8 (Pf 14))
            hr14_mask
          dsimp only at h14
          have hlater_all : ∀ j : Fin 13, q.sem.later[j.val]? =
              some (q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (2 + j.val))))) := by
            intro j
            by_cases hj12 : j.val < 12
            · rw [hlater_eq]
              have hr1_eq' : q.sem.c2 = PModel.foldRow pub (Semantic.c2Hash H)
                  ⟨k8.val, encodeC223 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
                    (WR c).pre (WR c).index (WR c).variant Native.domain (restrictReady21 readyRaw) hs,
                    readyRaw.c2Salt⟩ 18 0 := hr1_d2.trans h13.1.symm
              rw [hr1_eq']
              exact h13.2.2 ⟨j.val, hj12⟩
            · have hj_eq : j.val = 12 := by omega
              rw [hj_eq, hlater_eq]
              exact h14.2
          have hmask_b21 : (backbone21 s).maskSum (restrictReady q.ready) q.sem.helper = q4OfQM31Exact r14.maskSum := by
            rw [hhs_eq]
            exact (hs7_mask (restrictReady q.ready) hs).trans hr14_mask
          exact ⟨hp_eq, hsalts, hoff, hc1_leaf, hc2_leaf, hfold_q, hr1_c2,
            hlam_eq.trans hlam_q4.symm, hchi_eq.trans hchi_q4.symm, hlater_all,
            hst_sem_eq.trans h14.1, hh1_const, hmask_b21,
            ⟨raw, by rw [hlam_eq, hchi_eq]; exact hraw, by rw [hhs_eq]; exact hpad⟩⟩

end CpAlign
end
