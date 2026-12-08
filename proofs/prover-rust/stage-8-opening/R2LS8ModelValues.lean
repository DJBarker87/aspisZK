import R2LS8FoldedTree
import R2LS8SamplersVal

/-!
# Stage 8 Model Values & Interface Canonicality (`R2LS8ModelValues`)

Defines `Stage8ModelValues` and `mkStage8ModelValues` (with per-step `s8_*` helpers so
`rfl` never unfolds `blockAnswers5` or `encodeE23`), plus `valuePointCanonical_of_interface`
and `endpointCanonical_of_interface`.
-/

noncomputable section
namespace PTOP.R2L.S8

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Causal PVSim.Round23 PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.Stages PTOP.R2L.X8 PTOP.R2L.S57 PTOP.QuickPin3
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩

/-- Exact model Stage 8 opening payloads and intermediate values computed from the
Stage 7→8 model state `(semState, ctx, saltSeed, m5, columnsModel)`, domain nodes `domainNode`,
and guard public payload `c` (for `rawWeightModel`). -/
structure Stage8ModelValues {Ch : Type}
    (H : Hash) (x : Public) (semState : State) (ctx : Context) (saltSeed : State)
    (m5 : Material5) (columnsModel : Fin 29 → Fin 1024 → E5)
    (domainNode : Nat → FieldInstance54.WideE)
    (c : PTOP.GuardModel.Public Ch) where
  p27 : Bytes
  p28 : Bytes
  p29 : Bytes
  p30 : Bytes
  p31 : Bytes
  gammaModel : E5
  kappaModel : E5
  alpha0Model : E5
  alpha1Model : E5
  inactiveVal : FieldInstance54.WideE
  c1bytesVal : Bytes
  wordModel : Vector5 (2 ^ 18)
  foldedInput : PModel.Input
  foldedRoot : State

def s8_cVals (columnsModel : Fin 29 → Fin 1024 → E5) :
    Fin 29 → Fin (4 * 256) → FieldInstance54.WideE :=
  fun l j => FieldInstanceVb.ext54 (columnsModel l (PTOP.ProtocolRecords.s2Row j))

def s8_p27 (m5 : Material5) (columnsModel : Fin 29 → Fin 1024 → E5) : Bytes :=
  (PTOP.ComposeArithmetic23P.encodeE23 (fun l : Fin 29 =>
    FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.circleEval (n := 256) (s8_cVals columnsModel l)
      (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (s8Rep54 m5.z1.1))
      (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (s8Rep54 m5.z1.2))))).1

def s8_qVals (gamma : E5) (columnsModel : Fin 29 → Fin 1024 → E5) :
    Fin 1024 → FieldInstance54.WideE :=
  fun j => ∑ l : Fin 29, (FieldInstanceVb.ext54 gamma) ^ l.val * s8_cVals columnsModel l j

def s8_inactiveVal {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (gamma : E5) (columnsModel : Fin 29 → Fin 1024 → E5) : FieldInstance54.WideE :=
  ∑ j : Fin 1024, s8_qVals gamma columnsModel j *
    algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawWeightModel c 0 j)

def s8_p28 {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (gamma : E5) (columnsModel : Fin 29 → Fin 1024 → E5) : Bytes :=
  (PTOP.ComposeArithmetic23P.encodeE23 (fun _ : Fin 1 =>
    FieldInstanceVb.ext54.symm (s8_inactiveVal c gamma columnsModel))).1

def s8_wVals {Ch : Type} (c : PTOP.GuardModel.Public Ch) (kappa : E5) :
    Fin 1024 → FieldInstance54.WideE :=
  fun j => ∑ kind : Fin 7, (FieldInstanceVb.ext54 kappa) ^ kind.val *
    algebraMap FieldInstance54.QM31 FieldInstance54.WideE (rawWeightModel c kind j)

def s8_p29 {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (gamma kappa : E5) (columnsModel : Fin 29 → Fin 1024 → E5) : Bytes :=
  (PTOP.ComposeArithmetic23P.encodeE23 (fun r : Fin 7 =>
    FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.round (n := 256)
      (s8_wVals c kappa) (s8_qVals gamma columnsModel) r))).1

def s8_wordModel (gamma alpha0 : E5) (columnsModel : Fin 29 → Fin 1024 → E5)
    (domainNode : Nat → FieldInstance54.WideE) : Vector5 (2 ^ 18) :=
  fun i => FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.lineEval (n := 256)
    (PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0) (s8_qVals gamma columnsModel))
    (domainNode i.val))

def s8_foldedInput (H : Hash) (ctx : Context) (saltSeed : State)
    (wordModel : Vector5 (2 ^ 18)) : PModel.Input :=
  ⟨0,
   fun i => if hi : i < 2 ^ 16 then
     (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 => wordModel ⟨4 * i + j.val, by omega⟩)).1
   else List.replicate 128 0,
   answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx saltSeed 0x72 i))⟩

def s8_c1bytes {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (gamma kappa alpha0 : E5) (columnsModel : Fin 29 → Fin 1024 → E5) : Bytes :=
  (PTOP.ComposeArithmetic23P.encodeE23 (fun r : Fin 7 =>
    FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.round (n := 64)
      (PTOP.ProtocolRecords.dual (n := 256) (FieldInstanceVb.ext54 alpha0) (s8_wVals c kappa))
      (PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0) (s8_qVals gamma columnsModel)) r))).1

def s8_p31 (gamma alpha0 alpha1 : E5) (columnsModel : Fin 29 → Fin 1024 → E5) : Bytes :=
  (PTOP.ComposeArithmetic23P.encodeE23 (fun i : Fin 64 =>
    FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.fold (n := 64) (FieldInstanceVb.ext54 alpha1)
      (PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0) (s8_qVals gamma columnsModel)) i))).1

def mkStage8ModelValues {Ch : Type}
    (H : Hash) (x : Public) (semState : State) (ctx : Context) (saltSeed : State)
    (m5 : Material5) (columnsModel : Fin 29 → Fin 1024 → E5)
    (domainNode : Nat → FieldInstance54.WideE)
    (c : PTOP.GuardModel.Public Ch) :
    Stage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c :=
  let s0 := H (OpeningFrame5.start 2 semState).address
  let p27 := s8_p27 m5 columnsModel
  let g := blockAnswers5 H s0 27 p27
  let gammaModel := gammaSample5 g.squeezed
  let inactiveVal := s8_inactiveVal c gammaModel columnsModel
  let p28 := s8_p28 c gammaModel columnsModel
  let k := blockAnswers5 H g.advanced 28 p28
  let kappaModel := ordinarySample5 k.squeezed
  let p29 := s8_p29 c gammaModel kappaModel columnsModel
  let b0 := blockAnswers5 H k.advanced 29 p29
  let alpha0Model := ordinarySample5 b0.squeezed
  let wordModel := s8_wordModel gammaModel alpha0Model columnsModel domainNode
  let d := s8_foldedInput H ctx saltSeed wordModel
  let rootM := foldedRoot6 x H d 18
  let c1bytesVal := s8_c1bytes c gammaModel kappaModel alpha0Model columnsModel
  let p30 := bytes rootM ++ c1bytesVal
  let b1 := blockAnswers5 H b0.advanced 30 p30
  let alpha1Model := ordinarySample5 b1.squeezed
  let p31 := s8_p31 gammaModel alpha0Model alpha1Model columnsModel
  { p27, p28, p29, p30, p31, gammaModel, kappaModel, alpha0Model, alpha1Model,
    inactiveVal, c1bytesVal, wordModel, foldedInput := d, foldedRoot := rootM }

theorem canonQM31_to_valueCanonical (q : aspis_core.field.QM31) (h : CanonQM31 q) :
    ValueCanonical q :=
  ⟨⟨h.1.1, h.1.2⟩, ⟨h.2.1, h.2.2⟩⟩

theorem valuePointCanonical_of_interface (_platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :
    ValuePointCanonical built.alpha := by
  intro i hi
  have hal : built.alpha.val.length = 10 :=
    built.alpha.property.trans (show (10#usize).val = 10 from rfl)
  have hq := hI.alpha_eq ⟨i, hi⟩
  have hcan := canonQM31_of_qm31EqQ4 hq
  have hvc := canonQM31_to_valueCanonical _ hcan
  have hlt : i < built.alpha.val.length := by omega
  have heq : ∀ (inst : Inhabited aspis_core.field.QM31),
      @getElem! (List aspis_core.field.QM31) ℕ aspis_core.field.QM31
        (fun l j => j < l.length) List.instGetElem?NatLtLength inst built.alpha.val i =
        built.alpha.val[i]'hlt := fun inst => by
    letI := inst
    exact getElem!_pos built.alpha.val i hlt
  dsimp only at hvc
  rw [heq _] at hvc
  change ValueCanonical _
  rw [heq _]
  exact hvc

theorem endpointCanonical_of_interface (_platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :
    EndpointCanonical built.z := by
  intro i hi
  have hzl : built.z.val.length = 2 :=
    built.z.property.trans (show (2#usize).val = 2 from rfl)
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl
  · have hc0 := canonQM31_of_qm31EqQ4 hI.z0_eq.1
    have hc1 := canonQM31_of_qm31EqQ4 hI.z0_eq.2
    rw [getElem!_pos built.z.val 0 (by omega)] at hc0 hc1
    exact ⟨canonQM31_to_valueCanonical _ hc0, canonQM31_to_valueCanonical _ hc1⟩
  · have hc0 := canonQM31_of_qm31EqQ4 hI.z1_eq.1
    have hc1 := canonQM31_of_qm31EqQ4 hI.z1_eq.2
    rw [getElem!_pos built.z.val 1 (by omega)] at hc0 hc1
    exact ⟨canonQM31_to_valueCanonical _ hc0, canonQM31_to_valueCanonical _ hc1⟩

end PTOP.R2L.S8
end
