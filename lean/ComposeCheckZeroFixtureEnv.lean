import ComposeCheckZeroSatisfiable
import ComposeCheckZeroFinal
import FieldInstanceVb

/-! A finite-field fixture built directly on the P-world public shape. The
old FieldInstanceV/W fixture chain is deliberately outside this import path. -/
noncomputable section
open Classical
namespace PTOP.ComposeCheckZero.FixtureEnv
open ProtocolRecords EarlyRows LateRowsPivot LinkModelPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P ComposeArithmetic24P
open ComposeFinal52P ComposeFinal53 ComposeFinalV ComposeStopV
open FieldInstance54 FieldInstanceVb
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def ch0 : SemanticChallenges22 QM31 := ⟨0,0,0,fun _ => 0,0⟩
def emb : QM31 →+* WideE := algebraMap QM31 WideE
def qp : Nat → QM31 × QM31 := fun _ => (1,0)
def encoder : PVSim.Causal.Encoder480 := fun _ _ _ _ => ⟨List.replicate 480 0,by simp⟩
def data : PVSim.Causal.AttemptData :=
  ⟨0,[],(fun _ => 0,fun _ => (fun _ => 0,fun _ => 0)),encoder,fun _ => true,[]⟩
def publicInput : AspisRR.Public :=
  (⟨[0,0,0,0],by decide,0⟩ : AspisR1.UnifiedSampler.Public AspisR1.SelectedTranscriptParams.L)
def history : AspisRR.History := ⟨fun _ => none,[],[]⟩
theorem public_guard : PVSim.Causal.sourcePublicCheck publicInput = true := by decide

def decodeG (x : List QM31) : LinkModel.TraceRows := fun i => decide (x.getD i.val 0 = 1)

theorem decodeG_point (r : LinkModel.TraceRows) : decodeG (MaskValidity2.point r) = r := by
  funext i
  have he := congrFun (TraceReadGeometryP.point_coordinates (F := QM31) r) i
  change decide ((MaskValidity2.point r : List QM31).getD i.val 0 = 1) = r i
  rw [he]
  cases hr : r i <;> simp [R0P.Sumcheck.ofBool,hr]

def shift (j : Fin 2) (x : List QM31) : List QM31 :=
  MaskValidity2.point (TraceModelP.physicalRow
    (TraceReadsP.shifted (R0P.rowOf (decodeG x)) ⟨j.val+1,by omega⟩))

def pub (pivot : Fin 10 → Bool) : SpecAttempt.Public QM31 WideE (SemanticChallenges22 QM31) 10 64 22 where
  order := (TracePhysFixtureP.pub pivot).order
  first := fun _ => 0
  inactive := (TracePhysFixtureP.pub pivot).inactive
  alpha := fun _ => 0
  shift := shift
  zx := fun _ => 0
  zy := fun _ => 0
  embedding := emb
  gamma := 0
  kappa := 0
  alpha0 := 0
  alpha1 := 0
  node := fun _ => 0
  queries := fun _ => 0
  cx := fun _ => 0
  cy := fun _ => 0
  lx := fun _ => 0
  ly := fun _ => 0
  nodes := fun i => i.val
  w := fun _ _ => 0
  challenge := ch0
  eta := 0

theorem all_inactive (pivot : Fin 10 → Bool) :
    allInactive pivot (pub pivot) = allInactive pivot (TracePhysFixtureP.pub pivot) := rfl

theorem selected_shape (pivot : Fin 10 → Bool)
    (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) : TraceReadsP.SelectedShape pivot (pub pivot) := by
  refine ⟨⟨?_⟩,?_⟩
  · rw [all_inactive]
    exact (TracePhysFixtureP.selected_shape pivot hpi).toPublicShape.lastInactive
  · intro b p
    fin_cases p
    · rfl
    · change shift 0 (MaskValidity2.point (TraceModelP.physicalRow b)) = _
      simp only [shift,decodeG_point,TraceReadGeometryP.row_physical]
      rfl
    · change shift 1 (MaskValidity2.point (TraceModelP.physicalRow b)) = _
      simp only [shift,decodeG_point,TraceReadGeometryP.row_physical]
      rfl

theorem terminal_shape (pivot : Fin 10 → Bool)
    (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) : TraceReadsP.TerminalShape pivot (pub pivot) :=
  ⟨selected_shape pivot hpi,fun b hb => (TracePhysFixtureP.terminal_shape pivot hpi).inactiveCopy b
    (by rwa [all_inactive] at hb)⟩

theorem pivot_excluded (pivot : Fin 10 → Bool) : pivot ∉ (pub pivot).inactive :=
  TracePhysFixtureP.zero_excluded pivot

theorem family (pivot : Fin 10 → Bool) :
    FamilyInactiveFacts pivot (pub pivot).inactive (insert pivot (pub pivot).inactive) :=
  ⟨pivot_excluded pivot,rfl⟩

theorem code_card (pivot : Fin 10 → Bool)
    (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :
    (insert pivot (pub pivot).inactive).card = 810 := by
  rw [Finset.card_insert_of_notMem (pivot_excluded pivot)]
  have hc := TracePhysFixtureP.inactive_card pivot hpi
  change (TracePhysFixtureP.pub pivot).inactive.card+1=810
  omega

def domain : Nat → QM31 × QM31 := fun m =>
  fibrePoint24 (qp (m/4)).1 (qp (m/4)).2 ⟨m%4,Nat.mod_lt _ (by decide)⟩

theorem coefficient_single_mem {r : Nat}
    (order : _root_.Equiv (Fin r) (Fin 10 → Bool)) (j i : Fin r) :
    coefficient (F := QM31) order (Pi.single (order j) 1) i ∈ baseF := by
  change (Pi.single (order j) (1 : QM31) : (Fin 10 → Bool) → QM31) (order i) ∈ baseF
  rw [Pi.single_apply]
  split_ifs
  · exact baseF.one_mem
  · exact baseF.zero_mem

theorem fibreL_circle {F : Type} [Field F] {r : Nat} (x y : F) (q : Vec F (4*r)) (s : Fin 4) :
    fibreL x y q s = ProtocolRecords.circleFibre q x y s := rfl

theorem geometry (pivot : Fin 10 → Bool) : GeoPoint52 (pub pivot) baseF qp := by
  intro n hn s j
  rw [fibreL_circle]
  exact FieldInstance54e.circleFibre_mem baseF
    (coefficient (pub pivot).order (Pi.single ((pub pivot).order j) (1 : QM31)))
    (fun i => coefficient_single_mem (pub pivot).order j i) 1 0 baseF.one_mem baseF.zero_mem s

theorem chart : ChartPoint52 domain qp := by
  intro n hn k
  have hmod : (4*n+k.val)%4 = k.val := by omega
  have h : (⟨(4*n+k.val)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = k := Fin.ext hmod
  simp only [domain,qp]
  rw [h]

#print axioms terminal_shape
#print axioms family
#print axioms code_card
#print axioms geometry
#print axioms chart
end PTOP.ComposeCheckZero.FixtureEnv
end
