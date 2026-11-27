import ComposeFinalV
import FieldInstance54c
import FieldInstance54e
import FieldInstanceVb

/-! Pass 37 (FieldInstanceV).  NEW file, suffix V.  compose_finalV instantiated at the literal fields
F = QM31, E = WideE of the pinned Rust (FieldInstance54a/b), base = the image of M31, in the PIVOT form: the pivot is a free
parameter (instantiated at the two pivots of the fixture, row 0 and the last row), the inactive-set premise is
FamilyInactiveFacts with Code = insert pivot g.inactive and Code.card = 810.  The public record is the pivot fixture
TracePhysFixtureP.pub transported to the fields (as FieldInstance54c did for the old fixture); the terminal is the zero
terminal, so this is a DEGENERATE instance: every premise discharged here is discharged at it. -/
noncomputable section
open Classical
namespace FieldInstanceV
open PTOP PTOP.ComposeFinal52P PTOP.ComposeFinalV PTOP.ComposeFinal53 PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic24P
open PTOP.EarlyRows PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.FoldCoset PTOP.TypedSpecPivot PTOP.SpecAttemptPivot PTOP.LinkModelPivot PTOP.ComposeStop45P
open PTOP.ComposeStopV FieldInstance54 FieldInstanceVb
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def ch0 : SemanticChallenges22 QM31 := ⟨0, 0, 0, fun _ => 0, 0⟩
def emb54 : QM31 →+* WideE := algebraMap QM31 WideE
def qp54 : ℕ → QM31 × QM31 := fun _ => (1, 0)
theorem hpre54 : (0 : Columns QM31 10) ∈ typedColumns baseF := (typedColumns baseF).zero_mem
def enc54 : PVSim.Causal.Encoder480 := fun _ _ _ _ => ⟨List.replicate 480 0, by simp⟩
def ad54 : PVSim.Causal.AttemptData :=
  ⟨0, [], (fun _ => 0, fun _ => (fun _ => 0, fun _ => 0)), enc54, fun _ => true, []⟩
def pub54 : AspisRR.Public :=
  (⟨[0, 0, 0, 0], by decide, 0⟩ : AspisR1.UnifiedSampler.Public AspisR1.SelectedTranscriptParams.L)
def hist54 : AspisRR.History := ⟨fun _ => none, [], []⟩
theorem guard54 : PVSim.Causal.sourcePublicCheck pub54 = true := by
  decide

section Generic
variable (pivot : Fin 10 → Bool) {F E Ch : Type} [Field F] [Field E]

def fixtureShiftGP (j : Fin 2) (x : List F) : List F :=
  MaskValidity2.point (TraceModelP.physicalRow (TraceReadsP.shifted (R0P.rowOf (decodeG x)) ⟨j.val + 1, by omega⟩))

/-- The pivot fixture record over arbitrary fields. -/
def pubGP (emb : F →+* E) (ch : Ch) : Public F E Ch 10 64 22 where
  order := (TracePhysFixtureP.pub pivot).order
  first := fun _ => 0
  inactive := (TracePhysFixtureP.pub pivot).inactive
  alpha := fun _ => 0
  shift := fixtureShiftGP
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
  challenge := ch
  eta := 0

variable (emb : F →+* E) (ch : Ch)

theorem allInactiveGP : allInactive pivot (pubGP pivot emb ch) = allInactive pivot (TracePhysFixtureP.pub pivot) := rfl

theorem selectedShapeGP (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :
    TraceReadsP.SelectedShape pivot (pubGP pivot emb ch) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [allInactiveGP]; exact (TracePhysFixtureP.selected_shape pivot hpi).lastInactive
  · intro b p
    fin_cases p
    · rfl
    · change fixtureShiftGP 0 (MaskValidity2.point (TraceModelP.physicalRow b)) = _
      simp only [fixtureShiftGP, decodeG_point, TraceReadGeometryP.row_physical]
      rfl
    · change fixtureShiftGP 1 (MaskValidity2.point (TraceModelP.physicalRow b)) = _
      simp only [fixtureShiftGP, decodeG_point, TraceReadGeometryP.row_physical]
      rfl

theorem terminalShapeGP (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :
    TraceReadsP.TerminalShape pivot (pubGP pivot emb ch) :=
  ⟨selectedShapeGP pivot emb ch hpi, fun b hb =>
    (TracePhysFixtureP.terminal_shape pivot hpi).inactiveCopy b (by rwa [allInactiveGP] at hb)⟩

theorem zeroExcludedGP : pivot ∉ (pubGP pivot emb ch).inactive := TracePhysFixtureP.zero_excluded pivot

theorem countShapeGP (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :
    TraceReadsP.CountShape (pubGP pivot emb ch) :=
  ⟨(TracePhysFixtureP.count_shape pivot hpi).inactiveCard⟩

theorem w26GP : ∀ x, (pubGP pivot emb ch).w 26 x = 0 := fun _ => rfl

theorem familyGP : FamilyInactiveFacts pivot (pubGP pivot emb ch).inactive (insert pivot (pubGP pivot emb ch).inactive) :=
  ⟨zeroExcludedGP pivot emb ch, rfl⟩

theorem codeCardGP (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :
    (insert pivot (pubGP pivot emb ch).inactive).card = 810 := by
  rw [Finset.card_insert_of_notMem (zeroExcludedGP pivot emb ch)]
  have := (TracePhysFixtureP.inactive_card pivot hpi)
  change (TracePhysFixtureP.pub pivot).inactive.card + 1 = 810
  omega

end Generic

#print axioms terminalShapeGP
#print axioms familyGP
#print axioms codeCardGP

def g54V (pivot : Fin 10 → Bool) : Public QM31 WideE (SemanticChallenges22 QM31) 10 64 22 := pubGP pivot emb54 ch0

/-- fibre points in the pivot composition. -/
def dom54V : ℕ → QM31 × QM31 := fun m =>
  fibrePoint24 (qp54 (m / 4)).1 (qp54 (m / 4)).2 ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩

theorem coefficient_single_memP {E : Type} [Field E] (S : Subfield E) {r : ℕ}
    (order : _root_.Equiv (Fin r) (Fin 10 → Bool)) (j : Fin r) (i : Fin r) :
    (coefficient (F := E) order (Pi.single (order j) (1 : E)) i) ∈ S := by
  change (Pi.single (order j) (1 : E) : (Fin 10 → Bool) → E) (order i) ∈ S
  rw [Pi.single_apply]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem fibreLP_eq {r : ℕ} (x y : QM31) (q : Vec QM31 (4 * r)) (s : Fin 4) :
    fibreL x y q s = circleFibre q x y s := rfl

theorem geo54V (pivot : Fin 10 → Bool) : GeoPoint52 (g54V pivot) baseF qp54 := by
  intro n hn s j
  rw [fibreLP_eq]
  exact FieldInstance54e.circleFibre_mem baseF
    (coefficient (g54V pivot).order (Pi.single ((g54V pivot).order j) (1 : QM31)))
    (fun i => coefficient_single_memP baseF (g54V pivot).order j i) (1 : QM31) 0 baseF.one_mem baseF.zero_mem s

theorem chart54V : ChartPoint52 dom54V qp54 := by
  intro n hn k
  have h2 : (4 * n + k.val) % 4 = k.val := by omega
  have h1 : (⟨(4 * n + k.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = k := Fin.ext h2
  simp only [dom54V, qp54]
  rw [h1]

/-- compose_finalV at QM31 / WideE, any pivot with `hpi`.  The remaining arguments are explicit choices; see FIELD notes. -/
def instV (pivot : Fin 10 → Bool) (hpi : pivot ∈ R0P.copyInactiveRows.image TraceModelP.physicalRow) :=
  compose_finalV pivot (F := QM31) (E := WideE) (g54V pivot) baseF words54 ext54 tower54 0 0 R0P.Variant.privateTransfer
    (fun _ _ _ => 0) (fun _ _ => true) (fun _ => true) (fun _ => ad54) pub54 hist54 dom54V qp54 (fun _ => (0, 0))
    (fun _ => true) (fun _ => true) (fun _ => true)
    (terminalShapeGP pivot emb54 ch0 hpi)
    (insert pivot (g54V pivot).inactive) (familyGP pivot emb54 ch0) (codeCardGP pivot emb54 ch0 hpi)
    ([] : PVSim.Prelude.Store) (fun _ _ => 0)
    (Pi := Unit) (fun _ => ())
    guard54 (w26GP pivot emb54 ch0) hpre54 (geo54V pivot) chart54V
    (fun c _ C => FieldInstance54e.terminalDegree_zero 10 _ _ (fun _ _ => rfl) _ _ _ _ C)
    (fun i _ _ a b => FieldInstance54e.cube_zero 10)
    1 (fun j => FieldInstance54e.mass_uniform_le_one _) (fun _ => True)

#print axioms instV

/-- The two pivots of the fixture: row 0 (the old convention) and the last row (the physical pivot of the 16 trace columns). -/
def instV_false := instV (TraceModelP.physicalRow 0) TraceLayoutFixtureP.zero_image
def instV_last := instV TraceModelP.lastRow TraceLayoutFixtureP.last_image

#print axioms instV_false
#print axioms instV_last

end FieldInstanceV
end
