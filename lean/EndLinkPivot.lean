import TypedSpecPivotSpecial
import TypedGuardBridgePivot
import EndLink

/-! Pivot restatement of the dependent-row sites of `EndLink`.

Two sites of `EndLink` hard-coded the all-false vector as the dependent row:
* `homogeneousGeometry` (EndLink:107), whose first conjunct is `(fun _ => false) ∉ c.inactive`;
* `LinkData.independentRows` (EndLink:538), the equivalence of `Fin 1023` with the Boolean rows
  other than all-false.
Everything that reads `balanceColumns`, `sE`, `sL`, `VPT` or `geo` inherits the convention, so the
pivot-dependent part of the file is restated over an explicit `pivot : Fin n → Bool`:
`linearSourceShape`, `homogeneousGeometry`, `typed_homogeneous_complete_direct`,
`typed_homogeneous_complete`, `typed_design_to_endGuard_complete`, `LinkDataAt` (with
`independentRows : Fin 1023 ≃ {r // r ≠ pivot}`), `SourceDictionary`, `RecordIdentifications`,
`EquationIdentifications`, `HonestProducerIdentities`, `S1`..`S6`, `end_guard_from_design`.
Pivot-free parts (`design_to_endGuard_complete`, `linear_early_complete`, `Source`, `Physical`,
`Semantic`, `GuardMatrices`, the guard predicates, `S7`, the toy) are used from `EndLink`
unchanged.  The guard predicate `row0Inactive` reads PHYSICAL row 0 of the code's chart and is
consistent with row 0 being an ordinary inactive row, so it is not a site of the finding.
The existing statements are the all-false instance (section SpecialCase).
No lemma depends on `pivot = all-false`.  Source helper statements only. -/
noncomputable section
namespace PTOP.EndLinkPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot
open PTOP.SpecAttempt (Public)
open PTOP.EndLink (Source Physical Semantic GuardMatrices physicalH1 G4a G4b G4c G4d G4e Guard4Pass)
open Module
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

section LinearCompleteness
variable {F E A Ch : Type*} [Field F] [Field E] [AddCommGroup A]
  {n m nq : ℕ} (pivot : Fin n → Bool) (c : Public F E Ch n m nq) (base : Subfield F)
  (aSource : A →+ Columns F n)

/-- Exactness only for the linear own-column oracle on the actual balanced
source. This is weaker than terminalDegree: there is no terminal or validity. -/
def linearSourceShape : Prop := ∀ a,
  WireShape (canonicalEncode c.nodes) n c.alpha
    (linearOracle c.w (extraCoefficients c.order c.first)
      (aColumns (balanceColumnsAt pivot c.inactive (aSource a))))

/-- A degree premise need concern only the actual linear source oracles;
terminalDegree on all columns is unnecessary. -/
theorem linearSourceShape_of_degree
    (nodesInjective : Function.Injective c.nodes)
    (degree : ∀ a, Degree27 n c.alpha
      (linearOracle c.w (extraCoefficients c.order c.first)
        (aColumns (balanceColumnsAt pivot c.inactive (aSource a))))) :
    linearSourceShape pivot c aSource := by
  intro a
  exact canonical_shape c.nodes nodesInjective n c.alpha _ (degree a)

/-- Public geometry actually consumed by homogeneous completeness. Node
injectivity is absent once wire exactness is supplied; 4≠0 follows from 2≠0. -/
def homogeneousGeometry : Prop :=
  pivot ∉ c.inactive ∧
  (∀ i s, c.node (4*(c.queries i/4)+s.val) =
    (![c.lx i,-c.lx i,-c.ly i,c.ly i] : Vec E 4) s) ∧
  (∀ i, cheb (c.embedding (c.cx i)) = c.node (c.queries i)) ∧
  (∀ i, c.lx i*c.lx i+c.ly i*c.ly i=1) ∧
  (∀ i, c.embedding (c.cx i) ≠ 0) ∧ (∀ i, c.embedding (c.cy i) ≠ 0) ∧
  (∀ i, c.lx i ≠ 0) ∧ (∀ i, c.ly i ≠ 0) ∧
  (∀ i, cheb (c.lx i) ≠ 0) ∧ (2:E) ≠ 0

theorem homogeneousGeometry_of_geo (h : geo pivot c) : homogeneousGeometry pivot c := by
  rcases h with ⟨hz,hg,hn,hl,hcx,hcy,hlx,hly,hlz,h2,h4,hi⟩
  exact ⟨hz,hg,hn,hl,hcx,hcy,hlx,hly,hlz,h2⟩

/-- The homogeneous statement uses only source typing, linear wire exactness,
balancing and fold geometry, and base preservation of original openings. -/
theorem typed_homogeneous_complete_direct
    (aTyped : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (shape : linearSourceShape pivot c aSource)
    (geometry : homogeneousGeometry pivot c) (geometryBase : geoBase base c) :
    ∀ a, sE pivot aSource c a = 0 → VPT pivot base c (0, sL pivot aSource c a) = 0 := by
  intro a ha
  let C := aColumns (balanceColumnsAt pivot c.inactive (aSource a))
  let v := columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
    c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
    c.nodes c.w C
  have hv : sL pivot aSource c a = v := by
    unfold sL fullL
    rfl
  have hc : chartP v = sE pivot aSource c a := by
    unfold v columnRecord sE fullE
    rfl
  have hfull : v = fullRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
      c.nodes c.w (fun _ _ (_ : Ch) => 0) c.challenge c.eta C := by
    unfold v columnRecord fullRecord ownRecordFun honest oracle
    simp only [mul_zero, add_zero]
    rfl
  have he : earlyV c.alpha c.w v.1 = 0 := by
    unfold v columnRecord
    exact PTOP.EndLink.linear_early_complete c C (shape a)
  have hu : extractU v = 0 := own_u_zero c.order c.first pivot c.inactive c.alpha c.shift
    c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries
    c.cx c.cy c.nodes c.w (balanceColumnsAt pivot c.inactive (aSource a))
  rcases geometry with ⟨hz,hg,hn,hl,hcx,hcy,hlx,hly,hlz,h2⟩
  have h4 : (4:E) ≠ 0 := by
    have h : (4:E) = (2:E)*2 := by ring
    rw [h]
    exact mul_ne_zero h2 h2
  have hb : C = balanceColumnsAt pivot c.inactive (aColumns (aSource a)) :=
    (balance_a pivot c.inactive (aSource a)).symm
  have hin : inactiveP v = 0 := by
    unfold v columnRecord lateMap inactiveP
    change columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C = 0
    rw [hb]
    exact row28_lift pivot c.inactive hz c.embedding c.gamma _
  have hr : repeatV c.cx c.cy v = 0 := by
    rw [hfull]
    exact repeat_record c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
      c.nodes c.w (fun _ _ _ => 0) c.challenge c.eta C
  have hf : foldResidual c.embedding c.gamma (weights pivot c)
      c.alpha0 c.alpha1 c.kappa c.queries c.cx c.cy c.lx c.ly v = 0 := by
    have h := fold_complete (batchedLift c.order c.embedding c.gamma C)
      (fun i j => c.embedding (rawVector c.order
        (functionals c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy i) j))
      c.kappa c.alpha0 c.alpha1
      (preparedParts c.embedding c.gamma (row25 _ c.shift (List.ofFn c.alpha) C)
        (endpoints c.order c.zx c.zy C)
        (columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C))
      (seven_prepared c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
        c.embedding c.gamma C)
      c.node c.queries (fun i => c.embedding (c.cx i))
      (fun i => c.embedding (c.cy i)) c.lx c.ly hg hn hl hcx hcy hlx hly hlz h2 h4
    rw [← specified_slots c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
      c.nodes c.w (fun _ _ _ => 0) c.challenge c.eta C] at h
    rw [hfull]
    exact h
  have ht : typingA (E:=E) (m:=m) (nq:=nq) base v = 0 := by
    rw [hfull]
    have hCt : C ∈ typedColumns base := by
      rw [hb]
      exact balance_typed pivot base _ _ (aTyped a)
    exact originals_typed pivot base (fun _ _ _ => 0) c geometryBase C hCt
  rw [hv]
  apply Prod.ext
  · change (0 - chartP v, ((earlyV c.alpha c.w v.1,
        (extractU v, (inactiveP v, repeatV c.cx c.cy v))),
        foldResidual c.embedding c.gamma (weights pivot c)
          c.alpha0 c.alpha1 c.kappa c.queries c.cx c.cy c.lx c.ly v)) = 0
    rw [hc, ha, he, hu, hin, hr, hf, sub_self]
    rfl
  · exact ht

end LinearCompleteness

section TypedCompleteTransport
variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
  (pivot : Fin n → Bool) (c : Public F E Ch n m nq) (base : Subfield F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (aTyped : ∀ a, aSource a ∈ typedColumns base)
  (degree : terminalDegree terminal c) (T : Columns F n)
  (hT : T ∈ typedColumns base) (valid : boundaryValid pivot aSource bSource terminal c T)
  (geometry : geo pivot c) (geometryBase : geoBase base c)

include bTyped aTyped degree hT valid geometry geometryBase

/-- Cancel the common affine offset at a and zero; no zero-terminal premise. -/
theorem typed_homogeneous_complete :
    ∀ a, sE pivot aSource c a = 0 → VPT pivot base c (0, sL pivot aSource c a) = 0 := by
  intro a ha
  have h := typed_complete pivot base aSource bSource terminal c bTyped aTyped degree T hT
    valid geometry geometryBase a (0 : B)
  have h0 := typed_complete pivot base aSource bSource terminal c bTyped aTyped degree T hT
    valid geometry geometryBase (0 : A) (0 : B)
  change VPT pivot base c (((sE pivot aSource c).prod (sL pivot aSource c)) a +
    sN pivot bSource terminal c T 0) = _ at h
  change VPT pivot base c (((sE pivot aSource c).prod (sL pivot aSource c)) 0 +
    sN pivot bSource terminal c T 0) = _ at h0
  rw [map_zero, zero_add] at h0
  rw [map_add, h0] at h
  have hz : VPT pivot base c (((sE pivot aSource c).prod (sL pivot aSource c)) a) = 0 :=
    add_right_cancel (h.trans (zero_add _).symm)
  simpa only [AddMonoidHom.prod_apply, ha] using hz

theorem typed_design_to_endGuard_complete
    {Z D Y R S : Type*} [AddCommGroup Z] [AddCommGroup D]
    [AddCommGroup Y] [AddCommGroup R] [AddCommGroup S]
    (sourceCoordinates : A ≃+ Z) (earlyCoordinates : Chart F n ≃+ D)
    (slotCoordinates : Full F E n m nq →+ Y)
    (equationCoordinates : PTOP.TypedGuardBridgePivot.TypedResidual base E n nq →+ R × S)
    (Ed : Z →+ D) (Ld : Z →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (slotSectionInjective : Set.InjOn slotCoordinates {x | VPT pivot base c (0,x) = 0})
    (EarlyDictionary : Ed.comp sourceCoordinates.toAddMonoidHom =
      earlyCoordinates.toAddMonoidHom.comp (sE pivot aSource c))
    (RecordDictionary : Ld.comp sourceCoordinates.toAddMonoidHom =
      slotCoordinates.comp (sL pivot aSource c))
    (EquationDictionary : (Vd.prod O).comp slotCoordinates =
      equationCoordinates.comp ((VPT pivot base c).comp (laterIn (H:=Chart F n))))
    (designCoverage : Ed.ker.map Ld = Vd.ker ⊓ O.ker) :
    endGuard (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c) := by
  exact PTOP.EndLink.design_to_endGuard_complete sourceCoordinates earlyCoordinates slotCoordinates
    equationCoordinates (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c)
    slotSectionInjective Ed Ld Vd O EarlyDictionary RecordDictionary EquationDictionary
    (typed_homogeneous_complete pivot c base aSource bSource terminal bTyped aTyped degree T hT
      valid geometry geometryBase) designCoverage
end TypedCompleteTransport

section Guards
variable {f K E : Type*} [Field f] [Field K] [Field E]

/-- C4:125--129 with the excluded dependent physical row `pivotRow` (instance: 1023 under the
code's encoding, `rowVec 1023 = allTrue`) in place of the hard-coded row 0: all 94 scheduled
source rows must be inactive and different from the pivot row. -/
def G4aAt (pivotRow : Fin 1024) (g : GuardMatrices f K E) : Prop :=
  (∀ j, g.paddingRows j ≠ pivotRow ∧ g.inactive (g.paddingRows j) = true) ∧
  (PTOP.EndLink.searchColumns (List.ofFn g.padding)).rank = 94

/-- `PTOP.EndLink.Guard4Pass` with `G4a` replaced by `G4aAt pivotRow`.  `row0Inactive` is the code's
check that physical row 0 is active-free (row 0 is an ordinary inactive row) and is unchanged. -/
def Guard4PassAt (pivotRow : Fin 1024) (g : GuardMatrices f K E) : Prop :=
  PTOP.EndLink.row0Inactive g ∧ G4aAt pivotRow g ∧ G4b g ∧ G4c g ∧ G4d g ∧ G4e g

/-- The existing `G4a` is the instance `pivotRow = 0`. -/
theorem G4aAt_zero (g : GuardMatrices f K E) : G4aAt 0 g ↔ G4a g := Iff.rfl

theorem Guard4PassAt_zero (g : GuardMatrices f K E) : Guard4PassAt 0 g ↔ Guard4Pass g := Iff.rfl
end Guards

section Link
variable {f K E A Ch R : Type*} [Field f] [Field K] [Field E]
  [AddCommGroup A] [Algebra f K] [FiniteDimensional f K]
  [Algebra K E] [FiniteDimensional K E]
  [AddCommGroup R] [Module f R]

/-- Data at one reached public tape c, including ONE fixed future certificate
challenge completion. A different completion is a different datum. No uniform
state/challenge claim or hidden witness dependent coefficient is assumed. -/
structure LinkDataAt (pivot : Fin 10 → Bool) (base : Subfield K) (c : Public K E Ch 10 64 22)
    (aSource : A →+ Columns K 10) where
  baseCoordinates : f ≃+* base
  independentRows : Fin 1023 ≃ {r : Fin 10 → Bool // r ≠ pivot}
  sourceCoordinates : A ≃+ Source f K
  balancedCells : Source f K →+ Columns K 10
  earlyCoordinates : Chart K 10 ≃+ Semantic f
  slotCoordinates : Full K E 10 64 22 →+ Physical f
  physicalSlots : Full K E 10 64 22 →+ Physical f
  wideCoordinates : E ≃+ (Fin 8 → f)
  finalCoefficients : Physical f →+ (Fin 64 → E)
  certificateSlots : Physical f →+ (Fin 96 → f)
  certificateGraph : (Fin 64 → E) →+ (Fin 96 → f)
  equationCoordinates : PTOP.TypedGuardBridgePivot.TypedResidual base E 10 22 →+ R × (Fin 376 → f)
  Ed : Source f K →ₗ[f] Semantic f
  Ld : Source f K →ₗ[f] Physical f
  Vd : Physical f →ₗ[f] R
  O : Physical f →ₗ[f] (Fin 376 → f)
  T : Physical f →ₗ[f] (Fin 4 → f)
  D0 : Submodule f (Physical f)
  PQ : (Fin 1023 → E) →ₗ[E] (Fin 261 → E)
  guards : GuardMatrices f K E
  /-- Residual map for each honest identity below, not an acceptance bit. -/
  producer : Source f K →+ Physical f
  inactiveResidual : Physical f →+ E
  firstFoldResidual : Fin 22 → Physical f →+ E
  secondFoldResidual : Fin 22 → Physical f →+ E
  round0Residual : Physical f →+ E
  round1Residual : Physical f →+ E
  finalResidual : Physical f →+ E
  terminalResidual : Physical f →+ K
  earlyTerminal : Semantic f →+ K

variable {pivot : Fin 10 → Bool} {base : Subfield K} {c : Public K E Ch 10 64 22}
  {aSource : A →+ Columns K 10} (d : LinkDataAt (f:=f) (R:=R) pivot base c aSource)

/-- Concrete coordinate identifications only; no rank/image/kernel fields. -/
structure SourceDictionary : Prop where
  /-- HS:154--180,453--483; Z9:1247--1267,1344--1358; EarlyRows:16--38,
  LateRows:25--48. balancedCells decodes the ten base M and two K G/D columns. -/
  sourceCells : aSource = d.balancedCells.comp d.sourceCoordinates.toAddMonoidHom
  /-- HS:154--180; TypedSpec:17--22: f is the stated base subfield of K. -/
  baseEmbedding : base.subtype.comp d.baseCoordinates.toRingHom = algebraMap f K
  /-- HS:177--179,471--476; EarlyRows:32--37: ten independent base M cells. -/
  mCells : ∀ a j r, aSource a (mLane j) (d.independentRows r).val =
    algebraMap f K ((d.sourceCoordinates a).1 j r)
  /-- HS:180--183,453--483; EarlyRows:32--37: G27,D28 are independent K cells. -/
  gdCells : ∀ a (j : Fin 2) r,
    aSource a (if j.val = 0 then 27 else 28) (d.independentRows r).val =
      (d.sourceCoordinates a).2 j r
  /-- P:305--320; LateRows:25--48: the dependent row is fixed by inactive balance. -/
  balanced : ∀ a, balanceColumnsAt pivot c.inactive (aSource a) = aSource a
  /-- HS:471--476; EarlyRows:32--38: a-source has no trace or H1 coordinates. -/
  otherLanes : ∀ a l, ¬ aLane l → aSource a l = 0
  /-- P:443--465; LateRows:359--374,750: honest additive producer is Ld. -/
  producerRecord : d.producer = d.Ld.toAddMonoidHom

/-- These retain the hypothesis names of typed_design_to_endGuard exactly. -/
structure RecordIdentifications : Prop where
  /-- C3:1369--1388,1408--1466; EarlyRows:176--210; SpecAttempt:44.
  The 1084 semantic rows change coordinates to the free early chart. -/
  EarlyDictionary : d.Ed.toAddMonoidHom.comp d.sourceCoordinates.toAddMonoidHom =
    d.earlyCoordinates.toAddMonoidHom.comp (sE pivot aSource c)
  /-- HS:453--483; P:443--465; LateRows:359--374,402--414,475--480.
  Only source-produced records are identified here, not arbitrary states. -/
  RecordDictionary : d.Ld.toAddMonoidHom.comp d.sourceCoordinates.toAddMonoidHom =
    d.slotCoordinates.comp (sL pivot aSource c)
  /-- DESIGN:40--60,266--279; LateRows:335--366,397--414. physicalSlots must
  omit early/trace-own coordinates only on their zero-residual section. The
  forward equation encoding below must kill the omitted early residuals. -/
  physicalSection : d.slotCoordinates = d.physicalSlots
  /-- DESIGN:40--60; LateRows:335--341,397--400,576--579. The literal physical
  projection omits the entire early component. No global reverse recovery
  from the physical slots is assumed. -/
  omitEarly : d.physicalSlots.comp (AddMonoidHom.inl (Early K 10) (Late K E 64 22)) = 0
  /-- DESIGN:42--49; LateRows:402--414,550--552: precisely the retained H1 slots. -/
  h1Selector : d.O = physicalH1
  /-- P:463--464; one_tx.rs:3164--3200; LateRows:338--340: 64 final E coefficients. -/
  finalSlots : ∀ y i h, d.wideCoordinates (d.finalCoefficients y i) h =
    y ⟨432+8*i.val+h.val, by omega⟩
  /-- one_tx.rs:3202--3241; DESIGN:40--60: final 96 base limbs of the physical record. -/
  certificateSlots : ∀ y i, d.certificateSlots y i = y ⟨3584+i.val, by omega⟩
  /-- one_tx.rs:3164--3241; LateRows:338--340 (final, no certificate in Full).
  Challenges are held fixed in d.certificateGraph, including lambda. -/
  certificate : d.certificateSlots.comp d.Ld.toAddMonoidHom =
    d.certificateGraph.comp (d.finalCoefficients.comp d.Ld.toAddMonoidHom)

/-- Family-by-family projections of the full typed residual are named here.
chart; ten boundaries; terminal; zero-u; inactive; repeats; folds; typing.
These are the actual specification maps, not arbitrary replacement equations. -/
def specFamilies : Full K E 10 64 22 →+ PTOP.TypedGuardBridgePivot.TypedResidual base E 10 22 :=
  (VPT pivot base c).comp (laterIn (H:=Chart K 10))

/-- Forward equation encoding; omitted residuals may be killed by this encoding. -/
structure EquationIdentifications : Prop where
  /-- P:82--104,443--465; WT:223--236; C4:225--243; EarlyRows:223--226;
  LateRows:515--579; EndRecord:263--271; TypedSpec:111--124.
  chart/boundaries are section conditions; terminal=T; zero-u=J/O;
  inactive/repeats/folds=V0; typing=physical base M openings. -/
  EquationDictionary : (d.Vd.toAddMonoidHom.prod d.O.toAddMonoidHom).comp d.slotCoordinates =
    d.equationCoordinates.comp (specFamilies (pivot:=pivot) (base:=base) (c:=c))

structure HonestProducerIdentities : Prop where
  /-- P:304--321,449,552--558; state_only_hiding.rs:316--329,1195--1204:
  balanced columns give the zero inactive aggregate. Lean LateRows:515--518. -/
  inactive : d.inactiveResidual.comp d.producer = 0
  /-- P:92--104,453--454; original four values fold to the reached q1 value,
  separately for each of 22 slots. Lean EndRecord:270--271, FoldCoset:156--191. -/
  firstFold : ∀ q, (d.firstFoldResidual q).comp d.producer = 0
  /-- P:92--104,460--465; four q1 values fold to final evaluation at each query.
  Lean EndRecord:270--271, FoldCoset:156--191. -/
  secondFold : ∀ q, (d.secondFoldResidual q).comp d.producer = 0
  /-- P:82--88,452; WT:223--236. c0[0]+c0[4]=initial_dot/4.
  Lean EndRecord:266. -/
  round0 : d.round0Residual.comp d.producer = 0
  /-- P:82--104,453,460. c1[0]+c1[4]=c0(alpha0)/4. Lean EndRecord:267. -/
  round1 : d.round1Residual.comp d.producer = 0
  /-- P:92--104,462--463. final_dot=c1(alpha1). Lean EndRecord:268--269. -/
  finalRound : d.finalResidual.comp d.producer = 0
  /-- host_sumcheck.rs:99--118; host_semantic.rs:354--356,378--384;
  pair_forest_semantic_terminal.rs:1243--1334,2250--2270. At zero early chart,
  sum w_l(alpha)*claim0_l+D-extra equals the last early evaluation.
  Only after Ed z=0 does it vanish. Lean EarlyRows:223--226. -/
  terminal : d.terminalResidual.comp d.producer =
    d.earlyTerminal.comp d.Ed.toAddMonoidHom

/-- S1: 48 independent rows (inactive,44 query,3 round). Honest identities plus
coefficient-one fold and invertible circle-coordinate identifications; pure LA. -/
def S1 : Prop := finrank E d.PQ.range ≤ 213
/-- S2: interpolation/kernel construction. OPEN GAP: G4e can skip chart family1;
the design needs a partial-rank lemma forcing family1 to be visited.
No counterexample to the source-associated implication is claimed. -/
def S2 : Prop := G4e d.guards → S1 d → finrank E d.PQ.range = 213
/-- S3: base own outputs1120 plus aggregate213*8; compensation is K-linear. -/
def S3 (pivotRow : Fin 1024) : Prop := G4aAt pivotRow d.guards → G4b d.guards → G4c d.guards →
  finrank E d.PQ.range = 213 → finrank f d.Ld.range = 2824
/-- S4: semantic columns are compensated physical directions in ker Ld. -/
def S4 : Prop := G4d d.guards → 1080 ≤ finrank f (d.Ld.ker.map d.Ed)
/-- S5: mask polynomial boundary induction, 2 invertible, fixes trace/H1;
all coefficient/source dictionaries are still needed to establish this. -/
def S5 : Prop := d.Ed.ker.map d.Ld ≤ d.Vd.ker ⊓ d.O.ker
/-- S6: own2248+shared119*8, terminal D-extra pivot, padding O(W) onto. -/
def S6 : Prop := finrank f d.D0 ≤ 3200 ∧ finrank f (d.D0.map d.T) = 4 ∧
  d.Vd.ker = d.D0 ⊓ d.T.ker ∧ finrank f (d.Vd.ker.map d.O) = 376

/-- Conditional skeleton: the generic premise set has a compiled toy instance.
The concrete source-attached premise set is still an obligation.
All unproved steps are visible. Tower/source/honest hypotheses are intentionally
retained even when only their downstream dimension consequences are used. -/
theorem end_guard_from_design
    (SourceDictionary : SourceDictionary d)
    (record : RecordIdentifications d) (equations : EquationIdentifications d)
    {B : Type*} [AddCommGroup B] (bSource : B →+ Columns K 10)
    (terminal : (Fin 3 → Fin 17 → K) → List K → Ch → K)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : terminalDegree terminal c) (T : Columns K 10)
    (hT : T ∈ typedColumns base) (valid : boundaryValid pivot aSource bSource terminal c T)
    (geometry : geo pivot c) (geometryBase : geoBase base c)
    (slotSectionInjective : Set.InjOn d.slotCoordinates {x | VPT pivot base c (0,x) = 0})
    (towerK : finrank f K = 4) (towerE : finrank K E = 2)
    (twoInvertible : (2 : K) ≠ 0)
    (pivotRow : Fin 1024)
    (honest : HonestProducerIdentities d) (guard4 : Guard4PassAt pivotRow d.guards)
    (rankEarly : finrank f d.Ed.range = 1084)
    (step1 : S1 d) (step2 : S2 d) (step3 : S3 d pivotRow)
    (step4 : S4 d) (step5 : S5 d) (step6 : S6 d) :
    endGuard (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c) := by
  have h3 := step3 guard4.2.1 guard4.2.2.1 guard4.2.2.2.1
    (step2 guard4.2.2.2.2.2 step1)
  have h4 := step4 guard4.2.2.2.2.1
  have coverage := (PTOP.EndLink.S7 d.Ed d.Ld d.Vd d.O d.T d.D0 rankEarly h3 h4 step5
    step6.1 step6.2.1 step6.2.2.1 step6.2.2.2).1
  have coverageAdd : d.Ed.toAddMonoidHom.ker.map d.Ld.toAddMonoidHom =
      d.Vd.toAddMonoidHom.ker ⊓ d.O.toAddMonoidHom.ker := by
    exact congrArg Submodule.toAddSubgroup coverage
  exact typed_design_to_endGuard_complete pivot c base aSource bSource terminal bTyped aTyped
    degree T hT valid geometry geometryBase
    d.sourceCoordinates d.earlyCoordinates d.slotCoordinates
    d.equationCoordinates d.Ed.toAddMonoidHom d.Ld.toAddMonoidHom
    d.Vd.toAddMonoidHom d.O.toAddMonoidHom slotSectionInjective
    record.EarlyDictionary record.RecordDictionary equations.EquationDictionary
    coverageAdd

end Link

section SpecialCase
variable {F E A B Ch : Type*} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
  (c : Public F E Ch n m nq) (base : Subfield F) (aSource : A →+ Columns F n)

theorem linearSourceShape_false :
    linearSourceShape (fun _ => false) c aSource ↔ PTOP.EndLink.linearSourceShape c aSource := by
  unfold linearSourceShape PTOP.EndLink.linearSourceShape
  rw [PTOP.LateRowsPivot.balanceColumnsAt_false]
  exact Iff.rfl

theorem homogeneousGeometry_false :
    homogeneousGeometry (fun _ => false) c ↔ PTOP.EndLink.homogeneousGeometry c := Iff.rfl

/-- The existing `PTOP.EndLink.typed_homogeneous_complete_direct`, from the pivot theorem. -/
theorem typed_homogeneous_complete_direct_of_pivot
    (aTyped : ∀ a, aColumns (aSource a) ∈ PTOP.TypedSpec.typedColumns base)
    (shape : PTOP.EndLink.linearSourceShape c aSource)
    (geometry : PTOP.EndLink.homogeneousGeometry c) (geometryBase : PTOP.TypedSpec.geoBase base c) :
    ∀ a, PTOP.SpecAttempt.sE aSource c a = 0 →
      PTOP.TypedSpec.VPT base c (0, PTOP.SpecAttempt.sL aSource c a) = 0 := by
  intro a ha
  have key := typed_homogeneous_complete_direct (fun _ => false) c base aSource aTyped
    ((linearSourceShape_false c aSource).mpr shape) geometry geometryBase a
    (by rw [PTOP.SpecAttemptPivot.sE_false]; exact ha)
  rwa [PTOP.SpecAttemptPivot.sL_false, PTOP.TypedSpecPivot.VPT_false] at key

end SpecialCase

#print axioms linearSourceShape_of_degree
#print axioms homogeneousGeometry_of_geo
#print axioms typed_homogeneous_complete_direct
#print axioms typed_homogeneous_complete
#print axioms typed_design_to_endGuard_complete
#print axioms end_guard_from_design
#print axioms linearSourceShape_false
#print axioms G4aAt_zero
#print axioms Guard4PassAt_zero
#print axioms homogeneousGeometry_false
#print axioms typed_homogeneous_complete_direct_of_pivot
end PTOP.EndLinkPivot
