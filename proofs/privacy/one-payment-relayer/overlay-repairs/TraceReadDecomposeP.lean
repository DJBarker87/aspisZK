import TraceReadsP
/- Pass 36 pivot port of lean/TraceReadDecompose.lean (sha256 63bf5037c068a95b): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Test the requested decomposition against the assembled plain-field wrapper.
The registry is kept symbolic: a rational chi above the four actual accumulated
values makes its helper coefficient nonzero. No table or trace is enumerated. -/
noncomputable section
namespace PTOP.TraceReadDecomposeP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F]

/-- Exactly the intermediate row of R0P/Copy.lean:128-136, using its existing
endpoint and link-weight functions. No replacement copy equation. -/
def accumulated (o : Fin 16 → F) (s : R0P.CopySelectors F) (lam : F)
    (appendIndex : ℕ) (v : R0P.Variant) : R0P.CopyRowExtension F :=
  R0P.copyLinks.foldl (fun row link =>
    let weight := R0P.copyLinkWeight link appendIndex v
    let producer := R0P.copyAccumulateEndpoint row.producerValues row.producerWeights
      link.producer link.tag weight (R0P.copyPatternValuesLiteral o lam) s
    let consumer := R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights
      link.consumer link.tag weight (R0P.copyPatternValuesLiteral o lam) s
    ⟨producer.1,producer.2,consumer.1,consumer.2⟩)
    ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩

def coefficient (row : R0P.CopyRowExtension F) (chi : F) : F :=
  R0P.copyDenomProd row chi * R0P.copyDenomProd row chi

theorem copy_difference (o : Fin 16 → F) (s : R0P.CopySelectors F) (lam chi : F)
    (appendIndex : ℕ) (v : R0P.Variant) :
    (R0P.copyEvaluateWithSelectors o 1 s lam chi appendIndex v).1 -
      (R0P.copyEvaluateWithSelectors o 0 s lam chi appendIndex v).1 =
      R0P.copyActiveLiteral s * coefficient (accumulated o s lam appendIndex v) chi := by
  change R0P.copyActiveLiteral s * R0P.copyResidual (accumulated o s lam appendIndex v) 1 chi -
    R0P.copyActiveLiteral s * R0P.copyResidual (accumulated o s lam appendIndex v) 0 chi = _
  rw [← mul_sub]
  have he := copy_helper_difference (accumulated o s lam appendIndex v) chi 0 1
  simpa only [zero_add,mul_one,coefficient,mul_assoc] using
    congrArg (fun z => R0P.copyActiveLiteral s*z) he

theorem horner_difference (xs : List F) (h k : F) :
    xs.foldr (fun x acc => (1:F)*acc+x) h -
      xs.foldr (fun x acc => (1:F)*acc+x) k = h-k := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.foldr_cons,one_mul,add_sub_add_right_eq_sub] using ih

theorem composition_difference (a : Parameters F) (U : Fin 3 → Fin 17 → F)
    (x : List F) (ht : a.theta=1) :
    composition a U x 1-composition a U x 0 =
      R0P.copyActiveLiteral (selectors x) *
        coefficient (accumulated (openings U).z (selectors x) a.lambda
          a.pub.nextPairIndex a.pub.variant) a.chi := by
  unfold composition
  rw [ht,horner_difference]
  exact copy_difference _ _ _ _ _ _

theorem composition_same_openings (a : Parameters F) (U V : Fin 3 → Fin 17 → F)
    (x : List F) (h : F) (he : openings U=openings V) :
    composition a U x h=composition a V x h := by
  unfold composition
  rw [he]

def helperColumns (h : F) : Columns F 10 := fun l _ => if l=26 then h else 0

theorem trace_view_zero {E Ch : Type} [Field E] (c : Public F E Ch 10 64 22)
    (h : F) (x : List F) (p : Fin 3) (l : Fin 16) :
    MaskValidity2.view c.shift (helperColumns h) x p ⟨l.val,by omega⟩=0 := by
  change mle (helperColumns h (uLane ⟨l.val,by omega⟩)) _=0
  have hc : helperColumns h (uLane ⟨l.val,by omega⟩)=0 := by
    funext r
    have hn : (uLane ⟨l.val,by omega⟩ : Fin 29)≠26 := by
      have hu : (uLane ⟨l.val,by omega⟩ : Fin 29).val=l.val := by simp [uLane,l.isLt]
      intro he
      have hh := congrArg Fin.val he
      rw [hu] at hh
      have hl := l.isLt
      change l.val=26 at hh
      omega
    simp only [helperColumns,ite_eq_right hn,Pi.zero_apply]
  rw [hc]
  simp [mle]

theorem helper_view {E Ch : Type} [Field E] (c : Public F E Ch 10 64 22)
    (h : F) (r : TraceRows) :
    MaskValidity2.view c.shift (helperColumns h) (MaskValidity2.point r) 0 16=h := by
  change mle (helperColumns h 26) (MaskValidity2.point r)=h
  rw [MaskValidity2.mle_point]
  simp [helperColumns]

theorem helper_openings {E Ch : Type} [Field E] (c : Public F E Ch 10 64 22)
    (h : F) (x : List F) : openings (MaskValidity2.view c.shift (helperColumns h) x)=openings 0 := by
  unfold openings
  congr 1 <;> funext l
  all_goals exact trace_view_zero c h x _ l

def semanticPublic : R0P.Public ℚ where
  variant := .privateTransfer
  pool := List.replicate 32 0
  deploymentDomain := List.replicate 32 0
  destination := none
  fee_amount := 0
  fee_payout_token_account := fun _ => 0
  delivery_digest := fun _ => 0
  anchor_sequence := 0
  anchor := 0
  nullifier := 0
  assetId := 0
  recipient := none
  change := 0
  withdrawalAmount := none
  nextPairIndex := 0
  snapshotFrontier := 0
  nextRoot := 0
  nextFrontier := 0

def row : TraceRows := physicalRow 11

def actualRow : R0P.CopyRowExtension ℚ :=
  accumulated 0 (R0P.copySelectors (R0P.rowSel 11)) 0 0 .privateTransfer

def maximum : ℚ := max (max (actualRow.producerValues 0) (actualRow.producerValues 1))
  (max (actualRow.consumerValues 0) (actualRow.consumerValues 1))

def parameters : Parameters ℚ where
  pub := semanticPublic
  lambda := 0
  chi := maximum+1
  theta := 1
  mu := 0
  packingI := 0
  packingU := 0
  zeroCheck := R0P.Sumcheck.ofBool row

theorem coefficient_ne_zero : coefficient actualRow parameters.chi≠0 := by
  have h0 : actualRow.producerValues 0≤maximum := (le_max_left _ _).trans (le_max_left _ _)
  have h1 : actualRow.producerValues 1≤maximum := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : actualRow.consumerValues 0≤maximum := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : actualRow.consumerValues 1≤maximum := (le_max_right _ _).trans (le_max_right _ _)
  have hn (x : ℚ) (hx : x≤maximum) : parameters.chi-x≠0 := by
    change maximum+1-x≠0
    linarith
  have hd : R0P.copyDenomProd actualRow parameters.chi ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hn _ h0) (hn _ h1)) (mul_ne_zero (hn _ h2) (hn _ h3))
  exact mul_ne_zero hd hd

theorem active : R0P.copyActiveLiteral (selectors (MaskValidity2.point row : List ℚ))=1 := by
  rw [selectors,row,selector_point,R0P.copy_active_row]
  have hb : R0P.CopyActiveRow 11 := by change (6144:ℕ).testBit 11=true; decide
  exact ite_eq_left hb

theorem equality_weight : R0P.SemSource.eqValue parameters.zeroCheck
    (fun i => (MaskValidity2.point row : List ℚ).getD i.val 0)=1 := by
  rw [TraceReadGeometryP.point_coordinates]
  unfold R0P.SemSource.eqValue
  apply Finset.prod_eq_one
  intro i _
  change (1-R0P.Sumcheck.ofBool row i-R0P.Sumcheck.ofBool row i+
    R0P.Sumcheck.ofBool row i*R0P.Sumcheck.ofBool row i+
    R0P.Sumcheck.ofBool row i*R0P.Sumcheck.ofBool row i)=1
  cases hr : row i <;> norm_num [R0P.Sumcheck.ofBool,hr]

theorem terminal_difference {E Ch : Type} [Field E] (c : Public ℚ E Ch 10 64 22) :
    terminal parameters (MaskValidity2.view c.shift (helperColumns 1) (MaskValidity2.point row))
      (MaskValidity2.point row) () -
    terminal parameters (MaskValidity2.view c.shift (helperColumns 0) (MaskValidity2.point row))
      (MaskValidity2.point row) () = coefficient actualRow parameters.chi := by
  have hm : parameters.mu=0 := rfl
  simp only [terminal,helper_view,equality_weight,hm,zero_mul,add_zero,one_mul]
  rw [composition_same_openings _ _ 0 _ _ (helper_openings c 1 _),
    composition_same_openings _ _ 0 _ _ (helper_openings c 0 _)]
  rw [composition_difference _ _ _ rfl,active,one_mul]
  have hs : selectors (MaskValidity2.point row : List ℚ)=R0P.copySelectors (R0P.rowSel 11) := by
    rw [selectors,row,selector_point]
  rw [hs]
  rfl

/-- FULL assembled wrapper counterexample to the requested candidate decompose,
for EVERY c (including any admissible public shape). No draw is quantified here.
The row is11, unshifted helper lane26, with theta=1,mu=0 and chi above the four
actual copy-accumulation values. This is an interface obstruction, NOT S2. -/
theorem decompose_false {E Ch : Type} [Field E] (c : Public ℚ E Ch 10 64 22) :
    ¬ DecomposePending c parameters := by
  intro hd
  have h1 := hd (helperColumns 1) row
  have h0 := hd (helperColumns 0) row
  have hc : core parameters row (MaskValidity2.view c.shift (helperColumns 1) (MaskValidity2.point row)) =
      core parameters row (MaskValidity2.view c.shift (helperColumns 0) (MaskValidity2.point row)) := by
    apply core_reads
    intro p l _
    rw [trace_view_zero,trace_view_zero]
  have hw : weight parameters row=0 := by simp [weight,parameters]
  rw [hw,zero_mul,add_zero] at h1 h0
  have ht : terminal parameters (MaskValidity2.view c.shift (helperColumns 1) (MaskValidity2.point row))
      (MaskValidity2.point row) () -
    terminal parameters (MaskValidity2.view c.shift (helperColumns 0) (MaskValidity2.point row))
      (MaskValidity2.point row) ()=0 := by rw [h1,h0,hc,sub_self]
  rw [terminal_difference] at ht
  exact coefficient_ne_zero ht

#print axioms copy_difference
#print axioms horner_difference
#print axioms composition_difference
#print axioms composition_same_openings
#print axioms trace_view_zero
#print axioms helper_view
#print axioms helper_openings
#print axioms coefficient_ne_zero
#print axioms active
#print axioms equality_weight
#print axioms terminal_difference
#print axioms decompose_false
end PTOP.TraceReadDecomposeP
