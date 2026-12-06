import TraceCoverageP
import TraceReadDecomposeP
/- Pass 36 pivot port of lean/TraceLocal.lean (sha256 564ade095dd06809): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Local wrapper statements. No alternative noninterference structure and
no assertion about the value of an environment draw. -/
noncomputable section
namespace PTOP.TraceLocalP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F E Ch : Type} [Field F] [Field E] (c : Public F E Ch 10 64 22)

/-- Core on I; composition reads only trace openings and an explicit helper. -/
def coreI (a : Parameters F) (r : TraceRows) (U : Fin 3 → Fin 17 → F) : F :=
  R0P.SemSource.eqValue a.zeroCheck (fun i => (MaskValidity2.point r : List F).getD i.val 0) *
    composition a U (MaskValidity2.point r) 0

theorem copy_inactive (o : Fin 16 → F) (s : R0P.CopySelectors F) (helper lam chi : F)
    (index : ℕ) (variant : R0P.Variant) (ha : R0P.copyActiveLiteral s=0) :
    (R0P.copyEvaluateWithSelectors o helper s lam chi index variant).1=0 := by
  change R0P.copyActiveLiteral s * _=0
  rw [ha,zero_mul]

theorem inactive_at (h : TerminalShape pivot c) (r : TraceRows) (hr : r∈allInactive pivot c) :
    R0P.copyActiveLiteral (selectors (MaskValidity2.point r : List F))=0 := by
  obtain ⟨b,rfl⟩ := physical_surjective r
  rw [selectors,selector_point,R0P.copy_active_row,if_neg (h.inactiveCopy b hr)]

theorem composition_inactive (a : Parameters F) (r : TraceRows) (U : Fin 3 → Fin 17 → F)
    (ha : R0P.copyActiveLiteral (selectors (MaskValidity2.point r : List F))=0) (helper : F) :
    composition a U (MaskValidity2.point r) helper=composition a U (MaskValidity2.point r) 0 := by
  dsimp only [composition]
  rw [copy_inactive _ _ helper _ _ _ _ ha,copy_inactive _ _ 0 _ _ _ _ ha]

/-- (a) Decomposition only on I, with a public weight and helper-blind core. -/
theorem local_decomposition (a : Parameters F) (h : TerminalShape pivot c) (r : TraceRows) (hr : r∈allInactive pivot c) (U : Fin 3 → Fin 17 → F) : terminal a U (MaskValidity2.point r) () = coreI a r U + weight a r*U 0 16 := by
  unfold terminal coreI weight
  rw [composition_inactive a r U (inactive_at pivot c h r hr)]
  ring

theorem coreI_reads (a : Parameters F) (r : TraceRows) (U V : Fin 3 → Fin 17 → F)
    (he : ∀ p l, ReadSel r p l → U p ⟨l.val,by omega⟩=V p ⟨l.val,by omega⟩) :
    coreI a r U=coreI a r V := by
  obtain ⟨b,rfl⟩ := physical_surjective r
  unfold coreI
  rw [TraceCoverageP.composition_reads a b U V (fun p l hl => he p l ⟨b,rfl,hl⟩)]

/-- In particular no helper opening, shifted or unshifted, enters coreI. -/
theorem coreI_helper_blind (a : Parameters F) (r : TraceRows) (U V : Fin 3 → Fin 17 → F)
    (he : ∀ p (l : Fin 16), U p ⟨l.val,by omega⟩=V p ⟨l.val,by omega⟩) :
    coreI a r U=coreI a r V := coreI_reads a r U V (fun p l _ => he p l)

theorem helper_at (C : Columns F 10) (r : TraceRows) :
    MaskValidity2.view c.shift C (MaskValidity2.point r) 0 16=C 26 r := by
  change mle (C 26) (MaskValidity2.point r)=_
  exact MaskValidity2.mle_point _ _

/-- (b) Exact helper support is the singleton {r}. There is no shifted or
accumulated helper read. For r outside I this singleton is disjoint from I. -/
theorem outside_support (a : Parameters F) (r : TraceRows) (hr : r∉allInactive pivot c) (C D : Columns F 10) (he : ∀ p l, ReadSel r p l → MaskValidity2.view c.shift C (MaskValidity2.point r) p ⟨l.val,by omega⟩= MaskValidity2.view c.shift D (MaskValidity2.point r) p ⟨l.val,by omega⟩) (hh : ∀ s, s∉allInactive pivot c → C 26 s=D 26 s) : terminal a (MaskValidity2.view c.shift C (MaskValidity2.point r)) (MaskValidity2.point r) () = terminal a (MaskValidity2.view c.shift D (MaskValidity2.point r)) (MaskValidity2.point r) () := by
  obtain ⟨b,hb⟩ := physical_surjective r
  have hx : MaskValidity2.view c.shift C (MaskValidity2.point r) 0 16=
      MaskValidity2.view c.shift D (MaskValidity2.point r) 0 16 := by rw [helper_at,helper_at,hh r hr]
  subst r
  exact TraceCoverageP.terminal_reads a b _ _ he hx

/-- (c) The blanket reading of decompose_false is false: at lambda=0 the
copy coefficient is independent of every trace view, even on active rows. -/
theorem powers_zero (i : Fin 16) : R0P.copyPowers (0:F) i=0 := by
  unfold R0P.copyPowers
  have h (xs : List ℕ) : xs.foldl (fun (a : F) _ => a*0) 0=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa only [List.foldl_cons,mul_zero] using ih
  exact h _

theorem patterns_zero (o : Fin 16 → F) : R0P.copyPatternValuesLiteral o 0=0 := by
  funext p
  dsimp only [R0P.copyPatternValuesLiteral]
  have h (xs : List (Fin 16)) : xs.foldl (fun value limb =>
      if (R0P.copyPatterns p).kinds limb=1 then
        value + R0P.copyPowers (0:F) limb * (o ((R0P.copyPatterns p).columns limb)+
          ((R0P.copyPatterns p).offsets limb : F)) else value) 0=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa only [List.foldl_cons,powers_zero,zero_mul,add_zero,ite_self] using ih
  exact h _

theorem zero_lambda_accumulated (o v : Fin 16 → F) (s : R0P.CopySelectors F)
    (index : ℕ) (variant : R0P.Variant) :
    TraceReadDecomposeP.accumulated o s 0 index variant =
    TraceReadDecomposeP.accumulated v s 0 index variant := by
  unfold TraceReadDecomposeP.accumulated
  rw [patterns_zero,patterns_zero]

theorem zero_lambda_coefficient_constant (o v : Fin 16 → F) (s : R0P.CopySelectors F)
    (chi : F) (index : ℕ) (variant : R0P.Variant) :
    TraceReadDecomposeP.coefficient (TraceReadDecomposeP.accumulated o s 0 index variant) chi =
    TraceReadDecomposeP.coefficient (TraceReadDecomposeP.accumulated v s 0 index variant) chi := by
  rw [zero_lambda_accumulated o v]

/-- The accepted active-row counterexample has precisely this exceptional
lambda. Its coefficient is nonzero but constant in the trace openings. -/
theorem decompose_false_reading_corrected :
    R0P.CopyActiveRow (11:Fin 1024) ∧
    (∀ o v : Fin 16 → ℚ,
      TraceReadDecomposeP.coefficient
        (TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel 11))
          TraceReadDecomposeP.parameters.lambda 0 .privateTransfer) TraceReadDecomposeP.parameters.chi =
      TraceReadDecomposeP.coefficient
        (TraceReadDecomposeP.accumulated v (R0P.copySelectors (R0P.rowSel 11))
          TraceReadDecomposeP.parameters.lambda 0 .privateTransfer) TraceReadDecomposeP.parameters.chi) := by
  constructor
  · change (6144:ℕ).testBit 11=true; decide
  · intro o v; exact zero_lambda_coefficient_constant o v _ _ _ _

/-- The selected trace openings of the wrapper are unchanged by bSource2. -/
theorem trace_mask_unchanged (base : Subfield F) (h : SelectedShape pivot c)
    (T : Columns F 10) (b : BIndependent pivot c base (elig pivot c)) (r : TraceRows)
    (p : Fin 3) (l : Fin 16) (hr : ReadSel r p l) :
    MaskValidity2.view c.shift (T+ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b)
      (MaskValidity2.point r) p ⟨l.val,by omega⟩ =
    MaskValidity2.view c.shift T (MaskValidity2.point r) p ⟨l.val,by omega⟩ := by
  unfold MaskValidity2.view
  change mle (T (uLane _)+ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b (uLane _)) _ = _
  have hm := (mleL (claimPoints c.shift (MaskValidity2.point r) p)).map_add
    (T (uLane ⟨l.val,by omega⟩))
    (ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b (uLane ⟨l.val,by omega⟩))
  change mle (T (uLane ⟨l.val,by omega⟩)+ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b
    (uLane ⟨l.val,by omega⟩)) (claimPoints c.shift (MaskValidity2.point r) p) =
      mle (T (uLane ⟨l.val,by omega⟩)) (claimPoints c.shift (MaskValidity2.point r) p) +
      mle (ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b (uLane ⟨l.val,by omega⟩))
        (claimPoints c.shift (MaskValidity2.point r) p) at hm
  rw [hm]
  suffices hz : mle (ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b (uLane ⟨l.val,by omega⟩))
      (claimPoints c.shift (MaskValidity2.point r) p)=0 by rw [hz,add_zero]
  change (∑ s, MaskValidity2.basis (claimPoints c.shift (MaskValidity2.point r) p) s *
    ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b (uLane _) s)=0
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : MaskValidity2.basis (claimPoints c.shift (MaskValidity2.point r) p) s=0
  · rw [hs,zero_mul]
  · rw [ConcreteSources2Pivot.readSupport pivot c base (elig pivot c) (depR pivot c) ReadSel
      (TraceCoverageP.true_read_support pivot c h) b r p l s hr hs,mul_zero]

/-- (d) Exact Boolean-row change. Off I the helper mask is zero; on I
only its public-weight term remains. No compiled-trace premise is needed. -/
theorem terminal_mask_delta (base : Subfield F) (a : Parameters F) (h : TerminalShape pivot c) (hz : pivot∉c.inactive) (T : Columns F 10) (b : BIndependent pivot c base (elig pivot c)) (r : TraceRows) : terminal a (MaskValidity2.view c.shift (T+ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b) (MaskValidity2.point r)) (MaskValidity2.point r) () - terminal a (MaskValidity2.view c.shift T (MaskValidity2.point r)) (MaskValidity2.point r) () = if r∈allInactive pivot c then weight a r*ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b 26 r else 0 := by
  have he := trace_mask_unchanged pivot c base h.toSelectedShape T b r
  by_cases hr : r∈allInactive pivot c
  · rw [if_pos hr,local_decomposition pivot c a h r hr,local_decomposition pivot c a h r hr,
      coreI_reads a r _ _ he,helper_at,helper_at]
    change _+weight a r*(T 26 r+ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b 26 r)-_= _
    ring
  · rw [if_neg hr]
    have hp : ∀ s, s∉allInactive pivot c → (T+ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b) 26 s=T 26 s := by
      intro s hs
      have h0 : s≠pivot := by intro h0; apply hs; rw [h0]; exact Finset.mem_insert_self _ _
      have hi : s∉c.inactive := fun hi => hs (Finset.mem_insert_of_mem hi)
      have hv := (source_fields pivot c base h.toSelectedShape hz).2.1 b s h0 hi
      change T 26 s+_=T 26 s
      rw [hv,add_zero]
    rw [outside_support pivot c a r hr _ _ he hp,sub_self]

/-- The sum of the only surviving row changes on I vanishes by maskBalanced. -/
theorem mask_delta_sum_I (base : Subfield F) (a : Parameters F) (h : TerminalShape pivot c) (hz : pivot∉c.inactive) (b : BIndependent pivot c base (elig pivot c)) : (∑ r∈allInactive pivot c, weight a r*ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b 26 r)=0 := by
  have hw : ∀ r∈allInactive pivot c, weight a r=weight a pivot := by
    intro r hr; exact padding_weight pivot c a h r (Finset.mem_insert.mp hr)
  calc
    _ = weight a pivot * ∑ r∈allInactive pivot c, ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b 26 r := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r hr; rw [hw r hr]
    _ = 0 := by
      rw [← ConcreteSources2Pivot.inactive_sum pivot c hz]
      have hb := ConcreteSources2Pivot.maskBalanced pivot c base (elig pivot c) (depR pivot c) hz
        (fun l => ⟨dep_in_inactive pivot c l,dep_not_eligible pivot c l⟩) b (16:Fin 17)
      change inactiveLAt pivot c.inactive (ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b 26)=0 at hb
      rw [hb,mul_zero]

/-- Exact wrapper boundary preservation for every T and b. A later boundary
validity theorem may combine this identity with its witness and early facts. -/
theorem terminal_mask_sum (base : Subfield F) (a : Parameters F) (h : TerminalShape pivot c) (hz : pivot∉c.inactive) (T : Columns F 10) (b : BIndependent pivot c base (elig pivot c)) : (∑ r : TraceRows, terminal a (MaskValidity2.view c.shift (T+ConcreteSources2Pivot.bSource2 pivot c base (elig pivot c) (depR pivot c) b) (MaskValidity2.point r)) (MaskValidity2.point r) ()) = ∑ r : TraceRows, terminal a (MaskValidity2.view c.shift T (MaskValidity2.point r)) (MaskValidity2.point r) () := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [terminal_mask_delta pivot c base a h hz T b]
  rw [Finset.sum_ite_mem]
  simpa only [Finset.univ_inter] using mask_delta_sum_I pivot c base a h hz b

/-- Arbitrary helper difference; the registry remains symbolic. -/
theorem copy_helper_delta (o : Fin 16 → F) (s : R0P.CopySelectors F) (lam chi helper : F)
    (index : ℕ) (variant : R0P.Variant) :
    (R0P.copyEvaluateWithSelectors o helper s lam chi index variant).1 -
      (R0P.copyEvaluateWithSelectors o 0 s lam chi index variant).1 =
    R0P.copyActiveLiteral s * TraceReadDecomposeP.coefficient
      (TraceReadDecomposeP.accumulated o s lam index variant) chi * helper := by
  change R0P.copyActiveLiteral s * R0P.copyResidual (TraceReadDecomposeP.accumulated o s lam index variant) helper chi -
    R0P.copyActiveLiteral s * R0P.copyResidual (TraceReadDecomposeP.accumulated o s lam index variant) 0 chi = _
  rw [← mul_sub]
  have he := copy_helper_difference (TraceReadDecomposeP.accumulated o s lam index variant) chi 0 helper
  simpa only [zero_add,TraceReadDecomposeP.coefficient,mul_assoc] using
    congrArg (fun z => R0P.copyActiveLiteral s*z) he

/-- A public helper weight really exists at lambda=0, theta=1, including
copy-active rows. This explicitly refutes the blanket no-(core,weight) reading. -/
def zeroLambdaWeight (a : Parameters F) (r : TraceRows) : F :=
  weight a r + R0P.SemSource.eqValue a.zeroCheck
    (fun i => (MaskValidity2.point r : List F).getD i.val 0) *
      R0P.copyActiveLiteral (selectors (MaskValidity2.point r)) *
      TraceReadDecomposeP.coefficient
        (TraceReadDecomposeP.accumulated 0 (selectors (MaskValidity2.point r)) 0 a.pub.nextPairIndex a.pub.variant) a.chi

theorem public_decomposition_zero_lambda (a : Parameters F) (hl : a.lambda=0) (ht : a.theta=1) (r : TraceRows) (U : Fin 3 → Fin 17 → F) : terminal a U (MaskValidity2.point r) () = coreI a r U + zeroLambdaWeight a r*U 0 16 := by
  have hc : composition a U (MaskValidity2.point r) (U 0 16) - composition a U (MaskValidity2.point r) 0 =
      R0P.copyActiveLiteral (selectors (MaskValidity2.point r)) *
        TraceReadDecomposeP.coefficient (TraceReadDecomposeP.accumulated 0 (selectors (MaskValidity2.point r))
          0 a.pub.nextPairIndex a.pub.variant) a.chi * U 0 16 := by
    dsimp only [composition]
    rw [ht,TraceReadDecomposeP.horner_difference,copy_helper_delta,hl,
      zero_lambda_accumulated (openings U).z 0]
  unfold terminal coreI zeroLambdaWeight weight
  linear_combination R0P.SemSource.eqValue a.zeroCheck
    (fun i => (MaskValidity2.point r : List F).getD i.val 0) * hc

theorem accepted_counterexample_has_public_decomposition (U : Fin 3 → Fin 17 → ℚ) :
    terminal TraceReadDecomposeP.parameters U (MaskValidity2.point TraceReadDecomposeP.row) () =
      coreI TraceReadDecomposeP.parameters TraceReadDecomposeP.row U +
        zeroLambdaWeight TraceReadDecomposeP.parameters TraceReadDecomposeP.row*U 0 16 :=
  public_decomposition_zero_lambda TraceReadDecomposeP.parameters rfl rfl _ U

/-- Exact helper support: only lane 26 at r itself, with no shifted or
accumulated helper cell. No inactive-set premise is required for this fact. -/
theorem row_support (a : Parameters F) (r : TraceRows) (C D : Columns F 10) (he : ∀ p l, ReadSel r p l → MaskValidity2.view c.shift C (MaskValidity2.point r) p ⟨l.val,by omega⟩= MaskValidity2.view c.shift D (MaskValidity2.point r) p ⟨l.val,by omega⟩) (hh : C 26 r=D 26 r) : terminal a (MaskValidity2.view c.shift C (MaskValidity2.point r)) (MaskValidity2.point r) () = terminal a (MaskValidity2.view c.shift D (MaskValidity2.point r)) (MaskValidity2.point r) () := by
  obtain ⟨b,rfl⟩ := physical_surjective r
  apply TraceCoverageP.terminal_reads a b _ _ he
  rw [helper_at,helper_at,hh]

/-- The nonconstant-coefficient assertion, without a challenge exception,
is false even at the accepted copy-active example. -/
def ActiveCoefficientNonconstantClaim : Prop :=
  ∀ lam chi : ℚ, ∃ o v : Fin 16 → ℚ,
    TraceReadDecomposeP.coefficient
      (TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel 11)) lam 0 .privateTransfer) chi ≠
    TraceReadDecomposeP.coefficient
      (TraceReadDecomposeP.accumulated v (R0P.copySelectors (R0P.rowSel 11)) lam 0 .privateTransfer) chi

theorem active_coefficient_nonconstant_false : ¬ ActiveCoefficientNonconstantClaim := by
  intro h
  obtain ⟨o,v,hne⟩ := h 0 1
  exact hne (zero_lambda_coefficient_constant o v _ _ _ _)

#print axioms copy_inactive
#print axioms inactive_at
#print axioms composition_inactive
#print axioms local_decomposition
#print axioms coreI_reads
#print axioms coreI_helper_blind
#print axioms helper_at
#print axioms outside_support
#print axioms powers_zero
#print axioms patterns_zero
#print axioms zero_lambda_accumulated
#print axioms zero_lambda_coefficient_constant
#print axioms decompose_false_reading_corrected
#print axioms trace_mask_unchanged
#print axioms terminal_mask_delta
#print axioms mask_delta_sum_I
#print axioms terminal_mask_sum
#print axioms copy_helper_delta
#print axioms public_decomposition_zero_lambda
#print axioms accepted_counterexample_has_public_decomposition
#print axioms row_support
#print axioms active_coefficient_nonconstant_false
end PTOP.TraceLocalP
