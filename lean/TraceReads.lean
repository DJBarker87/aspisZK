import TraceReadsModelImports
import TraceReadGeometry
import TraceReadCounts

/-! Per-proof model work. No emitted module is imported.
The catalogue below is a conservative selected-access envelope. Its arithmetic
support theorem is separate from the OPEN obligation that it covers the R0P
terminal. In particular no claim of terminal noninterference follows from the
support theorem alone. Literal ReadR and its counterexample remain unchanged. -/
noncomputable section
namespace PTOP.TraceReads
open ProtocolRecords EarlyRows LateRows SpecAttempt TypedSpec LinkModel TraceModel
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Terminal
variable {F : Type} [Field F]

/-- Plain-field parameters; packing constants are explicit, not an assumed basis. -/
structure Parameters (F : Type) where
  pub : R0P.Public F
  lambda : F
  chi : F
  theta : F
  mu : F
  packingI : F
  packingU : F
  zeroCheck : Fin 10 → F

/-- R0P/SemDecision.lean:69-70; no Rust terminal transcription. -/
def selectors (x : List F) : R0P.CopySelectors F :=
  R0P.copySelectors (R0P.SemSource.selAt (fun i => x.getD i.val 0))

def openings (U : Fin 3 → Fin 17 → F) : R0P.Openings F :=
  ⟨fun l => U 0 ⟨l.val,by omega⟩, fun l => U 1 ⟨l.val,by omega⟩,
   fun l => U 2 ⟨l.val,by omega⟩⟩

/-- Thin wrapper, assembled in precisely compositionModelValue's order:
AspisSemanticCompositionModel.lean:27-43. The four and twenty-four groups
are folded right onto the copy residual. The helper terms are outside eqValue
(SemDecision.lean:76-84). All components are EXISTING Lean definitions. -/
def composition (a : Parameters F) (U : Fin 3 → Fin 17 → F) (x : List F) (h : F) : F :=
  let s := selectors x
  let o := openings U
  let sel := R0P.copySelectorRow s
  let pose := List.ofFn (fun g : Fin 4 =>
    R0P.poseidonPackingFormula a.packingI a.packingU (fun k : Fin 4 =>
      R0P.poseidonScalarResidual o
        (R0P.g2SumHigh (R0P.SemSource.selAt (fun i => x.getD i.val 0)) 0 57 (by omega))
        s.low ⟨4*g.val+k.val,by omega⟩))
  let semantic := List.ofFn (fun g : Fin 24 =>
    R0P.poseidonPackingFormula a.packingI a.packingU (fun k : Fin 4 =>
      R0P.SemSource.scalarLaneAt a.pub o sel (4*g.val+k.val)))
  (pose ++ semantic).foldr (fun v acc => a.theta*acc+v)
    (R0P.copyEvaluateWithSelectors o.z h s a.lambda a.chi
      a.pub.nextPairIndex a.pub.variant).1

def terminal (a : Parameters F) : (Fin 3 → Fin 17 → F) → List F → Unit → F :=
  fun U x _ =>
    R0P.SemSource.eqValue a.zeroCheck (fun i => x.getD i.val 0) * composition a U x (U 0 16) +
      a.mu * U 0 16 + a.mu * a.mu * ((1 - R0P.copyActiveLiteral (selectors x)) * U 0 16)

/-- OPEN source attachment. The emitted-type module is deliberately not imported.
The future record map must instantiate packingI/packingU and public/selector records.
This obligation is pointwise over the concrete plain-field wrapper, not an
assumption used by any theorem here. -/
def CompositionAttachment (assembled : Parameters F → (Fin 3 → Fin 17 → F) → List F → F → F) : Prop :=
  ∀ a U x h, composition a U x h = assembled a U x h

/-- The coefficient on helper in CopyCleared depends on the four denominators.
R0P/Copy.lean:110-122. This symbolic identity avoids unfolding the registry. -/
theorem copy_helper_difference (row : R0P.CopyRowExtension F) (chi h k : F) :
    R0P.copyResidual row (h+k) chi - R0P.copyResidual row h chi =
      ((chi-row.producerValues 0)*(chi-row.producerValues 1)) *
      ((chi-row.consumerValues 0)*(chi-row.consumerValues 1)) * k := by
  change ((chi-row.producerValues 0)*(chi-row.producerValues 1) *
      ((h+k)*((chi-row.consumerValues 0)*(chi-row.consumerValues 1)) +
        (row.consumerWeights 0*(chi-row.consumerValues 1)+row.consumerWeights 1*(chi-row.consumerValues 0))) -
      (chi-row.consumerValues 0)*(chi-row.consumerValues 1)*
        (row.producerWeights 0*(chi-row.producerValues 1)+row.producerWeights 1*(chi-row.producerValues 0))) -
    ((chi-row.producerValues 0)*(chi-row.producerValues 1) *
      (h*((chi-row.consumerValues 0)*(chi-row.consumerValues 1)) +
        (row.consumerWeights 0*(chi-row.consumerValues 1)+row.consumerWeights 1*(chi-row.consumerValues 0))) -
      (chi-row.consumerValues 0)*(chi-row.consumerValues 1)*
        (row.producerWeights 0*(chi-row.producerValues 1)+row.producerWeights 1*(chi-row.producerValues 0))) = _
  ring

/-- A concrete obstruction at the CopyCleared component, not a claimed
counterexample to the assembled terminal (its registry still needs specialization).
No single public coefficient works for arbitrary row-extension records. -/
theorem copy_no_public_helper_weight :
    ¬ ∃ w : ℚ, ∀ row : R0P.CopyRowExtension ℚ,
      R0P.copyResidual row 1 1 - R0P.copyResidual row 0 1 = w := by
  rintro ⟨w,hw⟩
  have h0 := hw ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  have h1 := hw ⟨fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0⟩
  norm_num [R0P.copyResidual] at h0 h1
  exact one_ne_zero (h0.trans h1.symm)
end Terminal

/-- Public access catalogue, independent of draws, parameterized by physical row.
Early block gates: Poseidon.lean:344-358, Schedule.lean:33-71,
Digest.lean:47-90, Asset.lean:21-30. Path.lean:108-126 supplies the next
row accesses. Late value/occupancy gates: Value.lean:30-46,
Occupancy.lean:17-32. CopyConstants contains the136 unshifted endpoints.
This envelope includes unused accesses, but excludes no access on the basis of
challenge cancellation. Covering the registry and all families remains OPEN. -/
def SelectedAt (r : ℕ) (p : Fin 3) (l : ℕ) : Prop :=
  if p = 0 then
    (r < 912 ∧ r % 16 ≤ 12) ∨
    (912 ≤ r ∧ r < 1008 ∧ (r % 4 = 2 ∨ (r % 4 = 1 ∧ l ≤ 8))) ∨
    (1008 ≤ r ∧
      (((r-1008<6 ∨ r-1008=8 ∨ r-1008=12 ∨ r-1008=14) ∧ l≤10) ∨
       (r-1008=6 ∧ l<3) ∨ (r-1008=7 ∧ l<2) ∨
       (r-1008=9 ∧ l≤10) ∨ (r-1008=10 ∧ l<10)))
  else if p = 1 then
    (r < 912 ∧ r % 16 ≤ 10) ∨
    (912 ≤ r ∧ r < 1008 ∧ r % 4 = 1) ∨
    ((r=1008 ∨ r=1010 ∨ r=1012) ∧ l≤10) ∨ (r=1014 ∧ l<2)
  else
    (r < 912 ∧ r % 16 = 0) ∨ ((r=1008 ∨ r=1010 ∨ r=1012) ∧ l≤10)

/-- Shift in high/low coordinates; the public-shape attachment below states
its equality to the supplied point lists. No arbitrary-shift theorem is claimed. -/
def shifted (b : Fin 1024) (p : Fin 3) : Fin 1024 :=
  if p = 0 then b else if p = 1 then R0P.succRow b else
    ⟨16*(b.val/16)+(b.val%16 ^^^ 12),by
      have h : b.val % 16 ^^^ 12 < 16 := by
        exact Nat.xor_lt_two_pow (n:=4) (Nat.mod_lt _ (by omega)) (by omega)
      have := b.isLt
      omega⟩

def ReadSel (r : TraceRows) (p : Fin 3) (l : Fin 16) : Prop :=
  ∃ b : Fin 1024, physicalRow b = r ∧ SelectedAt b.val p l.val

theorem physical_injective : Function.Injective physicalRow := by
  have hi : Function.Injective R0P.rowBits := by
    intro b d h
    obtain ⟨x,hx⟩ := R0P.rowOf_surjective b
    obtain ⟨y,hy⟩ := R0P.rowOf_surjective d
    subst b d
    rw [R0P.rowBits_rowOf, R0P.rowBits_rowOf] at h
    rw [h]
  exact hi

/-- Only small residue arithmetic is normalized, never a1024-row truth table. -/
theorem selected_avoids_raw (b : Fin 1024) (p : Fin 3) (l : Fin 16)
    (h : SelectedAt b.val p l.val) :
    ¬ TraceLink.eligible (shifted b p).val l.val ∧ (shifted b p).val < 1023 := by
  have hb := b.isLt
  fin_cases p
  · change ¬ TraceLink.eligible b.val l.val ∧ b.val < 1023
    change (b.val < 912 ∧ b.val%16≤12) ∨
      (912≤b.val ∧ b.val<1008 ∧ (b.val%4=2 ∨ (b.val%4=1 ∧ l.val≤8))) ∨
      (1008≤b.val ∧ _) at h
    rcases h with h | h | h
    · constructor
      · simp only [TraceLink.eligible, if_pos h.1]; omega
      · omega
    · constructor
      · simp only [TraceLink.eligible, if_neg (by omega : ¬ b.val < 912), if_pos h.2.1]
        omega
      · omega
    · constructor
      · simp only [TraceLink.eligible, if_neg (by omega : ¬ b.val < 912),
          if_neg (by omega : ¬ b.val < 1008)]
        exact not_not.mpr h.2
      · omega
  · simp only [SelectedAt, show (1:Fin 3) ≠ 0 from by omega, if_false,
      if_pos rfl] at h
    change ¬ TraceLink.eligible ((b.val+1)%1024) l.val ∧ (b.val+1)%1024 < 1023
    rcases h with h | h | h | h
    · have hs : (b.val+1)%1024 < 912 := by omega
      constructor
      · simp only [TraceLink.eligible, if_pos hs]; omega
      · omega
    · have hs : (b.val+1)%1024 < 1008 := by omega
      have hn : ¬ (b.val+1)%1024 < 912 := by omega
      constructor
      · simp only [TraceLink.eligible, if_neg hn, if_pos hs]; omega
      · omega
    · rcases h with ⟨h|h|h,hl⟩ <;> rw [h] <;>
        norm_num [TraceLink.eligible] <;> omega
    · rcases h with ⟨h,hl⟩
      rw [h]
      norm_num [TraceLink.eligible]
      omega
  · simp only [SelectedAt, show (2:Fin 3) ≠ 0 from by omega,
      show (2:Fin 3) ≠ 1 from by omega, if_false] at h
    change ¬ TraceLink.eligible (16*(b.val/16)+(b.val%16 ^^^ 12)) l.val ∧
      16*(b.val/16)+(b.val%16 ^^^ 12) < 1023
    rcases h with h | h
    · rw [h.2, Nat.zero_xor]
      have hs : 16*(b.val/16)+12 < 912 := by omega
      constructor
      · simp only [TraceLink.eligible, if_pos hs]; omega
      · omega
    · rcases h with ⟨h|h|h,hl⟩ <;> rw [h] <;>
        norm_num [TraceLink.eligible] <;> omega

variable {F E Ch : Type} [Field F] [Field E] (c : Public F E Ch 10 64 22)

/-- Public geometry facts to attach; no draw values or rank claims.
The point equality is a concrete shifted Boolean-coordinate statement. -/
structure SelectedShape : Prop extends TraceModel.PublicShape c where
  shiftedPoint : ∀ b p, claimPoints c.shift (MaskValidity2.point (physicalRow b)) p =
    (MaskValidity2.point (physicalRow (shifted b p)) : List F)

/-- S2 for the catalogue. The terminal-coverage obligation remains separate. -/
theorem publicReadSupport (h : SelectedShape c) :
    ConcreteSources2.PublicReadSupport c (elig c) (depR c) ReadSel := by
  intro r p l s hr hs
  obtain ⟨b,rfl,hb⟩ := hr
  rw [h.shiftedPoint, MaskValidity2.basis_point] at hs
  have he : physicalRow (shifted b p) = s := by
    by_contra hn
    exact hs (ite_eq_right (Ne.symm hn))
  subst s
  obtain ⟨hn,hl⟩ := selected_avoids_raw b p l hb
  have hx : physicalRow (shifted b p) ∉ eligR c l := by
    intro hm
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hm
    have hh := physical_injective heq
    subst j
    exact hn (Finset.mem_filter.mp hj).2
  constructor
  · intro hm
    exact hx (Finset.mem_of_mem_erase hm)
  · rw [depR_eq_last c h.toPublicShape]
    intro heq
    have hh := physical_injective heq
    have hv := congrArg Fin.val hh
    change (shifted b p).val = 1023 at hv
    omega

/-- S3, exact corrected statement with the selected catalogue. -/
def TraceDependentCells2 : Prop := ∀ l,
  depR c l ∈ allInactive c ∧ depR c l ∉ elig c l ∧ depR c l ≠ zeroRow ∧
  ∀ r p, ReadSel r p l →
    MaskValidity2.basis (claimPoints c.shift (MaskValidity2.point r) p) (depR c l) = (0:F)

theorem dependent_cells (h : SelectedShape c) : TraceDependentCells2 c := by
  intro l
  refine ⟨dep_in_inactive c l,dep_not_eligible c l,dep_ne_zero c h.toPublicShape l,?_⟩
  intro r p hr
  by_contra hn
  exact ((publicReadSupport c h) r p l (depR c l) hr hn).2 rfl

theorem eligibility_chain (h : TraceModel.PublicShape c) : TraceEligibilityChain (elig c) := by
  intro l s hs
  obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hs
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
  have hb0 := (Finset.mem_filter.mp hb).2
  have hbl : TraceLink.eligible b.val l.val := by
    unfold TraceLink.eligible at hb0 ⊢
    split_ifs at hb0 ⊢ <;> omega
  apply Finset.mem_erase.mpr
  constructor
  · simpa only [depR_eq_last c h] using hne
  · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbl⟩,rfl⟩

/-- Counts as functions of public c; raw eligibility is public and dep is erased. -/
def traceCount : ℕ := ∑ l : Fin 16, (elig c l).card
def paddingCount : ℕ := ((allInactive c).erase zeroRow).card

/-- The public row-layout count, with the large regular pieces counted
symbolically in TraceReadCounts. Only the16 lane totals are added here. -/
theorem raw_count : (∑ l : Fin 16, (eligR c l).card)=3803 := by
  have he (l : Fin 16) : (eligR c l).card =
      171+48+(if 8<l.val then 24 else 0)+
      (if l.val<2 then 3 else if l.val=2 then 4 else if l.val<10 then 5
       else if l.val=10 then 6 else 16) := by
    rw [eligR,Finset.card_image_of_injective _ physical_injective]
    rw [← Fintype.card_subtype,TraceReadCounts.raw_count,TraceReadCounts.tail_count]
  simp_rw [he]
  norm_num [Fin.sum_univ_succ]

/-- Public inactive-count fact to attach, independently of terminal/read support. -/
structure CountShape : Prop where
  inactiveCard : c.inactive.card = 809

theorem counts (h : TraceModel.PublicShape c) (hz : zeroRow ∉ c.inactive)
    (hc : CountShape c) :
    traceCount c = 3787 ∧ paddingCount c = 809 := by
  have he (l : Fin 16) : (elig c l).card + 1 = (eligR c l).card := by
    exact Finset.card_erase_add_one (raw_contains_dep c h l)
  have ht : traceCount c + 16 = ∑ l : Fin 16, (eligR c l).card := by
    rw [← Finset.sum_congr rfl (fun l _ => he l)]
    simp [traceCount, Finset.sum_add_distrib]
  constructor
  · have hr := raw_count c
    omega
  · unfold paddingCount allInactive
    rw [Finset.erase_insert hz]
    exact hc.inactiveCard

/-- S1 gating adapter at a Boolean physical row, over the EXISTING R0P
copySelectorRow definition (Copy.lean:25-26,229-230). -/
theorem copy_selector_gate (b d : Fin 1024) :
    R0P.copySelectorRow (R0P.copySelectors (R0P.rowSel (K:=F) b)) d =
      if d=b then 1 else 0 := by
  simp only [R0P.copySelectorRow, R0P.copySelectors, R0P.g2_high_row,
    R0P.g2_low_row]
  by_cases hd : d=b
  · subst d
    simp only [ite_true, one_mul]
  · have hn : ¬ (d.val/16=b.val/16 ∧ d.val%16=b.val%16) := by
      intro hh
      apply hd
      apply Fin.ext
      omega
    rw [if_neg hd]
    by_cases hh : d.val/16=b.val/16
    · rw [if_pos hh, if_neg (by tauto : ¬ d.val%16=b.val%16), mul_zero]
    · rw [if_neg hh, zero_mul]

/-- The reverse-coordinate Boolean selector obligation is now discharged
using the imported SemHonest.selAt_ofBool theorem. -/
theorem selector_point : ∀ b : Fin 1024,
  R0P.SemSource.selAt (fun i => (MaskValidity2.point (physicalRow b) : List F).getD i.val 0) =
    R0P.rowSel b := TraceReadGeometry.selector_point

theorem physical_zero : physicalRow 0=zeroRow := by
  funext i
  simp [physicalRow,zeroRow]

/-- The stronger assertion that ALL relation selectors vanish on allInactive
is FALSE: row0 is inactive for copy, but starts a Poseidon transition. -/
def InactiveGatingClaim : Prop := ∀ r∈allInactive c, ∀ p l, ¬ ReadSel r p l

theorem inactive_gating_false : ¬ InactiveGatingClaim c := by
  intro hg
  apply hg zeroRow (Finset.mem_insert_self _ _) 0 0
  exact ⟨0,physical_zero,by norm_num [SelectedAt]⟩

theorem poseidon_zero_gate :
    R0P.g2SumHigh (R0P.rowSel (K:=F) 0) 0 57 (by omega)=1 ∧
    R0P.g2Low (R0P.rowSel (K:=F) 0) 0=1 := by
  rw [R0P.g2_sum_high_row,R0P.g2_low_row]
  norm_num

/-- OPEN: whole-family and136-link catalogue coverage. This is explicitly
not discharged by selected_avoids_raw. The helper coefficient is retained,
so this obligation only projects trace claims, not H. -/
def CatalogueCoveragePending (a : Parameters F) : Prop := ∀ U b h,
  composition a U (MaskValidity2.point (physicalRow b)) h =
  composition a (fun p i => if hi : i.val<16 then
    if ReadSel (physicalRow b) p ⟨i.val,hi⟩ then U p i else 0 else U p i)
    (MaskValidity2.point (physicalRow b)) h

/-- Candidate core and public helper weight. The projection makes core_reads
an elementary theorem; it does not prove that the terminal has this core. -/
def core (a : Parameters F) (r : TraceRows) (U : Fin 3 → Fin 17 → F) : F :=
  R0P.SemSource.eqValue a.zeroCheck (fun i => (MaskValidity2.point r : List F).getD i.val 0) *
    composition a (fun p i => if hi : i.val<16 then
      if ReadSel r p ⟨i.val,hi⟩ then U p i else 0 else 0) (MaskValidity2.point r) 0

def weight (a : Parameters F) (r : TraceRows) : F :=
  a.mu+a.mu*a.mu*(1-R0P.copyActiveLiteral (selectors (MaskValidity2.point r)))

theorem core_reads (a : Parameters F) (r : TraceRows) (U V : Fin 3 → Fin 17 → F)
    (he : ∀ p i, ReadSel r p i → U p ⟨i.val,by omega⟩ = V p ⟨i.val,by omega⟩) :
    core a r U = core a r V := by
  unfold core
  congr 2
  funext p i
  split_ifs with hi hr
  · exact he p ⟨i.val,hi⟩ hr
  · rfl
  · rfl

/-- FALSE for TraceReadDecompose.parameters: see the compiled assembled-wrapper
counterexample TraceReadDecompose.decompose_false. The active copy helper
coefficient is trace dependent (copy_helper_difference). This named candidate
obligation is retained explicitly; no decomposition theorem is claimed. -/
def DecomposePending (a : Parameters F) : Prop := ∀ C r,
  terminal a (MaskValidity2.view c.shift C (MaskValidity2.point r)) (MaskValidity2.point r) () =
    core a r (MaskValidity2.view c.shift C (MaskValidity2.point r)) + weight a r*C 26 r

/-- Additional PUBLIC shape: the inactive set is inactive for the copy
selector. Other relation selectors can remain active there, as proved above. -/
structure TerminalShape : Prop extends SelectedShape c where
  inactiveCopy : ∀ b, physicalRow b∈allInactive c → ¬ R0P.CopyActiveRow b

theorem physical_surjective : Function.Surjective physicalRow := by
  intro r
  exact ⟨R0P.rowOf r,R0P.rowBits_rowOf r⟩

theorem padding_weight (a : Parameters F) (h : TerminalShape c) : ∀ r,
    r=zeroRow ∨ r∈c.inactive → weight a r=weight a zeroRow := by
  intro r hr
  have hi : r∈allInactive c := by
    rcases hr with rfl | hr
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hr
  obtain ⟨b,rfl⟩ := physical_surjective r
  have hb := h.inactiveCopy b hi
  have hz := h.inactiveCopy 0 (by rw [physical_zero]; exact Finset.mem_insert_self _ _)
  simp only [weight,selectors,selector_point,R0P.copy_active_row,ite_eq_right hb]
  rw [← physical_zero]
  simp only [selectors,selector_point,R0P.copy_active_row,ite_eq_right hz]

/-- Statement about the compiled trace, including its actual dependent-cell
adjustment. No draw-to-universal-state equality is introduced. -/
def WitnessBalancedPending (T : Columns F 10) : Prop :=
  ∀ i, inactiveL c.inactive (T (uLane i)) = 0

/-- OPEN compiled-witness identification, with per-lane dependent overwrite
explicit. These arguments are deterministic trace arrays, never environment draws.
The helper lane is balanced at Boolean zero, independently of the trace lanes. -/
def WitnessIdentificationPending (compiled baseline : Columns F 10) : Prop :=
  (∀ l : Fin 16, compiled (uLane ⟨l.val,by omega⟩) =
    balanceAt (allInactive c) (depR c l) (baseline (uLane ⟨l.val,by omega⟩))) ∧
  compiled 26=balanceAt (allInactive c) zeroRow (baseline 26)

/-- S4 source fields only; terminal correspondence is deliberately not inferred. -/
theorem source_fields (base : Subfield F) (h : SelectedShape c) (hz : zeroRow ∉ c.inactive) :
    (∀ (b : BIndependent c base (elig c)) i,
      inactiveL c.inactive (ConcreteSources2.bSource2 c base (elig c) (depR c) b (uLane i)) = 0) ∧
    (∀ (b : BIndependent c base (elig c)) r, r≠zeroRow → r∉c.inactive →
      ConcreteSources2.bSource2 c base (elig c) (depR c) b 26 r=0) ∧
    (∀ (b : BIndependent c base (elig c)) r p l s, ReadSel r p l →
      MaskValidity2.basis (claimPoints c.shift (MaskValidity2.point r) p) s≠0 →
      ConcreteSources2.bSource2 c base (elig c) (depR c) b (uLane ⟨l.val,by omega⟩) s=0) := by
  refine ⟨ConcreteSources2.maskBalanced c base (elig c) (depR c) hz
    (fun l => ⟨dep_in_inactive c l,dep_not_eligible c l⟩),
    ConcreteSources2.paddingSupport c base (elig c) (depR c),?_⟩
  exact ConcreteSources2.readSupport c base (elig c) (depR c) ReadSel (publicReadSupport c h)

/-- Conditional assembly, with every remaining terminal/witness obligation visible. -/
def noninterference (base : Subfield F) (a : Parameters F) (h : TerminalShape c)
    (hz : zeroRow ∉ c.inactive) (T : Columns F 10)
    (hw : WitnessBalancedPending c T) (hd : DecomposePending c a) :
    MaskValidity2.MaskNoninterference (fun U x (_ : Ch) => terminal a U x ()) c
      (ConcreteSources2.bSource2 c base (elig c) (depR c)) T :=
  ConcreteSources2.noninterference c base (elig c) (depR c) _ T hz
    (fun l => ⟨dep_in_inactive c l,dep_not_eligible c l⟩) hw ReadSel
    (core a) (weight a) (core_reads a) hd (publicReadSupport c h.toSelectedShape) (padding_weight c a h)

/-- S5 transport through the proved same-balanced-image theorem; no abstract
carrier equality is an assumed premise. Numeric guard ranks remain OPEN. -/
theorem trace_guard_onto (base : Subfield F) (hz : zeroRow ∉ c.inactive) :
    Function.Surjective (sMT base (ConcreteSources2.bSource2 c base (elig c) (depR c)) c
      (ConcreteSources2.bTyped c base (elig c) (depR c))) ↔
    Function.Surjective (sMT base (bIndependentSource c base (elig c) (depR c)) c
      (bIndependentSource_typed c base (elig c) (depR c))) :=
  sMT_onto c _ _ (ConcreteSources2.same_balanced_image c base (elig c) (depR c) hz) base _ _

theorem trace_attachment_iff (base : Subfield F) {B : Type} [AddCommGroup B]
    (b : B →+ Columns F 10) (hz : zeroRow ∉ c.inactive) :
    BSourceImageAttachment c base (elig c) (depR c) b ↔
      balancedImage c (ConcreteSources2.bSource2 c base (elig c) (depR c))=balancedImage c b :=
  ConcreteSources2.attachment_iff c base (elig c) (depR c) b hz

/-- S5 rebasing is independent of which inactive cell is overwritten. -/
theorem trace_rebalancing (base : Subfield F) : TraceRebalancing c base (depR c) := by
  intro hz l hd
  have hb : (balanceAt (allInactive c) zeroRow : Column base 10 →+ Column base 10) =
      (balanced c.inactive).toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro v
    funext r
    simp only [LinkModel.balanceAt,LateRows.balanced,LinearMap.toAddMonoidHom_coe,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,LinearMap.coe_mk,AddHom.coe_mk]
    rw [show (allInactive c).erase zeroRow=c.inactive from Finset.erase_insert hz]
    rfl
  have he : Set.range (balanceAt (allInactive c) (depR c l) : Column base 10 → Column base 10) =
      Set.range (balanced c.inactive : Column base 10 → Column base 10) := by
    change Set.range (balanceAt (allInactive c) (depR c l) : Column base 10 → Column base 10) =
      Set.range ((balanced c.inactive).toAddMonoidHom : Column base 10 → Column base 10)
    rw [← hb]
    exact TraceLink.balanceAt_range_independent (allInactive c) (depR c l) zeroRow hd
      (Finset.mem_insert_self _ _)
  apply SetLike.coe_injective
  change Set.range ((balanced c.inactive : Column base 10 → Column base 10) ∘
    (balanceAt (allInactive c) (depR c l))) =
    Set.range ((balanced c.inactive : Column base 10 → Column base 10) ∘ (balanced c.inactive))
  rw [Set.range_comp,Set.range_comp,he]

/-- Decoded112-coordinate raw columns at the late guard, prover.rs:1662-1701.
The subtraction is guard_balanced_column:1717-1729. These arrays still need
source attachment; their types and entries are concrete field coordinates. -/
def traceColumn (base : Subfield F) (raw : Fin 1024 → Fin 112 → base)
    (r : Fin 1023) : Fin 112 → base := fun k =>
  raw ⟨r.val,by omega⟩ k - if physicalRow ⟨r.val,by omega⟩ ∈ allInactive c then raw 1023 k else 0

def traceTargetMatrix (base : Subfield F) (raw : Fin 1024 → Fin 112 → base) :
    (Fin 1023 → base) →ₗ[base] (Fin 112 → base) where
  toFun v k := ∑ r, v r * traceColumn c base raw r k
  map_add' v w := by funext k; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a v := by funext k; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]; congr 1; funext r; ring

def traceSourceMatrix (base : Subfield F) (raw : Fin 1024 → Fin 112 → base) (l : Fin 16) :
    (Fin 1023 → base) →ₗ[base] (Fin 112 → base) where
  toFun v k := ∑ r : Fin 1023,
    if TraceLink.eligible r.val l.val then v r * traceColumn c base raw r k else 0
  map_add' v w := by
    funext k
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> ring
  map_smul' a v := by
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> ring

/-- Remaining late rank statement is about the concrete matrices above,
not a surrogate onto premise. No numerical rank is evaluated here. -/
def LateGuardRankPending (base : Subfield F) (raw : Fin 1024 → Fin 112 → base) : Prop :=
  Module.finrank base (traceSourceMatrix c base raw 0).range =
    Module.finrank base (traceTargetMatrix c base raw).range

/-- The94 selected columns after the own-column subtraction of physical zero;
prover_guard4.rs:107-129. This uses TraceLink.paddingRows, not an arbitrary chart. -/
def paddingMatrix (raw : Fin 1024 → Fin 94 → F) : (Fin 94 → F) →ₗ[F] (Fin 94 → F) where
  toFun v k := ∑ j, v j*(raw (TraceLink.paddingRows j) k-raw 0 k)
  map_add' v w := by funext k; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a v := by funext k; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]; congr 1; funext j; ring

def PaddingGuardRankPending (raw : Fin 1024 → Fin 94 → F) : Prop :=
  Module.finrank F (paddingMatrix raw).range = 94

/-- OPEN: attach the112/94 raw coordinate charts to sMT's own-record maps.
No equality of abstract carriers is used as a hypothesis in trace_guard_onto.
This named conclusion remains open after the explicit rank statements. -/
def GuardChartPending (base : Subfield F) (raw : Fin 1024 → Fin 112 → base)
    (pad : Fin 1024 → Fin 94 → F) : Prop :=
  LateGuardRankPending c base raw → PaddingGuardRankPending pad →
  Function.Surjective (sMT base (ConcreteSources2.bSource2 c base (elig c) (depR c)) c
    (ConcreteSources2.bTyped c base (elig c) (depR c)))

namespace Toy
open ConcreteSources2.Toy
abbrev toyBase : Subfield ℚ := ⊤

def goodRead (r : TraceRows) (p : Fin 3) (l : Fin 16) : Prop :=
  r=zeroRow ∧ p=0 ∧ l=0

def badRead (r : TraceRows) (p : Fin 3) (l : Fin 16) : Prop :=
  r=q ∧ p=0 ∧ l=0

theorem good_support : ConcreteSources2.PublicReadSupport pub ConcreteSources2.Toy.elig dep goodRead := by
  intro r j l s hr hs
  obtain ⟨rfl,rfl,rfl⟩ := hr
  rw [show claimPoints pub.shift (MaskValidity2.point (zeroRow : TraceRows)) 0 =
    (MaskValidity2.point (zeroRow : TraceRows) : List ℚ) from rfl,MaskValidity2.basis_point] at hs
  have he : s=zeroRow := by
    by_contra hn
    exact hs (ite_eq_right hn)
  subst s
  exact ⟨by simpa only [ConcreteSources2.Toy.elig,Finset.mem_singleton] using Ne.symm pz,
    by simpa only [dep] using Ne.symm qz⟩

/-- The positive fixture uses the SAME bSource2 and support definitions; its
support is small, while its public carrier remains the fixed10-dimensional one. -/
theorem moving_pair :
    ConcreteSources2.bSource2 pub toyBase ConcreteSources2.Toy.elig dep unitMask (uLane 0) p=1 ∧
    ConcreteSources2.bSource2 pub toyBase ConcreteSources2.Toy.elig dep unitMask (uLane 0) q= -1 := by
  have he := ConcreteSources2.trace_eq pub toyBase ConcreteSources2.Toy.elig dep unitMask (0 : Fin 16)
  constructor
  · change ConcreteSources2.bSource2 pub toyBase ConcreteSources2.Toy.elig dep unitMask
      (uLane (⟨(0:Fin 16).val,by omega⟩:Fin 17)) p=1
    rw [he]
    simp only [balanceAt,eligibleColumn,ConcreteSources2.Toy.elig,dep,unitMask,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    simp [pq,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  · change ConcreteSources2.bSource2 pub toyBase ConcreteSources2.Toy.elig dep unitMask
      (uLane (⟨(0:Fin 16).val,by omega⟩:Fin 17)) q= -1
    rw [he]
    have hs : (allInactive pub).erase q={zeroRow,p} := by
      apply Finset.ext
      intro s
      simp only [allInactive,show pub.inactive={p,q} from rfl,
        Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      have hz := pz
      have hq := qz
      have hp := pq
      aesop
    simp only [balanceAt,dep,hs,eligibleColumn,ConcreteSources2.Toy.elig,unitMask,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    simp [Ne.symm pz,AddMonoidHom.coe_mk,ZeroHom.coe_mk]

theorem toy_source_fields :
    (∀ (b : BIndependent pub toyBase ConcreteSources2.Toy.elig) i,
      inactiveL pub.inactive (ConcreteSources2.bSource2 pub toyBase ConcreteSources2.Toy.elig dep b (uLane i))=0) ∧
    (∀ (b : BIndependent pub toyBase ConcreteSources2.Toy.elig) r, r≠zeroRow → r∉pub.inactive →
      ConcreteSources2.bSource2 pub toyBase ConcreteSources2.Toy.elig dep b 26 r=0) ∧
    (∀ (b : BIndependent pub toyBase ConcreteSources2.Toy.elig) r j l s, goodRead r j l →
      MaskValidity2.basis (claimPoints pub.shift (MaskValidity2.point r) j) s≠0 →
      ConcreteSources2.bSource2 pub toyBase ConcreteSources2.Toy.elig dep b (uLane ⟨l.val,by omega⟩) s=0) ∧
    q≠zeroRow ∧ (∀ r j, ¬ goodRead r j 0 ∨
      MaskValidity2.basis (claimPoints pub.shift (MaskValidity2.point r) j) q=0) := by
  refine ⟨ConcreteSources2.maskBalanced pub toyBase ConcreteSources2.Toy.elig dep hzero ConcreteSources2.Toy.dependent_cells,
    ConcreteSources2.paddingSupport pub toyBase ConcreteSources2.Toy.elig dep,
    ConcreteSources2.readSupport pub toyBase ConcreteSources2.Toy.elig dep goodRead good_support,qz,?_⟩
  intro r j
  by_cases hr : goodRead r j 0
  · right
    by_contra hn
    exact ((good_support r j 0 q hr hn).2) rfl
  · exact Or.inl hr

theorem bad_support : ¬ ConcreteSources2.PublicReadSupport pub ConcreteSources2.Toy.elig dep badRead := by
  intro hs
  have hb : MaskValidity2.basis (claimPoints pub.shift (MaskValidity2.point q) 0) q≠(0:ℚ) := by
    change MaskValidity2.basis (MaskValidity2.point q : List ℚ) q≠0
    rw [MaskValidity2.basis_point,ite_eq_left rfl]
    exact one_ne_zero
  exact (hs q 0 0 q ⟨rfl,rfl,rfl⟩ hb).2 rfl

theorem bad_readSupport : ¬ (∀ (b : BIndependent pub toyBase ConcreteSources2.Toy.elig) r j l s,
    badRead r j l → MaskValidity2.basis (claimPoints pub.shift (MaskValidity2.point r) j) s≠0 →
    ConcreteSources2.bSource2 pub toyBase ConcreteSources2.Toy.elig dep b (uLane ⟨l.val,by omega⟩) s=0) := by
  intro hs
  have hb : MaskValidity2.basis (claimPoints pub.shift (MaskValidity2.point q) 0) q≠(0:ℚ) := by
    change MaskValidity2.basis (MaskValidity2.point q : List ℚ) q≠0
    rw [MaskValidity2.basis_point,ite_eq_left rfl]
    exact one_ne_zero
  have hh := hs unitMask q 0 0 q ⟨rfl,rfl,rfl⟩ hb
  change ConcreteSources2.bSource2 pub toyBase ConcreteSources2.Toy.elig dep unitMask (uLane 0) q=0 at hh
  rw [moving_pair.2] at hh
  exact neg_ne_zero.mpr one_ne_zero hh
end Toy

#print axioms copy_helper_difference
#print axioms copy_no_public_helper_weight
#print axioms physical_injective
#print axioms selected_avoids_raw
#print axioms publicReadSupport
#print axioms dependent_cells
#print axioms eligibility_chain
#print axioms raw_count
#print axioms counts
#print axioms copy_selector_gate
#print axioms selector_point
#print axioms physical_zero
#print axioms inactive_gating_false
#print axioms poseidon_zero_gate
#print axioms core_reads
#print axioms physical_surjective
#print axioms padding_weight
#print axioms source_fields
#print axioms trace_guard_onto
#print axioms trace_attachment_iff
#print axioms trace_rebalancing
#print axioms Toy.good_support
#print axioms Toy.moving_pair
#print axioms Toy.toy_source_fields
#print axioms Toy.bad_support
#print axioms Toy.bad_readSupport
#print axioms noninterference
end PTOP.TraceReads
