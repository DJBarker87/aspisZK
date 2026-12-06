import LinkModel
import MaskValidity2

/-! Corrected per-lane b source on the shared linking carrier. Authored
mathematics only: Rust eligibility, terminal fields and the arithmetic
protocol instance remain separate obligations. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ConcreteSources2
open ProtocolRecords EarlyRows LateRows SpecAttempt TypedSpec LinkModel
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

section Source
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)

/-- The trace columns are literally the shared decoder's. H1 has its own
Boolean-zero dependent cell, filled with minus the other inactive values. -/
def bSource2 : BIndependent c base elig →+ Columns F 10 where
  toFun b l r := if l.val = 26 then
    balanceAt (allInactive c) zeroRow
      (eligibleColumn ((allInactive c).erase zeroRow) b.2) r
    else bIndependentSource c base elig dep b l r
  map_zero' := by ext l r; dsimp; split_ifs <;> simp
  map_add' b d := by ext l r; dsimp; split_ifs <;> simp

theorem trace_eq (b : BIndependent c base elig) (l : Fin 16) :
    bSource2 c base elig dep b (uLane ⟨l.val, by omega⟩) =
      fun r => ((balanceAt (allInactive c) (dep l)
        (eligibleColumn (elig l) (b.1 l)) r : base) : F) := by
  funext r
  have h26 : l.val ≠ 26 := by omega
  simp [bSource2, bIndependentSource, uLane, l.isLt, h26]

theorem padding_eq (b : BIndependent c base elig) :
    bSource2 c base elig dep b 26 = balanceAt (allInactive c) zeroRow
      (eligibleColumn ((allInactive c).erase zeroRow) b.2) := by
  funext r; simp [bSource2]

theorem bTyped (b : BIndependent c base elig) :
    bSource2 c base elig dep b ∈ typedColumns base := by
  intro l hl r
  have h26 : l.val ≠ 26 := by omega
  simpa [bSource2, h26] using bIndependentSource_typed c base elig dep b l hl r

theorem same_balanced_value (hz : zeroRow ∉ c.inactive) (b : BIndependent c base elig) :
    balanceColumns c.inactive (bSource2 c base elig dep b) =
      balanceColumns c.inactive (bIndependentSource c base elig dep b) := by
  apply balance_congr_off_zero c hz
  intro l r hr
  by_cases hl : l.val = 26
  · simp [bSource2, hl, balanceAt, hr, bIndependentSource]
  · simp [bSource2, hl]

theorem same_balanced_image (hz : zeroRow ∉ c.inactive) :
    balancedImage c (bSource2 c base elig dep) =
      balancedImage c (bIndependentSource c base elig dep) := by
  have he : (balanceColumns c.inactive).comp (bSource2 c base elig dep) =
      (balanceColumns c.inactive).comp (bIndependentSource c base elig dep) := by
    ext b l r
    exact congrFun (congrFun (same_balanced_value c base elig dep hz b) l) r
  exact congrArg AddMonoidHom.range he

/-- Either source can be used in the linking lane's image attachment. -/
theorem attachment_iff {B : Type} [AddCommGroup B] (b : B →+ Columns F 10)
    (hz : zeroRow ∉ c.inactive) :
    BSourceImageAttachment c base elig dep b ↔
      balancedImage c (bSource2 c base elig dep) = balancedImage c b := by
  rw [same_balanced_image c base elig dep hz]; rfl
end Source

/-- Symbolic finite-sum fact; no concrete cube reduction. -/
theorem sum_balanceAt {K : Type} [Field K] (I : Finset TraceRows)
    (d : TraceRows) (hd : d ∈ I) (v : Column K 10) :
    (∑ r ∈ I, balanceAt I d v r) = 0 := by
  rw [← Finset.sum_erase_add _ _ hd]
  have he : (∑ r ∈ I.erase d, balanceAt I d v r) = ∑ r ∈ I.erase d, v r := by
    apply Finset.sum_congr rfl
    intro r hr
    change (if r = d then _ else v r) = v r
    exact ite_eq_right (Finset.mem_erase.mp hr).1
  rw [he]
  change (∑ r ∈ I.erase d, v r) + (if d = d then _ else _) = 0
  simp

section Support
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)

theorem inactive_sum (hz : zeroRow ∉ c.inactive) (v : Column F 10) :
    inactiveL c.inactive v = ∑ r ∈ allInactive c, v r := by
  change v zeroRow + (∑ r ∈ c.inactive, v r) = ∑ r ∈ allInactive c, v r
  rw [allInactive, Finset.sum_insert hz]

/-- Only dep membership is needed for balancing: dep != zero is NOT needed.
The dep exclusion in TraceDependentCells fixes the independent-draw convention. -/
theorem maskBalanced (hz : zeroRow ∉ c.inactive)
    (hd : TraceDependentCells c elig dep) (b : BIndependent c base elig) (i : Fin 17) :
    inactiveL c.inactive (bSource2 c base elig dep b (uLane i)) = 0 := by
  rw [inactive_sum c hz]
  by_cases hi : i.val < 16
  · rw [trace_eq c base elig dep b ⟨i.val, hi⟩]
    have h := sum_balanceAt (allInactive c) (dep ⟨i.val,hi⟩) (hd _).1
      (eligibleColumn (elig ⟨i.val,hi⟩) (b.1 ⟨i.val,hi⟩))
    simpa only [map_sum, map_zero, Subfield.subtype_apply] using congrArg base.subtype h
  · have he : i = 16 := Fin.ext (by omega)
    subst i
    change (∑ r ∈ allInactive c, bSource2 c base elig dep b 26 r) = 0
    rw [padding_eq]
    exact sum_balanceAt _ _ (by simp [allInactive]) _

theorem paddingSupport (b : BIndependent c base elig) (r : TraceRows)
    (hr : r ≠ zeroRow) (hi : r ∉ c.inactive) : bSource2 c base elig dep b 26 r = 0 := by
  rw [padding_eq]
  change (if r = zeroRow then _ else _) = 0
  rw [ite_eq_right hr]
  change (if h : r ∈ (allInactive c).erase zeroRow then _ else 0) = 0
  rw [dite_eq_right (by simp [allInactive, hr, hi])]

/-- Public sets only: each selected physical read avoids both the independent
eligible cells and the overwritten dependent cell in its own trace lane. -/
def PublicReadSupport (Read : TraceRows → Fin 3 → Fin 16 → Prop) : Prop :=
  ∀ r p l s, Read r p l →
    MaskValidity2.basis (claimPoints c.shift (MaskValidity2.point r) p) s ≠ 0 →
      s ∉ elig l ∧ s ≠ dep l

theorem readSupport (Read : TraceRows → Fin 3 → Fin 16 → Prop)
    (hs : PublicReadSupport c elig dep Read) (b : BIndependent c base elig)
    (r : TraceRows) (p : Fin 3) (l : Fin 16) (s : TraceRows)
    (hr : Read r p l)
    (hb : MaskValidity2.basis (claimPoints c.shift (MaskValidity2.point r) p) s ≠ 0) :
    bSource2 c base elig dep b (uLane ⟨l.val, by omega⟩) s = 0 := by
  rw [trace_eq]
  obtain ⟨he, hd⟩ := hs r p l s hr hb
  simp [balanceAt, hd, eligibleColumn, he]

/-- Terminal-side obligations and witness data remain explicit. No dep != zero
is used here: PublicReadSupport itself excludes reads of whichever dep is used. -/
def noninterference
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (T : Columns F 10)
    (hz : zeroRow ∉ c.inactive) (hd : TraceDependentCells c elig dep)
    (hw : ∀ i, inactiveL c.inactive (T (uLane i)) = 0)
    (Read : TraceRows → Fin 3 → Fin 16 → Prop)
    (core : TraceRows → (Fin 3 → Fin 17 → F) → F) (weight : TraceRows → F)
    (hc : ∀ r U V, (∀ p i, Read r p i → U p ⟨i.val, by omega⟩ =
      V p ⟨i.val, by omega⟩) → core r U = core r V)
    (ht : ∀ C r, terminal (MaskValidity2.view c.shift C (MaskValidity2.point r))
      (MaskValidity2.point r) c.challenge =
      core r (MaskValidity2.view c.shift C (MaskValidity2.point r)) + weight r * C 26 r)
    (hs : PublicReadSupport c elig dep Read)
    (hp : ∀ r, r = zeroRow ∨ r ∈ c.inactive → weight r = weight zeroRow) :
    MaskValidity2.MaskNoninterference terminal c (bSource2 c base elig dep) T where
  witnessBalanced := hw
  maskBalanced := maskBalanced c base elig dep hz hd
  Read := Read
  core := core
  weight := weight
  core_reads := hc
  decompose := ht
  readSupport := readSupport c base elig dep Read hs
  paddingSupport := paddingSupport c base elig dep
  paddingWeight := hp

/-- Once the source fields above and terminal fields are assembled, all_masks
supplies exactly boundaryValid for the unchanged a source and corrected b. -/
theorem boundary_valid
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (T : Columns F 10)
    (hz : zeroRow ∉ c.inactive)
    (h : MaskValidity2.MaskNoninterference terminal c (bSource2 c base elig dep) T)
    (hzero : cube 10 (fun x => terminal
      ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
        (sourceColumns c.inactive (ConcreteSources.aSource base 10)
          (bSource2 c base elig dep) T 0 0))).1) x c.challenge) = 0) :
    boundaryValid (ConcreteSources.aSource base 10) (bSource2 c base elig dep) terminal c T :=
  MaskValidity2.all_masks _ hz h hzero
end Support

section Discard
variable {T U X Y : Type} [Fintype T] [Fintype U]
/-- Discard the accepted output, but still require its sampler to succeed. -/
def discardSampler (o : T → Option X) (q : U → Option Y) (t : T × U) : Option X :=
  if (q t.2).isSome then o t.1 else none

theorem discard_some (o : T → Option X) (q : U → Option Y) (t : T × U) (x : X) :
    discardSampler o q t = some x ↔ o t.1 = some x ∧ (q t.2).isSome := by
  unfold discardSampler
  split_ifs <;> simp_all

/-- Each discarded success multiplies every output fibre by the same factor. -/
theorem discard_fibre_card (o : T → Option X) (q : U → Option Y) (x : X) :
    Nat.card {t // discardSampler o q t = some x} =
      Nat.card {t // o t = some x} * Nat.card {u // (q u).isSome} := by
  let e : _root_.Equiv {t // discardSampler o q t = some x}
      ({t // o t = some x} × {u // (q u).isSome}) :=
    { toFun := fun t => (⟨t.val.1, ((discard_some o q t.val x).mp t.property).1⟩,
        ⟨t.val.2, ((discard_some o q t.val x).mp t.property).2⟩)
      invFun := fun t => ⟨(t.1.val,t.2.val),
        (discard_some o q _ x).mpr ⟨t.1.property,t.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod]

theorem discard_balanced (o : T → Option X) (q : U → Option Y)
    (ho : ∀ x y, Nat.card {t // o t = some x} = Nat.card {t // o t = some y}) (x y : X) :
    Nat.card {t // discardSampler o q t = some x} =
      Nat.card {t // discardSampler o q t = some y} := by
  rw [discard_fibre_card, discard_fibre_card, ho x y]

theorem discard_success_card (o : T → Option X) (q : U → Option Y) :
    Nat.card {t // (discardSampler o q t).isSome} =
      Nat.card {t // (o t).isSome} * Nat.card {u // (q u).isSome} := by
  have hs (t : T × U) : (discardSampler o q t).isSome ↔
      (o t.1).isSome ∧ (q t.2).isSome := by
    unfold discardSampler
    split_ifs <;> simp_all
  let e : _root_.Equiv {t // (discardSampler o q t).isSome}
      ({t // (o t).isSome} × {u // (q u).isSome}) :=
    { toFun := fun t => (⟨t.val.1, ((hs t.val).mp t.property).1⟩,
        ⟨t.val.2, ((hs t.val).mp t.property).2⟩)
      invFun := fun t => ⟨(t.1.val,t.2.val), (hs _).mpr ⟨t.1.property,t.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod]
end Discard

section Samplers
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (base : Subfield F)
  (elig : Fin 16 → Finset TraceRows) (tower : TowerBasis base)
  (R : Type) (k : ℕ)

/-- One first-accept sampler for every independent coordinate, plus one for
each overwritten trace draw. H1 uses four base coordinates per padding row. -/
abbrev TB2 := (BCell c elig → MaskSampler.Tape base R k) ×
  (Fin 16 → MaskSampler.Tape base R k)

def bOf2 : TB2 c base elig R k → Option (BIndependent c base elig) :=
  discardSampler (ConcreteSources.assemble R k (bCoordinates c base elig tower))
    (ConcreteSources.productSampler (fun _ : Fin 16 => MaskSampler.out))

variable [Fintype F] [Fintype R]
/-- Uses product_balanced and rejection_balanced through assemble_balanced. -/
theorem bBalanced (x y : BIndependent c base elig) :
    Nat.card {t // bOf2 c base elig tower R k t = some x} =
      Nat.card {t // bOf2 c base elig tower R k t = some y} :=
  discard_balanced _ _ (ConcreteSources.assemble_balanced R k _) x y

theorem b_success_count :
    Nat.card {t // (bOf2 c base elig tower R k t).isSome} =
      (∏ _i : BCell c elig, Nat.card {t : MaskSampler.Tape base R k //
        (MaskSampler.out t).isSome}) *
      (∏ _l : Fin 16, Nat.card {t : MaskSampler.Tape base R k //
        (MaskSampler.out t).isSome}) := by
  rw [bOf2, discard_success_card, ConcreteSources.assemble_success_card,
    ConcreteSources.product_success_card]

example : Fintype (BIndependent c base elig) := inferInstance
example : AddCommGroup (BIndependent c base elig) := inferInstance
example : Nonempty (BIndependent c base elig) := inferInstance
example : Fintype (TB2 c base elig R k) := inferInstance
example : Nonempty (TB2 c base elig R k) := inferInstance
end Samplers

section Counts
variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22) (elig : Fin 16 → Finset TraceRows)
/-- Coordinates of the two factors of TB2, including all overwritten draws. -/
abbrev DrawnBCoord := Sum (BCell c elig) (Fin 16)

theorem drawn_b_count : Fintype.card (DrawnBCoord c elig) =
    (∑ l : Fin 16, ((elig l).card + 1)) +
      4 * ((allInactive c).erase zeroRow).card := by
  simp only [DrawnBCoord, BCell, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Hypothesis-free arithmetic specialisation. elig excludes dep, so its
protocol total is 3787; the 16 overwritten draws bring that total to 3803.
D's 4096 coordinates belong to a separate stream. -/
theorem protocol_counts :
    (3787 + 16) + 4 * 809 = 3803 + 3236 ∧
    3803 + 3236 = 7039 ∧ 10240 + 4096 + 7039 = 21375 := by norm_num

theorem specialised_drawn_b_count (he : (∑ l, (elig l).card) = 3787)
    (hp : ((allInactive c).erase zeroRow).card = 809) :
    Fintype.card (DrawnBCoord c elig) = 7039 := by
  rw [drawn_b_count]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, he, hp]
end Counts

section Instantiation
open SpecAttempt T1Assembly TypedAssembly
variable {F E Ch C TC TR O : Type} [Field F] [Field E]
  [Fintype F] [Fintype E] [Fintype C] [Fintype TC] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TR]
  (base : Subfield F) (c : Public F E Ch 10 64 22) (R : Type) [Fintype R] (k : ℕ)
  (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
  (tower : TowerBasis base)
  {m nq : ℕ}
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch 10 m nq) (cOf : TC → C)
  (publishOut : C × (LateRows.URecord F nq × V F E 10 m nq) → TR → O)
  (failed refused : O)

/-- S5: the concrete sources and samplers discharge aTyped, bTyped,
aBalanced and bBalanced in `TypedAssembly.attempt_public_lawT`.
Remaining hypotheses: finite fields/carriers, the chosen TowerBasis, the public terminal-degree condition, typed witness
membership and boundary validity (`specValid`). Challenge sampling, issued
public parameters, publication and failure outputs remain arbitrary parameters.
This is an attempt-law instantiation, not a specPassT or implementation claim. -/
theorem instantiation_check
    (degree : ∀ i, terminalDegree terminal (issued i))
    (T : Columns F 10) (hT : T ∈ typedColumns base)
    (valid : specValid (ConcreteSources.aSource base 10) (bSource2 c base elig dep) terminal issued T) :
    push PrivacyGame.uniform (attemptT base (ConcreteSources.aSource base 10) (bSource2 c base elig dep)
      terminal (bTyped c base elig dep) issued cOf
      (ConcreteSources.aOf base 10 4 R k tower.coords) (bOf2 c base elig tower R k)
      publishOut failed refused T hT) =
    attemptLawT base (ConcreteSources.aSource base 10) (bSource2 c base elig dep)
      terminal (bTyped c base elig dep) issued cOf
      (ConcreteSources.aOf base 10 4 R k tower.coords) (bOf2 c base elig tower R k)
      publishOut failed refused := by
  exact attempt_public_lawT base (ConcreteSources.aSource base 10) (bSource2 c base elig dep)
    terminal (bTyped c base elig dep) issued cOf
    (ConcreteSources.aOf base 10 4 R k tower.coords) (bOf2 c base elig tower R k)
    publishOut failed refused (ConcreteSources.aTyped_concrete base 10) degree
    (ConcreteSources.aBalanced_concrete base 10 4 R k tower.coords)
    (bBalanced c base elig tower R k) T hT valid
end Instantiation

namespace Toy
/-- Symbolic singleton supports on a genuine ten-dimensional Public carrier. -/
def p : TraceRows := fun i => i == 0
def q : TraceRows := fun i => i == 1

theorem pq : p ≠ q := by
  intro h
  have hh := congrFun h 0
  norm_num [p,q] at hh

theorem pz : p ≠ zeroRow := by
  intro h
  have hh := congrFun h 0
  norm_num [p,zeroRow] at hh

theorem qz : q ≠ zeroRow := by
  intro h
  have hh := congrFun h 1
  norm_num [q,zeroRow] at hh

def pub : Public ℚ ℚ Unit 10 64 22 where
  order := Fintype.equivOfCardEq (by norm_num [Fintype.card_fun])
  first := fun _ => 0
  inactive := {p,q}
  alpha := fun _ => 0
  shift := fun _ x => x
  zx := fun _ => 0
  zy := fun _ => 0
  embedding := RingHom.id ℚ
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
  challenge := ()
  eta := 0

def elig : Fin 16 → Finset TraceRows := fun _ => {p}
def dep : Fin 16 → TraceRows := fun _ => q

theorem dependent_cells : TraceDependentCells pub elig dep := by
  intro l
  simp [pub, allInactive, elig, dep, Ne.symm pq]

theorem hzero : zeroRow ∉ pub.inactive := by
  simp [pub, Ne.symm pz, Ne.symm qz]

def unitMask : BIndependent pub (⊤ : Subfield ℚ) elig := (fun _ _ => 1, 0)

/- The requested moving-pair instance remains unfinished. The inherited
three-attempt stop applies (s202--s204). The last remaining goals were
  bSource2 pub ⊤ elig dep unitMask (uLane 0) p = 1
and
  bSource2 pub ⊤ elig dep unitMask (uLane 0) q = -1.
Rewriting with trace_eq did not match uLane 0 in those goals. The successful
public-set checks above are retained; no moving-pair result is claimed. -/
end Toy


#print axioms trace_eq
#print axioms padding_eq
#print axioms bTyped
#print axioms same_balanced_value
#print axioms same_balanced_image
#print axioms attachment_iff
#print axioms sum_balanceAt
#print axioms inactive_sum
#print axioms maskBalanced
#print axioms paddingSupport
#print axioms readSupport
#print axioms noninterference
#print axioms boundary_valid
#print axioms discard_some
#print axioms discard_fibre_card
#print axioms discard_balanced
#print axioms discard_success_card
#print axioms bBalanced
#print axioms b_success_count
#print axioms drawn_b_count
#print axioms protocol_counts
#print axioms specialised_drawn_b_count
#print axioms instantiation_check
#print axioms Toy.pq
#print axioms Toy.pz
#print axioms Toy.qz
#print axioms Toy.dependent_cells
#print axioms Toy.hzero
end PTOP.ConcreteSources2
