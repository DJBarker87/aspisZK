import TypedGuardBridge
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Repaired per-proof transport: completeness on the early kernel replaces
unrestricted residual recovery. Concrete source attachments and S1--S6 remain open. -/
noncomputable section
namespace PTOP.EndLink
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRows SpecAttempt TypedSpec
open Module
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

section CompleteTransport
variable {A Z H D X Y Q R S : Type*}
  [AddCommGroup A] [AddCommGroup Z] [AddCommGroup H] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Q]
  [AddCommGroup R] [AddCommGroup S]

theorem design_to_endGuard_complete (sourceCoordinates : A ≃+ Z)
    (earlyCoordinates : H ≃+ D) (slotCoordinates : X →+ Y)
    (equationCoordinates : Q →+ R × S)
    (E : A →+ H) (L : A →+ X) (VP : (H × X) →+ Q)
    (slotSectionInjective : Set.InjOn slotCoordinates {x | VP (0,x) = 0})
    (Ed : Z →+ D) (Ld : Z →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (earlyDictionary : Ed.comp sourceCoordinates.toAddMonoidHom =
      earlyCoordinates.toAddMonoidHom.comp E)
    (recordDictionary : Ld.comp sourceCoordinates.toAddMonoidHom = slotCoordinates.comp L)
    (equationDictionary : (Vd.prod O).comp slotCoordinates =
      equationCoordinates.comp (VP.comp (laterIn (H := H))))
    (complete : ∀ a, E a = 0 → VP (0, L a) = 0)
    (designCoverage : Ed.ker.map Ld = Vd.ker ⊓ O.ker) : endGuard E L VP := by
  have early (a : A) : Ed (sourceCoordinates a) = earlyCoordinates (E a) :=
    DFunLike.congr_fun earlyDictionary a
  have record (a : A) : Ld (sourceCoordinates a) = slotCoordinates (L a) :=
    DFunLike.congr_fun recordDictionary a
  apply le_antisymm
  · rintro x ⟨a, ha, rfl⟩
    exact complete a ha
  · intro x hx
    have hv : VP (0,x) = 0 := hx
    have hy : slotCoordinates x ∈ Vd.ker ⊓ O.ker := by
      have he := DFunLike.congr_fun equationDictionary x
      change (Vd (slotCoordinates x), O (slotCoordinates x)) =
        equationCoordinates (VP (0,x)) at he
      rw [hv, map_zero] at he
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    rw [← designCoverage] at hy
    obtain ⟨z, hz, hzx⟩ := hy
    let a := sourceCoordinates.symm z
    have hza : sourceCoordinates a = z := sourceCoordinates.apply_symm_apply z
    have hea : E a = 0 := by
      apply earlyCoordinates.injective
      rw [map_zero, ← early, hza]
      exact hz
    refine ⟨a, hea, ?_⟩
    apply slotSectionInjective (complete a hea) hv
    rw [← record, hza, hzx]
end CompleteTransport

section LinearCompleteness
variable {F E A Ch : Type*} [Field F] [Field E] [AddCommGroup A]
  {n m nq : ℕ} (c : Public F E Ch n m nq) (base : Subfield F)
  (aSource : A →+ Columns F n)

/-- Exactness only for the linear own-column oracle on the actual balanced
source. This is weaker than terminalDegree: there is no terminal or validity. -/
def linearSourceShape : Prop := ∀ a,
  WireShape (canonicalEncode c.nodes) n c.alpha
    (linearOracle c.w (extraCoefficients c.order c.first)
      (aColumns (balanceColumns c.inactive (aSource a))))

/-- A degree premise need concern only the actual linear source oracles;
terminalDegree on all columns is unnecessary. -/
theorem linearSourceShape_of_degree
    (nodesInjective : Function.Injective c.nodes)
    (degree : ∀ a, Degree27 n c.alpha
      (linearOracle c.w (extraCoefficients c.order c.first)
        (aColumns (balanceColumns c.inactive (aSource a))))) :
    linearSourceShape c aSource := by
  intro a
  exact canonical_shape c.nodes nodesInjective n c.alpha _ (degree a)

/-- Direct suffix-sum calculation for the linear own record. -/
theorem linear_early_complete (C : Columns F n)
    (shape : WireShape (canonicalEncode c.nodes) n c.alpha
      (linearOracle c.w (extraCoefficients c.order c.first) C)) :
    earlyV c.alpha c.w
      (ownRecordFun (canonicalEncode c.nodes) c.alpha c.w
        (extraCoefficients c.order c.first) c.shift C) = 0 := by
  apply Prod.ext
  · exact honest_boundaries _ n c.alpha _ shape
  · change lastEval n c.alpha (cube n (linearOracle c.w _ C))
      (honestRounds _ n c.alpha (linearOracle c.w _ C)) -
      maskClaims c.w (List.ofFn c.alpha) (row25 _ c.shift (List.ofFn c.alpha) C) -
      (row25 _ c.shift (List.ofFn c.alpha) C).2 28 = 0
    rw [honest_terminal _ n c.alpha _ shape]
    change mask c.w C (List.ofFn c.alpha) + _ -
      mask c.w C (List.ofFn c.alpha) - _ = 0
    change mask c.w C (List.ofFn c.alpha) + _ -
      mask c.w C (List.ofFn c.alpha) -
      extraL (extraCoefficients c.order c.first) _ _ (C 28) = 0
    ring

/-- Public geometry actually consumed by homogeneous completeness. Node
injectivity is absent once wire exactness is supplied; 4≠0 follows from 2≠0. -/
def homogeneousGeometry : Prop :=
  (fun _ => false) ∉ c.inactive ∧
  (∀ i s, c.node (4*(c.queries i/4)+s.val) =
    (![c.lx i,-c.lx i,-c.ly i,c.ly i] : Vec E 4) s) ∧
  (∀ i, cheb (c.embedding (c.cx i)) = c.node (c.queries i)) ∧
  (∀ i, c.lx i*c.lx i+c.ly i*c.ly i=1) ∧
  (∀ i, c.embedding (c.cx i) ≠ 0) ∧ (∀ i, c.embedding (c.cy i) ≠ 0) ∧
  (∀ i, c.lx i ≠ 0) ∧ (∀ i, c.ly i ≠ 0) ∧
  (∀ i, cheb (c.lx i) ≠ 0) ∧ (2:E) ≠ 0

theorem homogeneousGeometry_of_geo (h : geo c) : homogeneousGeometry c := by
  rcases h with ⟨hz,hg,hn,hl,hcx,hcy,hlx,hly,hlz,h2,h4,hi⟩
  exact ⟨hz,hg,hn,hl,hcx,hcy,hlx,hly,hlz,h2⟩

/-- The homogeneous statement uses only source typing, linear wire exactness,
balancing and fold geometry, and base preservation of original openings. -/
theorem typed_homogeneous_complete_direct
    (aTyped : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (shape : linearSourceShape c aSource)
    (geometry : homogeneousGeometry c) (geometryBase : geoBase base c) :
    ∀ a, sE aSource c a = 0 → VPT base c (0, sL aSource c a) = 0 := by
  intro a ha
  let C := aColumns (balanceColumns c.inactive (aSource a))
  let v := columnRecord c.order c.first c.inactive c.alpha c.shift c.zx c.zy
    c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
    c.nodes c.w C
  have hv : sL aSource c a = v := by
    unfold sL fullL
    rfl
  have hc : chartP v = sE aSource c a := by
    unfold v columnRecord sE fullE
    rfl
  have hfull : v = fullRecord c.order c.first c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
      c.nodes c.w (fun _ _ (_ : Ch) => 0) c.challenge c.eta C := by
    unfold v columnRecord fullRecord ownRecordFun honest oracle
    simp only [mul_zero, add_zero]
    rfl
  have he : earlyV c.alpha c.w v.1 = 0 := by
    unfold v columnRecord
    exact linear_early_complete c C (shape a)
  have hu : extractU v = 0 := own_u_zero c.order c.first c.inactive c.alpha c.shift
    c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries
    c.cx c.cy c.nodes c.w (balanceColumns c.inactive (aSource a))
  rcases geometry with ⟨hz,hg,hn,hl,hcx,hcy,hlx,hly,hlz,h2⟩
  have h4 : (4:E) ≠ 0 := by
    have h : (4:E) = (2:E)*2 := by ring
    rw [h]
    exact mul_ne_zero h2 h2
  have hb : C = balanceColumns c.inactive (aColumns (aSource a)) :=
    (balance_a c.inactive (aSource a)).symm
  have hin : inactiveP v = 0 := by
    unfold v columnRecord lateMap inactiveP
    change columnDotLift c.embedding c.gamma (inactiveL c.inactive) C = 0
    rw [hb]
    exact row28_lift c.inactive hz c.embedding c.gamma _
  have hr : repeatV c.cx c.cy v = 0 := by
    rw [hfull]
    exact repeat_record c.order c.first c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
      c.nodes c.w (fun _ _ _ => 0) c.challenge c.eta C
  have hf : foldResidual c.embedding c.gamma (SpecAttempt.weights c)
      c.alpha0 c.alpha1 c.kappa c.queries c.cx c.cy c.lx c.ly v = 0 := by
    have h := fold_complete (batchedLift c.order c.embedding c.gamma C)
      (fun i j => c.embedding (rawVector c.order
        (functionals c.order c.first c.inactive c.alpha c.shift c.zx c.zy i) j))
      c.kappa c.alpha0 c.alpha1
      (preparedParts c.embedding c.gamma (row25 _ c.shift (List.ofFn c.alpha) C)
        (endpoints c.order c.zx c.zy C)
        (columnDotLift c.embedding c.gamma (inactiveL c.inactive) C))
      (seven_prepared c.order c.first c.inactive c.alpha c.shift c.zx c.zy
        c.embedding c.gamma C)
      c.node c.queries (fun i => c.embedding (c.cx i))
      (fun i => c.embedding (c.cy i)) c.lx c.ly hg hn hl hcx hcy hlx hly hlz h2 h4
    rw [← specified_slots c.order c.first c.inactive c.alpha c.shift c.zx c.zy
      c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy
      c.nodes c.w (fun _ _ _ => 0) c.challenge c.eta C] at h
    rw [hfull]
    exact h
  have ht : typingA (E:=E) (m:=m) (nq:=nq) base v = 0 := by
    rw [hfull]
    have hCt : C ∈ typedColumns base := by
      rw [hb]
      exact balance_typed base _ _ (aTyped a)
    exact originals_typed base (fun _ _ _ => 0) c geometryBase C hCt
  rw [hv]
  apply Prod.ext
  · change (0 - chartP v, ((earlyV c.alpha c.w v.1,
        (extractU v, (inactiveP v, repeatV c.cx c.cy v))),
        foldResidual c.embedding c.gamma (SpecAttempt.weights c)
          c.alpha0 c.alpha1 c.kappa c.queries c.cx c.cy c.lx c.ly v)) = 0
    rw [hc, ha, he, hu, hin, hr, hf, sub_self]
    rfl
  · exact ht

#print axioms homogeneousGeometry_of_geo
#print axioms linearSourceShape_of_degree
#print axioms linear_early_complete
#print axioms typed_homogeneous_complete_direct
end LinearCompleteness

section TypedCompleteTransport
variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
  (c : Public F E Ch n m nq) (base : Subfield F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (aTyped : ∀ a, aSource a ∈ typedColumns base)
  (degree : terminalDegree terminal c) (T : Columns F n)
  (hT : T ∈ typedColumns base) (valid : boundaryValid aSource bSource terminal c T)
  (geometry : geo c) (geometryBase : geoBase base c)

include bTyped aTyped degree hT valid geometry geometryBase

/-- Cancel the common affine offset at a and zero; no zero-terminal premise. -/
theorem typed_homogeneous_complete :
    ∀ a, sE aSource c a = 0 → VPT base c (0, sL aSource c a) = 0 := by
  intro a ha
  have h := typed_complete base aSource bSource terminal c bTyped aTyped degree T hT
    valid geometry geometryBase a (0 : B)
  have h0 := typed_complete base aSource bSource terminal c bTyped aTyped degree T hT
    valid geometry geometryBase (0 : A) (0 : B)
  change VPT base c (((sE aSource c).prod (sL aSource c)) a +
    sN bSource terminal c T 0) = _ at h
  change VPT base c (((sE aSource c).prod (sL aSource c)) 0 +
    sN bSource terminal c T 0) = _ at h0
  rw [map_zero, zero_add] at h0
  rw [map_add, h0] at h
  have hz : VPT base c (((sE aSource c).prod (sL aSource c)) a) = 0 :=
    add_right_cancel (h.trans (zero_add _).symm)
  simpa only [AddMonoidHom.prod_apply, ha] using hz

theorem typed_design_to_endGuard_complete
    {Z D Y R S : Type*} [AddCommGroup Z] [AddCommGroup D]
    [AddCommGroup Y] [AddCommGroup R] [AddCommGroup S]
    (sourceCoordinates : A ≃+ Z) (earlyCoordinates : Chart F n ≃+ D)
    (slotCoordinates : Full F E n m nq →+ Y)
    (equationCoordinates : TypedGuardBridge.TypedResidual base E n nq →+ R × S)
    (Ed : Z →+ D) (Ld : Z →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (slotSectionInjective : Set.InjOn slotCoordinates {x | VPT base c (0,x) = 0})
    (EarlyDictionary : Ed.comp sourceCoordinates.toAddMonoidHom =
      earlyCoordinates.toAddMonoidHom.comp (sE aSource c))
    (RecordDictionary : Ld.comp sourceCoordinates.toAddMonoidHom =
      slotCoordinates.comp (sL aSource c))
    (EquationDictionary : (Vd.prod O).comp slotCoordinates =
      equationCoordinates.comp ((VPT base c).comp (laterIn (H:=Chart F n))))
    (designCoverage : Ed.ker.map Ld = Vd.ker ⊓ O.ker) :
    endGuard (sE aSource c) (sL aSource c) (VPT base c) := by
  exact design_to_endGuard_complete sourceCoordinates earlyCoordinates slotCoordinates
    equationCoordinates (sE aSource c) (sL aSource c) (VPT base c)
    slotSectionInjective Ed Ld Vd O EarlyDictionary RecordDictionary EquationDictionary
    (typed_homogeneous_complete c base aSource bSource terminal bTyped aTyped degree T hT
      valid geometry geometryBase) designCoverage
end TypedCompleteTransport

namespace Toy
abbrev X := ℤ × ℤ
def early : X →+ ℤ := AddMonoidHom.fst ℤ ℤ
def slots : X →+ ℤ := AddMonoidHom.snd ℤ ℤ
def vp : (ℤ × X) →+ ℤ :=
  early.comp (AddMonoidHom.snd ℤ X) - AddMonoidHom.fst ℤ X

theorem section_injective : Set.InjOn slots {x | vp (0,x) = 0} := by
  intro x hx y hy hxy
  apply Prod.ext
  · change x.1 - 0 = 0 at hx
    change y.1 - 0 = 0 at hy
    exact (sub_zero x.1).symm.trans (hx.trans (hy.symm.trans (sub_zero y.1)))
  · exact hxy

theorem completeness : ∀ a, early a = 0 → vp (0, (AddMonoidHom.id X) a) = 0 := by
  intro a ha
  change a.1 - 0 = 0
  exact (sub_zero a.1).trans ha

theorem coverage : early.ker.map slots =
    (0 : ℤ →+ ℤ).ker ⊓ (0 : ℤ →+ ℤ).ker := by
  ext y
  constructor
  · intro _; exact ⟨rfl, rfl⟩
  · intro _; exact ⟨(0,y), rfl, rfl⟩

/-- All premises coexist; equation encoding may discard the omitted early residual. -/
theorem joint_instance : endGuard early (AddMonoidHom.id X) vp := by
  apply design_to_endGuard_complete (AddEquiv.refl X) (AddEquiv.refl ℤ) slots
    (0 : ℤ →+ ℤ × ℤ) early (AddMonoidHom.id X) vp section_injective
    early slots (0 : ℤ →+ ℤ) (0 : ℤ →+ ℤ) rfl rfl
  · ext x <;> rfl
  · exact completeness
  · exact coverage

theorem nontrivial : ((0,1) : X) ∈ early.ker.map (AddMonoidHom.id X) ∧
    ((1,0) : X) ∉ early.ker.map (AddMonoidHom.id X) := by
  constructor
  · exact ⟨(0,1), rfl, rfl⟩
  · rintro ⟨a, ha, h⟩
    change a = (1,0) at h
    subst a
    exact Int.one_ne_zero ha

theorem old_dictionary_impossible (recover : ℤ × ℤ →+ ℤ) :
    vp.comp (laterIn (H:=ℤ)) ≠
      recover.comp (((0 : ℤ →+ ℤ).prod (0 : ℤ →+ ℤ)).comp slots) := by
  intro h
  have he := DFunLike.congr_fun h ((1,0) : X)
  change (1 : ℤ) - 0 = recover 0 at he
  rw [map_zero, sub_zero] at he
  exact Int.one_ne_zero he

def badL : X →+ X := early.prod (0 : X →+ ℤ)

theorem bad_complete : ∀ a, early a = 0 → vp (0, badL a) = 0 := by
  intro a ha
  change a.1 - 0 = 0
  exact (sub_zero a.1).trans ha

theorem bad_record : (0 : X →+ ℤ).comp (AddEquiv.refl X).toAddMonoidHom =
    slots.comp badL := by ext a; rfl

/-- With L replaced by badL and Ld by zero, all premises except coverage hold. -/
theorem bad_remaining :
    early.comp (AddEquiv.refl X).toAddMonoidHom =
      (AddEquiv.refl ℤ).toAddMonoidHom.comp early ∧
    (0 : X →+ ℤ).comp (AddEquiv.refl X).toAddMonoidHom = slots.comp badL ∧
    ((0 : ℤ →+ ℤ).prod (0 : ℤ →+ ℤ)).comp slots =
      (0 : ℤ →+ ℤ × ℤ).comp (vp.comp (laterIn (H:=ℤ))) ∧
    Set.InjOn slots {x | vp (0,x) = 0} ∧
    (∀ a, early a = 0 → vp (0, badL a) = 0) := by
  refine ⟨rfl, bad_record, ?_, section_injective, bad_complete⟩
  ext x <;> rfl

theorem bad_coverage : early.ker.map (0 : X →+ ℤ) ≠
    (0 : ℤ →+ ℤ).ker ⊓ (0 : ℤ →+ ℤ).ker := by
  intro h
  have hy : (1 : ℤ) ∈ early.ker.map (0 : X →+ ℤ) := by
    rw [h]; exact ⟨rfl,rfl⟩
  obtain ⟨a, _, ha⟩ := hy
  exact Int.zero_ne_one ha

theorem bad_endGuard : ¬ endGuard early badL vp := by
  intro h
  have hx : ((0,1) : X) ∈ vp.ker.comap (laterIn (H:=ℤ)) := rfl
  rw [← h] at hx
  obtain ⟨a, _, ha⟩ := hx
  exact Int.zero_ne_one (congrArg Prod.snd ha)
end Toy

/-- The independent physical cells: 10*1023 + 2*1023*4 = 18414 base coordinates.
Balancing the dependent row is performed by the named cell decoder, not here. -/
abbrev Source (f K : Type*) := (Fin 10 → Fin 1023 → f) × (Fin 2 → Fin 1023 → K)
abbrev Physical (f : Type*) := Fin 3680 → f
abbrev Semantic (f : Type*) := Fin 1084 → f

/-- The design's H1 selectors: row25, two endpoints, and all 22 separate fibres. -/
def physicalH1Index (j : Fin 376) : Fin 3680 :=
  if h0 : j.val < 16 then ⟨160+j.val, by omega⟩
  else if h1 : j.val < 20 then ⟨248+(j.val-16), by omega⟩
  else if h2 : j.val < 24 then ⟨300+(j.val-20), by omega⟩
  else ⟨944+120*((j.val-24)/16)+40+(j.val-24)%16, by omega⟩

def physicalH1 {f : Type*} [Field f] : Physical f →ₗ[f] (Fin 376 → f) where
  toFun y j := y (physicalH1Index j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Guards
variable {f K E : Type*} [Field f] [Field K] [Field E]

/-- Abstract column elimination state; pivots are searched in ascending row order. -/
structure SearchState (k : Type*) (rows : ℕ) where
  basis : Fin rows → Fin rows → k
  used : Fin rows → Bool
  rank : ℕ

def emptyState (k : Type*) [Zero k] (rows : ℕ) : SearchState k rows :=
  ⟨fun _ _ => 0, fun _ => false, 0⟩

/-- Reduce only against existing pivots, preserving source row order. -/
def reduceColumn {k : Type*} [Field k] {rows : ℕ}
    (b : SearchState k rows) (v : Fin rows → k) : Fin rows → k :=
  (List.finRange rows).foldl (fun w p =>
    if b.used p then fun j => if p.val ≤ j.val then w j - w p * b.basis p j else w j
    else w) v

/-- Source fields have total inverses on nonzero values. No numeric matrix is supplied. -/
def insertColumn {k : Type*} [Field k] {rows : ℕ}
    (b : SearchState k rows) (v : Fin rows → k) : SearchState k rows :=
  let w := reduceColumn b v
  match (List.finRange rows).find? (fun p => w p ≠ 0) with
  | none => b
  | some p => ⟨Function.update b.basis p (fun j => if p.val ≤ j.val then (w p)⁻¹*w j else w j),
      Function.update b.used p true, b.rank+1⟩

def searchColumns {k : Type*} [Field k] {rows : ℕ}
    (columns : List (Fin rows → k)) : SearchState k rows :=
  columns.foldl insertColumn (emptyState k rows)

/-- Scheduled column d must pivot at row d: this is stronger than nonsingularity. -/
def scheduledChart {k : Type*} [Field k] {n : ℕ}
    (columns : Fin n → Fin n → k) : Prop :=
  ∃ pivots : Fin n → Fin n → k, ∀ d,
    let w := (List.finRange d.val).foldl (fun v p =>
      fun j => if p.val ≤ j.val then v j - v ⟨p.val, by omega⟩ * pivots ⟨p.val, by omega⟩ j else v j)
      (columns d)
    w d ≠ 0 ∧ pivots d = fun j => if d.val ≤ j.val then (w d)⁻¹*w j else w j

/-- The public matrices are parameters at ONE reached challenge tuple. The 94,
112, and 1080 columns retain their source schedule order; entries are not emitted.
Rust C4:107--129,159--200,225--243. Tower degrees are separate hypotheses. -/
structure GuardMatrices (f K E : Type*) where
  inactive : Fin 1024 → Bool
  paddingRows : Fin 94 → Fin 1024
  padding : Fin 94 → Fin 94 → K
  semanticLane : Fin 1080 → Fin 10
  own : Fin 10 → Fin 112 → Fin 112 → f
  gamma27 : Fin 2 → K
  gamma28 : Fin 2 → K
  residuals : Fin 1080 → Fin 1084 → f
  interpolation : Fin 2 → Fin 22 → Fin 22 → f
  /-- Residual tails after the channel's scheduled prefix elimination, in d order. -/
  tails0 : Fin 3 → Fin 234 → Fin 21 → E
  tails1 : Fin 3 → Fin 42 → Fin 21 → E

/-- C4:125--129 searches pivots; all 94 scheduled source rows must be inactive/nonzero. -/
def G4a (g : GuardMatrices f K E) : Prop :=
  (∀ j, g.paddingRows j ≠ 0 ∧ g.inactive (g.paddingRows j) = true) ∧
  (searchColumns (List.ofFn g.padding)).rank = 94
/-- C4:181--192 searches own pivots separately for EVERY visited semantic lane. -/
def G4b (g : GuardMatrices f K E) : Prop := ∀ l,
  (∃ i, g.semanticLane i = l) → (searchColumns (List.ofFn (g.own l))).rank = 112
/-- C4:189--192, determinant over K of gamma^27,gamma^28 in E's K basis. -/
def G4c (g : GuardMatrices f K E) : Prop :=
  g.gamma27 0 * g.gamma28 1 - g.gamma27 1 * g.gamma28 0 ≠ 0
/-- C4:159--168,190--192: all 1080 scheduled residual insertions increase rank;
source searches among 1084 semantic rows, not a prescribed pivot sequence. -/
def G4d (g : GuardMatrices f K E) : Prop :=
  (searchColumns (List.ofFn g.residuals)).rank = 1080

/-- Tail insertion accepts a dependent column; it stops once rank reaches 18. -/
def tailColumns (b : SearchState E 21) : List (Fin 21 → E) → SearchState E 21
  | [] => b
  | v::vs => if b.rank < 18 then tailColumns (insertColumn b v) vs else b

/-- Abstract execution trace of the six channel blocks. Charts are tested ONLY
when visited. C4:238--243 can skip family 1, even its first chart, after rank 18. -/
def tailBlocks (g : GuardMatrices f K E) (b : SearchState E 21) :
    List (Fin 2 × Fin 3) → Prop
  | [] => b.rank = 18 ∧ b.used 0 = true
  | (family,channel)::rest =>
      if b.rank < 18 then scheduledChart (g.interpolation family) ∧
        tailBlocks g (tailColumns b (if family = 0 then List.ofFn (g.tails0 channel)
          else List.ofFn (g.tails1 channel))) rest
      else b.rank = 18 ∧ b.used 0 = true

/-- C4:228--243: scheduled interpolation pivots, searching tail pivots, pivot 0 used.
This does NOT strengthen the implementation to require both interpolation charts. -/
def G4e (g : GuardMatrices f K E) : Prop :=
  tailBlocks g (emptyState E 21)
    [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
/-- C4:194--196 rejects if physical row 0 is active. -/
def row0Inactive (g : GuardMatrices f K E) : Prop := g.inactive 0 = true

def Guard4Pass (g : GuardMatrices f K E) : Prop :=
  row0Inactive g ∧ G4a g ∧ G4b g ∧ G4c g ∧ G4d g ∧ G4e g
end Guards

section LinearSkeleton
variable {f Z Y D R S U : Type*} [Field f]
  [AddCommGroup Z] [Module f Z] [FiniteDimensional f Z]
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]
  [AddCommGroup D] [Module f D] [AddCommGroup R] [Module f R]
  [AddCommGroup S] [Module f S] [AddCommGroup U] [Module f U]

omit [FiniteDimensional f Y] in
/-- Rank-nullity on a subspace, without evaluating any concrete entry. -/
private theorem rankNullityOn (L : Z →ₗ[f] Y) (P : Submodule f Z) :
    finrank f (P.map L) + finrank f ↥(P ⊓ L.ker) = finrank f P := by
  have hk : ((L.domRestrict P).ker).map P.subtype = P ⊓ L.ker := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hp, hk⟩
      exact ⟨⟨x,hp⟩, hk, rfl⟩
  have h := (L.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  rw [← hk, Submodule.finrank_map_subtype_eq]
  exact h

/-- S7: S3/S4 and rank E yield the lower bound; S5 gives containment;
S6 and two restricted rank-nullity equations give the upper bound. -/
theorem S7 (Ed : Z →ₗ[f] D) (Ld : Z →ₗ[f] Y)
    (Vd : Y →ₗ[f] R) (O : Y →ₗ[f] S) (T : Y →ₗ[f] U)
    (D0 : Submodule f Y)
    (rankEarly : finrank f Ed.range = 1084)
    (S3 : finrank f Ld.range = 2824)
    (S4 : 1080 ≤ finrank f (Ld.ker.map Ed))
    (S5 : Ed.ker.map Ld ≤ Vd.ker ⊓ O.ker)
    (S6_dimension : finrank f D0 ≤ 3200)
    (S6_terminal : finrank f (D0.map T) = 4)
    (S6_kernel : Vd.ker = D0 ⊓ T.ker)
    (S6_selector : finrank f (Vd.ker.map O) = 376) :
    Ed.ker.map Ld = Vd.ker ⊓ O.ker ∧
      finrank f ↥(Vd.ker ⊓ O.ker) = 2820 ∧ finrank f (Ed.ker.map Ld) = 2820 := by
  have hE := Ed.finrank_range_add_finrank_ker
  have hL := Ld.finrank_range_add_finrank_ker
  have hEL := rankNullityOn Ed Ld.ker
  have hLE := rankNullityOn Ld Ed.ker
  rw [inf_comm Ld.ker Ed.ker] at hEL
  have lower : 2820 ≤ finrank f (Ed.ker.map Ld) := by omega
  have hT := rankNullityOn T D0
  have hO := rankNullityOn O Vd.ker
  rw [← S6_kernel] at hT
  have upper : finrank f ↥(Vd.ker ⊓ O.ker) ≤ 2820 := by omega
  have heq := Submodule.eq_of_le_of_finrank_le S5 (by omega)
  have hd := Submodule.finrank_mono S5
  exact ⟨heq, by omega, by omega⟩
end LinearSkeleton

section Link
variable {f K E A Ch R : Type*} [Field f] [Field K] [Field E]
  [AddCommGroup A] [Algebra f K] [FiniteDimensional f K]
  [Algebra K E] [FiniteDimensional K E]
  [AddCommGroup R] [Module f R]

/-- Data at one reached public tape c, including ONE fixed future certificate
challenge completion. A different completion is a different datum. No uniform
state/challenge claim or hidden witness dependent coefficient is assumed. -/
structure LinkData (base : Subfield K) (c : Public K E Ch 10 64 22)
    (aSource : A →+ Columns K 10) where
  baseCoordinates : f ≃+* base
  independentRows : Fin 1023 ≃ {r : Fin 10 → Bool // r ≠ fun _ => false}
  sourceCoordinates : A ≃+ Source f K
  balancedCells : Source f K →+ Columns K 10
  earlyCoordinates : Chart K 10 ≃+ Semantic f
  slotCoordinates : Full K E 10 64 22 →+ Physical f
  physicalSlots : Full K E 10 64 22 →+ Physical f
  wideCoordinates : E ≃+ (Fin 8 → f)
  finalCoefficients : Physical f →+ (Fin 64 → E)
  certificateSlots : Physical f →+ (Fin 96 → f)
  certificateGraph : (Fin 64 → E) →+ (Fin 96 → f)
  equationCoordinates : TypedGuardBridge.TypedResidual base E 10 22 →+ R × (Fin 376 → f)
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

variable {base : Subfield K} {c : Public K E Ch 10 64 22}
  {aSource : A →+ Columns K 10} (d : LinkData (f:=f) (R:=R) base c aSource)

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
  balanced : ∀ a, balanceColumns c.inactive (aSource a) = aSource a
  /-- HS:471--476; EarlyRows:32--38: a-source has no trace or H1 coordinates. -/
  otherLanes : ∀ a l, ¬ aLane l → aSource a l = 0
  /-- P:443--465; LateRows:359--374,750: honest additive producer is Ld. -/
  producerRecord : d.producer = d.Ld.toAddMonoidHom

/-- These retain the hypothesis names of typed_design_to_endGuard exactly. -/
structure RecordIdentifications : Prop where
  /-- C3:1369--1388,1408--1466; EarlyRows:176--210; SpecAttempt:44.
  The 1084 semantic rows change coordinates to the free early chart. -/
  EarlyDictionary : d.Ed.toAddMonoidHom.comp d.sourceCoordinates.toAddMonoidHom =
    d.earlyCoordinates.toAddMonoidHom.comp (sE aSource c)
  /-- HS:453--483; P:443--465; LateRows:359--374,402--414,475--480.
  Only source-produced records are identified here, not arbitrary states. -/
  RecordDictionary : d.Ld.toAddMonoidHom.comp d.sourceCoordinates.toAddMonoidHom =
    d.slotCoordinates.comp (sL aSource c)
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
def specFamilies : Full K E 10 64 22 →+ TypedGuardBridge.TypedResidual base E 10 22 :=
  (VPT base c).comp (laterIn (H:=Chart K 10))

/-- Forward equation encoding; omitted residuals may be killed by this encoding. -/
structure EquationIdentifications : Prop where
  /-- P:82--104,443--465; WT:223--236; C4:225--243; EarlyRows:223--226;
  LateRows:515--579; EndRecord:263--271; TypedSpec:111--124.
  chart/boundaries are section conditions; terminal=T; zero-u=J/O;
  inactive/repeats/folds=V0; typing=physical base M openings. -/
  EquationDictionary : (d.Vd.toAddMonoidHom.prod d.O.toAddMonoidHom).comp d.slotCoordinates =
    d.equationCoordinates.comp (specFamilies (base:=base) (c:=c))

/-- Row selectors retain each specification family's actual type. -/
def chartRows (r : TypedGuardBridge.TypedResidual base E 10 22) := r.1.1
def boundaryRows (r : TypedGuardBridge.TypedResidual base E 10 22) := r.1.2.1.1.1
def terminalRows (r : TypedGuardBridge.TypedResidual base E 10 22) := r.1.2.1.1.2
def zeroURows (r : TypedGuardBridge.TypedResidual base E 10 22) := r.1.2.1.2.1
def inactiveRows (r : TypedGuardBridge.TypedResidual base E 10 22) := r.1.2.1.2.2.1
def repeatRows (r : TypedGuardBridge.TypedResidual base E 10 22) := r.1.2.1.2.2.2
def foldRows (r : TypedGuardBridge.TypedResidual base E 10 22) := r.1.2.2
def typingRows (r : TypedGuardBridge.TypedResidual base E 10 22) := r.2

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
def S3 : Prop := G4a d.guards → G4b d.guards → G4c d.guards →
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
    (hT : T ∈ typedColumns base) (valid : boundaryValid aSource bSource terminal c T)
    (geometry : geo c) (geometryBase : geoBase base c)
    (slotSectionInjective : Set.InjOn d.slotCoordinates {x | VPT base c (0,x) = 0})
    (towerK : finrank f K = 4) (towerE : finrank K E = 2)
    (twoInvertible : (2 : K) ≠ 0)
    (honest : HonestProducerIdentities d) (guard4 : Guard4Pass d.guards)
    (rankEarly : finrank f d.Ed.range = 1084)
    (step1 : S1 d) (step2 : S2 d) (step3 : S3 d)
    (step4 : S4 d) (step5 : S5 d) (step6 : S6 d) :
    endGuard (sE aSource c) (sL aSource c) (VPT base c) := by
  have h3 := step3 guard4.2.1 guard4.2.2.1 guard4.2.2.2.1
    (step2 guard4.2.2.2.2.2 step1)
  have h4 := step4 guard4.2.2.2.2.1
  have coverage := (S7 d.Ed d.Ld d.Vd d.O d.T d.D0 rankEarly h3 h4 step5
    step6.1 step6.2.1 step6.2.2.1 step6.2.2.2).1
  have coverageAdd : d.Ed.toAddMonoidHom.ker.map d.Ld.toAddMonoidHom =
      d.Vd.toAddMonoidHom.ker ⊓ d.O.toAddMonoidHom.ker := by
    exact congrArg Submodule.toAddSubgroup coverage
  exact typed_design_to_endGuard_complete c base aSource bSource terminal bTyped aTyped
    degree T hT valid geometry geometryBase
    d.sourceCoordinates d.earlyCoordinates d.slotCoordinates
    d.equationCoordinates d.Ed.toAddMonoidHom d.Ld.toAddMonoidHom
    d.Vd.toAddMonoidHom d.O.toAddMonoidHom slotSectionInjective
    record.EarlyDictionary record.RecordDictionary equations.EquationDictionary
    coverageAdd

#print axioms design_to_endGuard_complete
#print axioms typed_homogeneous_complete
#print axioms typed_design_to_endGuard_complete
#print axioms Toy.section_injective
#print axioms Toy.completeness
#print axioms Toy.coverage
#print axioms Toy.joint_instance
#print axioms Toy.nontrivial
#print axioms Toy.old_dictionary_impossible
#print axioms Toy.bad_complete
#print axioms Toy.bad_record
#print axioms Toy.bad_remaining
#print axioms Toy.bad_coverage
#print axioms Toy.bad_endGuard
#print axioms rankNullityOn
#print axioms S7
#print axioms end_guard_from_design
end Link
end PTOP.EndLink
