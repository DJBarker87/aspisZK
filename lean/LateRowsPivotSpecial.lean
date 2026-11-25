import LateRowsPivot
import LateRows

/-! The pivot-parametric late-row assembly specialised to the all-false pivot is the
existing assembly: equalities of every pivot-dependent definition, and the existing
completeness theorem recovered from the pivot theorem. Source helper statements only;
nothing here is attached to the implementation. -/
set_option quotPrecheck false
noncomputable section
open scoped BigOperators
namespace PTOP.LateRowsPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows
attribute [local instance] Classical.propDecidable
attribute [local semireducible] PTOP.LateRows.balanced PTOP.LateRows.balanceColumns
  PTOP.LateRows.lateMap PTOP.LateRows.columnRecord PTOP.LateRows.fullRecord
  PTOP.LateRows.fullU PTOP.LateRows.fullM PTOP.LateRows.fullOffset PTOP.LateRows.fullL
  PTOP.LateRows.fullN PTOP.LateRows.sourceColumns
  balancedAt balanceColumnsAt lateMap columnRecord fullRecord fullU fullM fullOffset fullL fullN
  sourceColumns

variable {F : Type*} [Field F] {E : Type*} [Field E] {n m nq : ℕ} {Ch : Type*}
variable (order : Fin (4*(4*m)) ≃ (Fin n → Bool))
  (first : Fin 56 → Fin (4*(4*m))) (inactive : Finset (Fin n → Bool))
  (alpha : Fin n → F) (shift : Fin 2 → List F → List F)
  (zx zy : Fin 2 → F) (h : F →+* E) (gamma kappa alpha0 alpha1 : E)
  (node : ℕ → E) (queries : Fin nq → ℕ) (cx cy : Fin nq → F)
  (nodes : Fin 28 → F) (w : Fin 29 → List F → F)

theorem functionals_false :
    functionals order first (fun _ => false) inactive alpha shift zx zy =
      PTOP.LateRows.functionals order first inactive alpha shift zx zy := by
  unfold functionals PTOP.LateRows.functionals
  rw [inactiveLAt_false]
  rfl

theorem lateMap_false :
    lateMap (F := F) (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive alpha shift zx zy h gamma
      kappa alpha0 alpha1 node queries cx cy =
    PTOP.LateRows.lateMap order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy := by
  unfold lateMap PTOP.LateRows.lateMap
  rw [inactiveLAt_false, functionals_false]
  rfl

theorem columnRecord_false :
    columnRecord (F := F) (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive alpha shift zx zy h gamma
      kappa alpha0 alpha1 node queries cx cy nodes w =
    PTOP.LateRows.columnRecord order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w := by
  refine AddMonoidHom.ext fun C => ?_
  have hl := congrArg (fun f => f C) (lateMap_false (F := F) (E := E) (m := m) (nq := nq) order first inactive alpha
    shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy)
  exact Prod.ext rfl hl

theorem fullRecord_false (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F) :
    fullRecord (F := F) (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive alpha shift zx zy h gamma
      kappa alpha0 alpha1 node queries cx cy nodes w terminal c eta =
    PTOP.LateRows.fullRecord order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w terminal c eta := by
  funext C
  unfold fullRecord PTOP.LateRows.fullRecord
  rw [lateMap_false]
  rfl

theorem fullU_false :
    fullU (F := F) (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive alpha shift zx zy h gamma
      kappa alpha0 alpha1 node queries cx cy nodes w =
    PTOP.LateRows.fullU order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w := by
  unfold fullU PTOP.LateRows.fullU
  rw [columnRecord_false, balanceColumnsAt_false]
  rfl


variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (lx ly : Fin nq → E)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F) (c : Ch) (eta : F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n) (b0 : Columns F n)

theorem fullE_false :
    fullE (F := F) (n := n) order first (fun _ => false) inactive alpha nodes w aSource =
    PTOP.LateRows.fullE order first inactive alpha nodes w aSource := by
  unfold fullE PTOP.LateRows.fullE
  rw [balanceColumnsAt_false]
  rfl

theorem sourceColumns_false (a : A) (b : B) :
    sourceColumns (fun _ => false) inactive aSource bSource b0 a b =
      PTOP.LateRows.sourceColumns inactive aSource bSource b0 a b := by
  unfold sourceColumns PTOP.LateRows.sourceColumns
  rw [balanceColumnsAt_false]

theorem fullL_false :
    fullL (F := F) (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive alpha shift zx zy h gamma
      kappa alpha0 alpha1 node queries cx cy nodes w aSource =
    PTOP.LateRows.fullL order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w aSource := by
  unfold fullL PTOP.LateRows.fullL
  rw [columnRecord_false, balanceColumnsAt_false]
  rfl

theorem fullM_val_false (b : B) :
    (fullM (F := F) (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive alpha shift zx zy h gamma
      kappa alpha0 alpha1 node queries cx cy nodes w bSource b).val =
    (PTOP.LateRows.fullM order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w bSource b).val := by
  unfold fullM PTOP.LateRows.fullM
  rw [fullU_false]

theorem surjective_rangeRestrict_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] {B' : Type*}
    [AddCommGroup B'] (f g : G →+ H) (hfg : f = g) (b : B' →+ G) :
    Function.Surjective (f.rangeRestrict.comp b) ↔ Function.Surjective (g.rangeRestrict.comp b) := by
  subst hfg; exact Iff.rfl

theorem fullM_surjective_false :
    Function.Surjective (fullM (F := F) (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive alpha shift
      zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w bSource) ↔
    Function.Surjective (PTOP.LateRows.fullM order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node
      queries cx cy nodes w bSource) := by
  unfold fullM PTOP.LateRows.fullM
  exact surjective_rangeRestrict_congr _ _ (fullU_false order first inactive alpha shift zx zy h gamma kappa alpha0
    alpha1 node queries cx cy nodes w) bSource

theorem fullOffset_val_false :
    (fullOffset (F := F) (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive alpha shift zx zy h gamma
      kappa alpha0 alpha1 node queries cx cy nodes w b0).val =
    (PTOP.LateRows.fullOffset order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w b0).val := by
  exact congrArg (fun f => f b0) (fullU_false (F := F) (E := E) (m := m) (nq := nq) order first inactive alpha
    shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy nodes w)

theorem fullN_false (b : B) :
    fullN (F := F) (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive alpha shift zx zy h gamma
      kappa alpha0 alpha1 node queries cx cy nodes w terminal c eta bSource b0 b =
    PTOP.LateRows.fullN order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
      nodes w terminal c eta bSource b0 b := by
  unfold fullN PTOP.LateRows.fullN
  rw [balanceColumnsAt_false, fullRecord_false]
  rfl


/-- The existing `PTOP.LateRows.full_complete` conclusion, derived from the pivot theorem at the
all-false pivot (the existing hypothesis `hzero` is exactly `pivot ∉ inactive` there). -/
theorem full_complete_of_pivot (hzero : (fun _ => false) ∉ inactive)
    (geometry : ∀ i s, node (4*(queries i/4)+s.val) = (![lx i,-lx i,-ly i,ly i] : Vec E 4) s)
    (circleNode : ∀ i, cheb (h (cx i))=node (queries i))
    (lineCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (hcx : ∀ i, h (cx i) ≠ 0) (hcy : ∀ i, h (cy i) ≠ 0)
    (hlx : ∀ i, lx i ≠ 0) (hly : ∀ i, ly i ≠ 0)
    (hlz : ∀ i, cheb (lx i) ≠ 0) (h2 : (2:E) ≠ 0) (h4 : (4:E) ≠ 0)
    (nodesInjective : Function.Injective nodes)
    (degree : ∀ (a : A) (b : B), Degree27 n alpha
      (oracle w (PTOP.LateRows.extraCoefficients order first) shift terminal c eta
        (PTOP.LateRows.sourceColumns inactive aSource bSource b0 a b)))
    (cubeZero : ∀ (a : A) (b : B), cube n (fun x => terminal
      ((traceClaims (row25 (PTOP.LateRows.extraCoefficients order first) shift x
        (PTOP.LateRows.sourceColumns inactive aSource bSource b0 a b))).1) x c) = 0)
    (a : A) (b : B) :
    PTOP.LateRows.fullVP (n:=n) (m:=m) (nq:=nq) alpha w h gamma
      (fun j => ∑ i : Fin 7, kappa^(Fin.val i) * h (PTOP.LateRows.rawVector order
        (PTOP.LateRows.functionals order first inactive alpha shift zx zy i) j))
      alpha0 alpha1 kappa queries cx cy lx ly
      ((((earlyE (canonicalEncode nodes) alpha w (PTOP.LateRows.extraCoefficients order first)).comp
          ((PTOP.LateRows.balanceColumns inactive).comp aSource)).prod
        (PTOP.LateRows.fullL order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
          nodes w aSource)) a +
       PTOP.LateRows.fullN order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
          nodes w terminal c eta bSource b0 b) =
    PTOP.LateRows.fullRhs (n:=n) (m:=m) (nq:=nq) alpha w h gamma
      (fun j => ∑ i : Fin 7, kappa^(Fin.val i) * h (PTOP.LateRows.rawVector order
        (PTOP.LateRows.functionals order first inactive alpha shift zx zy i) j))
      alpha0 alpha1 kappa queries cx cy lx ly terminal c eta
      ((PTOP.LateRows.fullM order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
          nodes w bSource b).val +
       (PTOP.LateRows.fullOffset order first inactive alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy
          nodes w b0).val) := by
  have key := PTOP.LateRowsPivot.full_complete (E := E) (m := m) (nq := nq) order first (fun _ => false) inactive
    alpha shift zx zy h gamma kappa alpha0 alpha1 node queries cx cy lx ly nodes w terminal c eta aSource bSource b0
    hzero geometry circleNode lineCircle hcx hcy hlx hly hlz h2 h4 nodesInjective
    (fun a b => by rw [sourceColumns_false]; exact degree a b)
    (fun a b => by rw [sourceColumns_false]; exact cubeZero a b) a b
  simp only [functionals_false, fullL_false, fullN_false, balanceColumnsAt_false, fullM_val_false,
    fullOffset_val_false] at key
  exact key

end PTOP.LateRowsPivot
#print axioms PTOP.LateRowsPivot.functionals_false
#print axioms PTOP.LateRowsPivot.lateMap_false
#print axioms PTOP.LateRowsPivot.columnRecord_false
#print axioms PTOP.LateRowsPivot.fullRecord_false
#print axioms PTOP.LateRowsPivot.fullU_false
#print axioms PTOP.LateRowsPivot.sourceColumns_false
#print axioms PTOP.LateRowsPivot.fullL_false
#print axioms PTOP.LateRowsPivot.fullM_val_false
#print axioms PTOP.LateRowsPivot.fullOffset_val_false
#print axioms PTOP.LateRowsPivot.fullN_false
#print axioms PTOP.LateRowsPivot.full_complete_of_pivot
#print axioms PTOP.LateRowsPivot.fullE_false
#print axioms PTOP.LateRowsPivot.fullM_surjective_false
