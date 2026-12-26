import Cost.Trie
import Cost.Fibre
import Cost.Check
import P6.Win
import P7.Spend
import P10.Sequential

/-!
# End-to-end cost-instrumented Aspis V2 extractor and soundness wiring

Composes all stages in `CostM`:
1. Binary-trie indexing of the `q`-entry oracle log (`buildLogTrieM`).
2. Merkle leaf recovery for `C1`, `C2`, and `folded` (`recoverLeavesM`).
3. Concrete `M`/`F5`/`G10` fibre geometry and `N = 2^21` support scan (`filterFibresM`).
4. `256 × 364` base-field matrix assembly (`assembleM`).
5. Array-materialised dense Gauss-Jordan elimination over `M` (`solveM`).
6. Witness readout and row unpermutation (`readWitnessM`).
7. Full `Payment.relation` verification over `M` (`checkWitnessM`).

Proves exact output equality with `V2.Dense.run`, `V2.Sound.RO.Metered.recover`,
and `V2.Sound.IOP.extract`, proves closed-form `OpCost` bounds tied directly to
the V2 parameters `(N = 2^21, queries = 21, base_cols = 27, mid = 256, log_size = q)`,
and wires the costed extractor into both the grouped-RO (`P6/Win.lean`) and
byte-string-RO (`P10/Sequential.lean`) soundness theorems, including the payment
conservation consequence (`P7/Spend.lean`).
-/

namespace V2.Cost

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost.CostM
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- Core cost-instrumented extractor after Merkle leaf recovery:
scans up to `N = 2^21` fibres, assembles the `256 × 364` system over `M`,
eliminates over `M`, unpacks the `27 × 1024` witness, and verifies `Payment.relation`. -/
def extractCoreM (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (s : Payment.Statement) (scan : Scan) :
    CostM (Option (Witness M)) := do
  let picked ← filterFibresM tableA tableB inp scan
  tickCmp 1
  if h : picked.length = 256 then do
    let aug ← assembleM
      (fun u => (fibreGeomM tableA tableB u).val.lineNode)
      (fun u => (fibreGeomM tableA tableB u).val.circleSc)
      inp.baseWord (Dense.indices picked h)
    let sol ← solveM aug Dense.order
    match sol with
    | none => CostM.pure none
    | some N => do
      let w ← readWitnessM Payment.perm N
      let ok ← checkWitnessM s w
      CostM.pure (if ok then some w else none)
  else
    CostM.pure none

/-- Closed-form worst-case cost bound for `extractCoreM` (all stages after trie lookup). -/
def coreCost : OpCost :=
  filterFibresCost + OpCost.ofCmp 1 + assembleCost + solveCost + readWitnessCost + checkWitnessCost

theorem extractCoreM_cost_le (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (inp : ConcreteInput) (s : Payment.Statement) (scan : Scan) :
    (extractCoreM tableA tableB inp s scan).cost ≤ coreCost := by
  unfold extractCoreM
  simp only [bind_cost, tickCmp]
  have hf := filterFibresM_cost_le tableA tableB inp scan
  have hrest :
      (if h : (filterFibresM tableA tableB inp scan).val.length = 256 then
        (do
          let aug ← assembleM (fun u => (fibreGeomM tableA tableB u).val.lineNode)
            (fun u => (fibreGeomM tableA tableB u).val.circleSc)
            inp.baseWord (Dense.indices (filterFibresM tableA tableB inp scan).val h)
          let sol ← solveM aug Dense.order
          match sol with
          | none => CostM.pure none
          | some N => do
            let w ← readWitnessM Payment.perm N
            let ok ← checkWitnessM s w
            CostM.pure (if ok then some w else none))
      else CostM.pure none).cost ≤
      assembleCost + solveCost + readWitnessCost + checkWitnessCost := by
    split
    · rename_i h
      simp only [bind_cost]
      have ha := assembleM_cost (fun u => (fibreGeomM tableA tableB u).val.lineNode)
        (fun u => (fibreGeomM tableA tableB u).val.circleSc)
        inp.baseWord (Dense.indices _ h)
      have hs := solveM_order_cost_le
        (assembleM (fun u => (fibreGeomM tableA tableB u).val.lineNode)
          (fun u => (fibreGeomM tableA tableB u).val.circleSc)
          inp.baseWord (Dense.indices _ h)).val
      have hm_all : ∀ (sol : Option (Dense.Aug M)),
          (match sol with
          | none => CostM.pure none
          | some N => do
            let w ← readWitnessM Payment.perm N
            let ok ← checkWitnessM s w
            CostM.pure (if ok then some w else none)).cost ≤
          readWitnessCost + checkWitnessCost := by
        intro sol
        cases sol with
        | none => exact OpCost.zero_le _
        | some N =>
          simp only [bind_cost, mk_pure_cost, OpCost.add_zero, readWitnessM_cost]
          exact OpCost.add_le_add (OpCost.le_refl _) (checkWitnessM_cost_le s _)
      have hm := hm_all
        (solveM
          (assembleM (fun u => (fibreGeomM tableA tableB u).val.lineNode)
            (fun u => (fibreGeomM tableA tableB u).val.circleSc)
            inp.baseWord (Dense.indices _ h)).val Dense.order).val
      have h1 := OpCost.add_le_add ha (OpCost.add_le_add hs hm)
      refine OpCost.le_trans h1 (OpCost.le_refl _ |>.trans_eq ?_)
      simp only [OpCost.add_assoc]
    · exact OpCost.zero_le _
  have htot := OpCost.add_le_add hf (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 1)) hrest)
  refine OpCost.le_trans htot (OpCost.le_refl _ |>.trans_eq ?_)
  simp only [coreCost, OpCost.add_assoc]

/-- Concrete leaf decoder producing `M`, `F5`, and `G10` tuples from payloads `P`. -/
structure ConcreteLayout (P : Type) where
  c1   : P → Lane → (Fin 27 → M) × F5
  c2   : P → Lane → Fin 2 → F5
  fold : P → Lane → G10

/-- Compatibility of `ConcreteLayout P` with an abstract `RO.Layout M F G P`. -/
structure LayoutMatches {P : Type} (layout : Layout M F G P) (cl : ConcreteLayout P) : Prop where
  c1_base : ∀ p a j, (cl.c1 p a).1 j = (layout.c1 p a).1 j
  c1_mask : ∀ p a, ((cl.c1 p a).2).toF = (layout.c1 p a).2
  c2_eq   : ∀ p a j, (cl.c2 p a j).toF = layout.c2 p a j
  fold_eq : ∀ p a, (cl.fold p a).toG = layout.fold p a

/-- Build a `ConcreteInput` from recovered leaves and concrete coins/final message. -/
def mkConcreteInput {P : Type} (cl : ConcreteLayout P) (leaves : Leaves P)
    (finalCoeff : Tail → G10) (gCoeff : Fin 29 → G10) (alpha0 alpha1 : G10) : ConcreteInput where
  baseWord c := (cl.c1 (leaves.first c.1) c.2).1
  maskWord c := (cl.c1 (leaves.first c.1) c.2).2
  helperWord c := cl.c2 (leaves.second c.1) c.2
  Vword u := cl.fold (leaves.folded u.1) u.2
  finalCoeff := finalCoeff
  gCoeff := gCoeff
  alpha0 := alpha0
  alpha1 := alpha1

/-- Computable Merkle path specification (no noncomputable field instances). -/
structure PathSpec (P : Type) where
  zero         : P
  path         : Line₁ → List Bool
  foldedPath   : Line₂ → List Bool
  height       : ∀ i, (path i).length = 21
  foldedHeight : ∀ i, (foldedPath i).length = 21

/-- Forget the field decoders of `RO.Layout` to obtain a computable `PathSpec`. -/
def PathSpec.ofLayout {B E K P : Type} [Field B] [Field E] [Field K]
    (layout : Layout B E K P) : PathSpec P where
  zero := layout.zero
  path := layout.path
  foldedPath := layout.foldedPath
  height := layout.height
  foldedHeight := layout.foldedHeight

/-- Computable Merkle leaf recovery from a shared binary trie using `PathSpec`. -/
def recoverLeavesSpecM {P X : Type} (ps : PathSpec P)
    (t : Trie (ℕ × Key P)) (roots : Roots P X) : CostM (Leaves P) := do
  let first ← gridM fun i : Line₁ => trieLeafM t roots.first ps.zero (ps.path i)
  let second ← gridM fun i : Line₁ => trieLeafM t roots.second ps.zero (ps.path i)
  let folded ← tabM fun i : Line₂ => trieLeafM t roots.folded ps.zero (ps.foldedPath i)
  CostM.pure ⟨first, second, folded⟩

/-- Computable trie build + full Merkle leaf recovery using `PathSpec`. -/
def indexAndRecoverSpecM {P X : Type} (ps : PathSpec P)
    (l : Log P X) (roots : Roots P X) : CostM (Leaves P) := do
  let t ← buildLogTrieM l
  recoverLeavesSpecM ps t roots

theorem recoverLeavesSpecM_cost_le {P X : Type} (ps : PathSpec P)
    (t : Trie (ℕ × Key P)) (roots : Roots P X) :
    (recoverLeavesSpecM ps t roots).cost ≤ recoverLeavesCost := by
  have h1 (i : Line₁) :
      (trieLeafM t roots.first ps.zero (ps.path i)).cost ≤ 22 • lookupBeforeCost := by
    simp only [trieLeafM, bind_cost, mk_pure_cost, OpCost.add_zero]
    simpa only [ps.height i] using
      trieDescendM_cost_le t roots.first.pre.length roots.first.digest (ps.path i)
  have h2 (i : Line₁) :
      (trieLeafM t roots.second ps.zero (ps.path i)).cost ≤ 22 • lookupBeforeCost := by
    simp only [trieLeafM, bind_cost, mk_pure_cost, OpCost.add_zero]
    simpa only [ps.height i] using
      trieDescendM_cost_le t roots.second.pre.length roots.second.digest (ps.path i)
  have h3 (i : Line₂) :
      (trieLeafM t roots.folded ps.zero (ps.foldedPath i)).cost ≤ 22 • lookupBeforeCost := by
    simp only [trieLeafM, bind_cost, mk_pure_cost, OpCost.add_zero]
    simpa only [ps.foldedHeight i] using
      trieDescendM_cost_le t roots.folded.pre.length roots.folded.digest (ps.foldedPath i)
  rw [recoverLeavesSpecM, bind_cost, bind_cost, bind_cost, mk_pure_cost, OpCost.add_zero]
  have g1 := gridM_cost_le_const (fun i : Line₁ => trieLeafM t roots.first ps.zero (ps.path i)) h1
  have g2 := gridM_cost_le_const (fun i : Line₁ => trieLeafM t roots.second ps.zero (ps.path i)) h2
  have g3 : (tabM fun i : Line₂ => trieLeafM t roots.folded ps.zero (ps.foldedPath i)).cost ≤
      524288 • (22 • lookupBeforeCost) := by
    rw [tabM_cost]
    exact sumFin_le_const h3
  have hsum := OpCost.add_le_add g1 (OpCost.add_le_add g2 g3)
  refine OpCost.le_trans hsum (OpCost.le_refl _ |>.trans_eq ?_)
  simp only [recoverLeavesCost, OpCost.add_smul, OpCost.add_assoc]

theorem indexAndRecoverSpecM_cost_le {P X : Type} (ps : PathSpec P)
    (l : Log P X) (roots : Roots P X) :
    (indexAndRecoverSpecM ps l roots).cost ≤ l.length • indexEntryCost + recoverLeavesCost := by
  rw [indexAndRecoverSpecM, bind_cost, buildLogTrieM_cost]
  exact OpCost.add_le_add (OpCost.le_refl _) (recoverLeavesSpecM_cost_le ps _ roots)

theorem indexAndRecoverSpecM_ofLayout {B E K P X : Type} [Field B] [Field E] [Field K]
    (layout : Layout B E K P) (l : Log P X) (roots : Roots P X) :
    indexAndRecoverSpecM (PathSpec.ofLayout layout) l roots = indexAndRecoverM layout l roots :=
  rfl

/-- Full end-to-end computable cost-instrumented V2 extractor on a grouped RO log `l` of
length `q`: indexes `l` into a 256-bit binary trie, recovers all `2*2^21 + 2^19` Merkle
leaves, and runs `extractCoreM`. Depends on no noncomputable instances. -/
def extractCostM {P X : Type} (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (ps : PathSpec P) (cl : ConcreteLayout P)
    (l : Log P X) (roots : Roots P X)
    (finalCoeff : Tail → G10) (gCoeff : Fin 29 → G10) (alpha0 alpha1 : G10)
    (s : Payment.Statement) (scan : Scan) : CostM (Option (Witness M)) := do
  let leaves ← indexAndRecoverSpecM ps l roots
  let inp := mkConcreteInput cl leaves finalCoeff gCoeff alpha0 alpha1
  extractCoreM tableA tableB inp s scan

/-- Per-acceptance cost bound (independent of oracle-log length `q`). -/
def perAcceptanceCost : OpCost := recoverLeavesCost + coreCost

/-- Closed-form upper bound on `extractCostM` as a function of log size `q = l.length`
and the actual V2 parameters (`N = 2^21`, `21` queries, `27` base / `30` total columns,
`256 × 364` matrix). -/
theorem extractCostM_bound {P X : Type} (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (ps : PathSpec P) (cl : ConcreteLayout P)
    (l : Log P X) (roots : Roots P X)
    (finalCoeff : Tail → G10) (gCoeff : Fin 29 → G10) (alpha0 alpha1 : G10)
    (s : Payment.Statement) (scan : Scan) :
    (extractCostM tableA tableB ps cl l roots finalCoeff gCoeff alpha0 alpha1 s scan).cost ≤
      l.length • indexEntryCost + perAcceptanceCost := by
  rw [extractCostM, bind_cost]
  have h1 := indexAndRecoverSpecM_cost_le ps l roots
  have h2 := extractCoreM_cost_le tableA tableB
    (mkConcreteInput cl (indexAndRecoverSpecM ps l roots).val finalCoeff gCoeff alpha0 alpha1) s scan
  have htot := OpCost.add_le_add h1 h2
  refine OpCost.le_trans htot (OpCost.le_refl _ |>.trans_eq ?_)
  simp only [perAcceptanceCost, OpCost.add_assoc]

/-! ### Exact closed-form numerical identities (kernel-checked, no `native_decide`) -/

theorem indexEntryCost_exact :
    indexEntryCost = ⟨0, 0, 0, 256, 1, 256⟩ ∧ indexEntryCost.total = 513 := by
  exact ⟨rfl, rfl⟩

theorem recoverLeavesCost_exact :
    recoverLeavesCost = ⟨0, 0, 0, 26678919168, 26678919168, 26575110144⟩ ∧
    recoverLeavesCost.total = 79932948480 := by
  exact ⟨rfl, rfl⟩

theorem coreCost_exact :
    coreCost = ⟨6880682496, 6712914432, 12583168, 44267903, 888027760, 0⟩ ∧
    coreCost.fieldOps = 13606180096 ∧
    coreCost.total = 14538475759 := by
  exact ⟨rfl, rfl, rfl⟩

theorem perAcceptanceCost_exact :
    perAcceptanceCost = ⟨6880682496, 6712914432, 12583168, 26723187071, 27566946928, 26575110144⟩ ∧
    perAcceptanceCost.fieldOps = 13606180096 ∧
    perAcceptanceCost.total = 94471424239 := by
  exact ⟨rfl, rfl, rfl⟩

theorem perAcceptanceCost_lt_pow37 : perAcceptanceCost.total < 2 ^ 37 := by
  rw [perAcceptanceCost_exact.2.2]; decide

theorem perAcceptanceCost_lt_pow38 : perAcceptanceCost.total < 2 ^ 38 := by
  rw [perAcceptanceCost_exact.2.2]; decide

theorem extractCostM_total_bound {P X : Type} (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (ps : PathSpec P) (cl : ConcreteLayout P)
    (l : Log P X) (roots : Roots P X)
    (finalCoeff : Tail → G10) (gCoeff : Fin 29 → G10) (alpha0 alpha1 : G10)
    (s : Payment.Statement) (scan : Scan) :
    (extractCostM tableA tableB ps cl l roots finalCoeff gCoeff alpha0 alpha1 s scan).cost.total ≤
      513 * l.length + 94471424239 := by
  have h := OpCost.total_le_of_le
    (extractCostM_bound tableA tableB ps cl l roots finalCoeff gCoeff alpha0 alpha1 s scan)
  rw [OpCost.total_add, OpCost.total_smul, indexEntryCost_exact.2, perAcceptanceCost_exact.2.2,
    Nat.mul_comm] at h
  exact h

/-! ### Exact output equivalence with `V2.Dense.run`, `Metered.recover`, and `IOP.extract` -/

private theorem extractCoreM_eq_dense_run_of {D : Geometry M F G}
    {tableA : Fin 2048 → PointM} {tableB : Fin 1024 → PointM}
    (hG : RealizesGeometry D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) (s : Payment.Statement) (scan : Scan)
    (d : Dense.Data M G)
    (hA : Dense.Agreement D Record.excluded T w Payment.perm (Payment.relation s D) d) :
    (extractCoreM tableA tableB inp s scan).val = (Dense.run d scan).1 := by
  have hpred : (fun u => decide (u ∈ support D Record.excluded T w)) = d.good := by
    funext u
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (hA.good u).symm
  have hpick : (filterFibresM tableA tableB inp scan).val = (scan.order.filter d.good).take 256 := by
    rw [filterFibresM_eq_filter hG hI scan, hpred]
  rw [extractCoreM, Dense.run]
  dsimp only
  simp only [bind_val, tickCmp]
  generalize (scan.order.filter d.good).take 256 = picked at hpick ⊢
  rw [hpick]
  split
  · rename_i hlen
    dsimp only
    rw [bind_val, bind_val]
    have hsys : liftAug (D.e.comp D.b)
        (assembleM (fun u => (fibreGeomM tableA tableB u).val.lineNode)
          (fun u => (fibreGeomM tableA tableB u).val.circleSc)
          inp.baseWord (Dense.indices picked hlen)).val =
        Dense.system d (Dense.indices picked hlen) :=
      assembleM_lift_eq_system hG hI hA (Dense.indices picked hlen)
    have hcalc : (Dense.calculate (Dense.system d (Dense.indices picked hlen))).1 =
        (solveM (assembleM (fun u => (fibreGeomM tableA tableB u).val.lineNode)
          (fun u => (fibreGeomM tableA tableB u).val.circleSc)
          inp.baseWord (Dense.indices picked hlen)).val Dense.order).val.map (liftAug (D.e.comp D.b)) := by
      rw [← hsys]
      exact (solveM_eq_calculate (D.e.comp D.b) _).symm
    rw [hcalc]
    generalize (solveM (assembleM (fun u => (fibreGeomM tableA tableB u).val.lineNode)
      (fun u => (fibreGeomM tableA tableB u).val.circleSc)
      inp.baseWord (Dense.indices picked hlen)).val Dense.order).val = sol
    cases sol with
    | none => rfl
    | some N =>
      simp only [Option.map_some, Option.bind_some, bind_val, mk_pure_val]
      have hread : (readWitnessM Payment.perm N).val = Dense.read d (liftAug (D.e.comp D.b) N) :=
        readWitnessM_eq_denseRead (D.e.comp D.b) d hA.down Payment.perm hA.move N
      rw [hread]
      have hchk : (checkWitnessM s (Dense.read d (liftAug (D.e.comp D.b) N))).val =
          d.check (Dense.read d (liftAug (D.e.comp D.b) N)) := by
        rw [Bool.eq_iff_iff, checkWitnessM_iff_valid D hG.b_eq, hA.check]
      rw [hchk]
  · rfl

theorem extractCoreM_eq_dense_run {D : Geometry M F G}
    {tableA : Fin 2048 → PointM} {tableB : Fin 1024 → PointM}
    (hG : RealizesGeometry D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) (s : Payment.Statement) (scan : Scan) :
    (extractCoreM tableA tableB inp s scan).val =
      (Dense.run (Dense.Metered.data D T w Payment.perm (Payment.relation s D)) scan).1 :=
  extractCoreM_eq_dense_run_of hG hI s scan
    (Dense.Metered.data D T w Payment.perm (Payment.relation s D))
    (Dense.Metered.agreement D T w Payment.perm (Payment.relation s D))

theorem extractCostM_eq_metered_recover {P X : Type}
    {D : Geometry M F G} {tableA : Fin 2048 → PointM} {tableB : Fin 1024 → PointM}
    (hG : RealizesGeometry D tableA tableB)
    {layout : Layout M F G P} {cl : ConcreteLayout P} (hL : LayoutMatches layout cl)
    {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (u : Submission D P X) (hp : Paths D Record.excluded u.w layout u.roots u.leaves l)
    (s : Payment.Statement) (hperm : u.perm = Payment.perm)
    (hair : u.air = Payment.relation s D)
    {finalCoeff : Tail → G10} {gCoeff : Fin 29 → G10} {alpha0 alpha1 : G10}
    (hfin : ∀ t, (finalCoeff t).toG = u.messages.final t)
    (hg : ∀ j, (gCoeff j).toG = (u.w .affineBatch : Coeff G) j)
    (ha0 : alpha0.toG = (u.w .fold₀ : G))
    (ha1 : alpha1.toG = (u.w .fold₁ : G))
    (scan : Scan) :
    (extractCostM tableA tableB (PathSpec.ofLayout layout) cl l u.roots
      finalCoeff gCoeff alpha0 alpha1 s scan).val =
      (RO.Metered.recover D layout scan u).1 := by
  have hleaves : (indexAndRecoverSpecM (PathSpec.ofLayout layout) l u.roots).val =
      complete layout u.roots := by
    rw [indexAndRecoverSpecM_ofLayout]
    exact indexAndRecoverM_eq_complete D Record.excluded u.w layout u.roots ok hp
  have hI : MatchesInput D (fill layout u.messages (complete layout u.roots)) u.w
      (mkConcreteInput cl (complete layout u.roots) finalCoeff gCoeff alpha0 alpha1) :=
    ⟨fun c j => hL.c1_base _ c.2 j,
     fun c => hL.c1_mask _ c.2,
     fun c j => hL.c2_eq _ c.2 j,
     fun v => hL.fold_eq _ v.2,
     hfin, hg, ha0, ha1⟩
  rw [extractCostM, bind_val, hleaves, extractCoreM_eq_dense_run hG hI s scan]
  unfold RO.Metered.recover
  dsimp only
  rw [RO.Metered.collects layout u.roots D Record.excluded u.w ok hp, hperm, hair,
    (Dense.Metered.runSpec _ scan).1]

/-! ### Wiring the cost-instrumented extractor into grouped RO and byte-string RO -/

noncomputable def concreteInputOf {D : Geometry M F G} (T : Messages M F G)
    (w : Coins D Record.excluded) : ConcreteInput where
  baseWord := T.base
  maskWord c := F5.fromF (T.mask c)
  helperWord c j := F5.fromF (T.helpers c j)
  Vword u := G10.fromG (T.V u)
  finalCoeff t := G10.fromG (T.final t)
  gCoeff j := G10.fromG ((w .affineBatch : Coeff G) j)
  alpha0 := G10.fromG (w .fold₀ : G)
  alpha1 := G10.fromG (w .fold₁ : G)

theorem matchesInput_concreteInputOf {D : Geometry M F G} (T : Messages M F G)
    (w : Coins D Record.excluded) :
    MatchesInput D T w (concreteInputOf T w) :=
  ⟨fun _ _ => rfl, fun _ => F5.toF_fromF _, fun _ _ => F5.toF_fromF _,
   fun _ => G10.toG_fromG _, fun _ => G10.toG_fromG _,
   fun _ => G10.toG_fromG _, G10.toG_fromG _, G10.toG_fromG _⟩

/-- Grouped-RO failure event for the cost-instrumented extractor `extractCostM`. -/
def costedWin {P X : Type} (D : Geometry M F G) (tableA : Fin 2048 → PointM)
    (tableB : Fin 1024 → PointM) (layout : Layout M F G P) (cl : ConcreteLayout P)
    (scan : Scan) (submit : Log P X → Submission D P X → Prop)
    (stmt : Submission D P X → Payment.Statement) (l : Log P X) : Prop :=
  ∃ u, submit l u ∧ u.perm = Payment.perm ∧ u.air = Payment.relation (stmt u) D ∧
    Paths D Record.excluded u.w layout u.roots u.leaves l ∧
    Accept D u.A Record.excluded (fill layout u.messages u.leaves) u.w ∧
    ¬ ∃ a,
      let r := extractCostM tableA tableB (PathSpec.ofLayout layout) cl l u.roots
        (fun t => G10.fromG (u.messages.final t))
        (fun j => G10.fromG ((u.w .affineBatch : Coeff G) j))
        (G10.fromG (u.w .fold₀ : G)) (G10.fromG (u.w .fold₁ : G)) (stmt u) scan
      r.val = some a ∧ Valid u.air a ∧ r.cost.total ≤ 513 * l.length + 94471424239

theorem costed_excluded {P X : Type}
    (D : Geometry M F G) (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (hG : RealizesGeometry D tableA tableB)
    (layout : Layout M F G P) (cl : ConcreteLayout P) (hL : LayoutMatches layout cl)
    (scan : Scan) (submit : Log P X → Submission D P X → Prop)
    (stmt : Submission D P X → Payment.Statement)
    (sample : Sampler (Game D Record.excluded) X) (book : Book (Game D Record.excluded) P X)
    (C : Codes D) (restore : Restoration D layout submit sample book C)
    (l : Log P X) (ok : Clean (fault (Game D Record.excluded) sample book) l) :
    ¬ costedWin D tableA tableB layout cl scan submit stmt l := by
  rintro ⟨u, hs, hperm, hair, hp, ha, hfail⟩
  obtain ⟨a, hrec, hval, _⟩ :=
    RO.Metered.same D layout scan submit sample book C restore l ok u hs hp ha
  have heq := extractCostM_eq_metered_recover hG hL ok u hp (stmt u) hperm hair
    (fun _ => G10.toG_fromG _) (fun _ => G10.toG_fromG _)
    (G10.toG_fromG _) (G10.toG_fromG _) scan
  have hcost := extractCostM_total_bound tableA tableB (PathSpec.ofLayout layout) cl l u.roots
    (fun t => G10.fromG (u.messages.final t))
    (fun j => G10.fromG ((u.w .affineBatch : Coeff G) j))
    (G10.fromG (u.w .fold₀ : G)) (G10.fromG (u.w .fold₁ : G)) (stmt u) scan
  exact hfail ⟨a, heq.trans hrec, hval, hcost⟩

/-- Grouped-RO soundness theorem with the cost-instrumented extractor `extractCostM`:
outside probability `Q * ε + J Q`, every clean accepting submission yields a
valid witness via `extractCostM` whose total elementary cost is at most
`513 * l.length + 94,471,424,239`. -/
theorem costed_transform {P X : Type} [Fintype X] [Nonempty X]
    (D : Geometry M F G) (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (hG : RealizesGeometry D tableA tableB)
    (layout : Layout M F G P) (cl : ConcreteLayout P) (hL : LayoutMatches layout cl)
    (scan : Scan) (submit : Log P X → Submission D P X → Prop)
    (stmt : Submission D P X → Payment.Statement)
    (sample : Sampler (Game D Record.excluded) X) (book : Book (Game D Record.excluded) P X)
    (C : Codes D) (restore : Restoration D layout submit sample book C)
    (bch : BCH25_Theorem_4_6 G)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * Sound.cost i ≤ ε) (policy : Policy P X) (Q : ℕ) :
    prob (event fun w => costedWin D tableA tableB layout cl scan submit stmt
      (RO.run policy Q [] w)) ≤ Q * ε + J Q :=
  RO.budget _ (local_error _ sample book b nonneg density (per_stage D bch) cap)
    policy Q (costedWin D tableA tableB layout cl scan submit stmt)
    (costed_excluded D tableA tableB hG layout cl hL scan submit stmt sample book C restore)

/-! ### Byte-string-RO soundness theorem (`P10/Sequential.lean` + `P7/Spend.lean`) -/

/-- Payment conservation and range-bound property extracted from `Payment.spend`. -/
def SpendHolds (D : Geometry M F G) (p : Payment.Public) (y : Witness M) : Prop :=
  ∃ input paid change : M, input.val < 2 ^ 30 ∧ paid.val < 2 ^ 30 ∧ change.val < 2 ^ 30 ∧
    Payment.cell (Payment.ordered D y) 44 6 = algebraMap M F input ∧
    Payment.cell (Payment.ordered D y) 508 6 = algebraMap M F change ∧
    (p.toStatement.transfer = true →
      Payment.cell (Payment.ordered D y) 460 6 = algebraMap M F paid) ∧
    (p.toStatement.transfer = false → paid = p.toStatement.amount ∧ 0 < paid.val) ∧
    input.val = paid.val + change.val + p.toStatement.fee.val

/-- Byte-string-RO failure event for the cost-instrumented extractor `extractCostM`
with both the closed-form cost bound `513 * Q + 94,471,424,239` and the economic
spend predicate `SpendHolds`. -/
def costedWireFailure (u : Exchange.User) (e : Fin orderF ≃ F)
    (D : Geometry M F G) (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Exchange.Bytes) (cl : ConcreteLayout Exchange.Bytes)
    (p : Payment.Public) (env : Exchange.Strict.Run.Envelope) (scan : Scan)
    (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate p = some p.toStatement ∧
  ∃ (l : List (Fin Q)) (log : Exchange.Strict.Run.Recorded z e l)
    (success : ∀ i, (Exchange.Strict.Run.Online.readCoins e D packing z log i).isSome)
    (leaves : Leaves Exchange.Bytes) (x claims : Exchange.Bytes)
    (stops : Exchange.Strict.Sequential.Stops),
    Exchange.Strict.Run.Online.accepted e D packing layout z log success leaves p env x claims stops ∧
    let a := Exchange.Strict.Run.Online.attempt e D packing z log success leaves
    ¬ ∃ (glog : Log Exchange.Bytes (Raw (v2 e)))
        (v : Exchange.Lift e u Q z glog) (y : Witness M),
      let sub := Exchange.Strict.submission D (Exchange.Strict.Sequential.claim D layout z a) v p.toStatement
      let r := extractCostM tableA tableB (PathSpec.ofLayout layout) cl glog sub.roots
        (fun t => G10.fromG (sub.messages.final t))
        (fun j => G10.fromG ((sub.w .affineBatch : Coeff G) j))
        (G10.fromG (sub.w .fold₀ : G)) (G10.fromG (sub.w .fold₁ : G)) p.toStatement scan
      r.val = some y ∧ Valid (Payment.relation p.toStatement D) y ∧
      r.cost.total ≤ 513 * Q + 94471424239 ∧ SpendHolds D p y

theorem costed_byteOracle (u : Exchange.User) (e : Fin orderF ≃ F)
    (D : Geometry M F G) (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (hG : RealizesGeometry D tableA tableB)
    (packing : Packing (v2 e) (Game D Record.excluded))
    (layout : Layout M F G Exchange.Bytes) (cl : ConcreteLayout Exchange.Bytes)
    (hL : LayoutMatches layout cl)
    (p : Payment.Public) (env : Exchange.Strict.Run.Envelope) (scan : Scan)
    (hp : Exchange.Strict.Run.Paths layout) (C₀ : Codes D)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => costedWireFailure u e D tableA tableB packing layout cl p env scan Q
      (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  let pack := Exchange.Strict.Run.inRounds e D packing
  let sample := grouped (v2 e) (Game D Record.excluded) pack
  let reader := Exchange.readPrefix D layout sample Exchange.Payload.decode
    (Exchange.Strict.Sequential.aux D layout p.toStatement C₀ pack)
  let bk := Exchange.book D C₀ reader
  refine ⟨le_trans (prob_mono ?_) (Exchange.reduction e u D pack bk bch Q),
    factor_small, factor_read⟩
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨glog, ⟨v⟩, ok⟩
  obtain ⟨hval, l, log, succ, leaves, x, claims, stops, ⟨hparse, ⟨perm, c₁, c₂, vf, hnodes⟩, _, _, hacc⟩, hmiss⟩ := hy
  let a := Exchange.Strict.Run.Online.attempt e D packing (Exchange.byteRun u Q [] y) log succ leaves
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hparse
  have hread : Exchange.Strict.Sequential.readsProof e D layout pack (Exchange.byteRun u Q [] y) a :=
    Exchange.Strict.Run.read e D pack layout _ a (Exchange.Strict.Run.orderSpec e D packing)
      (Exchange.Strict.Run.Online.execution e D packing _ log succ leaves) x claims _ stops d hd
  have hop : Exchange.Strict.opened D layout (Exchange.byteRun u Q [] y)
      (Exchange.Strict.Sequential.claim D layout (Exchange.byteRun u Q [] y) a) :=
    Exchange.Strict.Run.openings D layout _ a hp hnodes
  let sub := Exchange.Strict.submission D
    (Exchange.Strict.Sequential.claim D layout (Exchange.byteRun u Q [] y) a) v p.toStatement
  have hsub : Exchange.Strict.Sequential.submissions u e D layout pack p Q glog sub :=
    ⟨Exchange.byteRun u Q [] y, v, a, hread, rfl⟩
  have hpaths : Paths D Record.excluded sub.w layout sub.roots sub.leaves glog :=
    Exchange.Strict.paths D pack layout p
      (Exchange.Strict.Sequential.claim D layout (Exchange.byteRun u Q [] y) a) v hread.1 hop
  have hrest := Exchange.Strict.Sequential.restore u e D layout pack p C₀ Q
  obtain ⟨w, hrec, hvalid, _⟩ :=
    RO.Metered.same D layout scan _ sample bk C₀ hrest glog ok sub hsub hpaths hacc
  have heq := extractCostM_eq_metered_recover hG hL ok sub hpaths p.toStatement rfl rfl
    (fun _ => G10.toG_fromG _) (fun _ => G10.toG_fromG _)
    (G10.toG_fromG _) (G10.toG_fromG _) scan
  have hlen : glog.length ≤ Q := by
    rw [← v.groupedLog]
    exact Exchange.size _ v.calls Q
  have hcost : (extractCostM tableA tableB (PathSpec.ofLayout layout) cl glog sub.roots
      (fun t => G10.fromG (sub.messages.final t))
      (fun j => G10.fromG ((sub.w .affineBatch : Coeff G) j))
      (G10.fromG (sub.w .fold₀ : G)) (G10.fromG (sub.w .fold₁ : G)) p.toStatement scan).cost.total ≤
      513 * Q + 94471424239 :=
    (extractCostM_total_bound tableA tableB (PathSpec.ofLayout layout) cl glog sub.roots
      (fun t => G10.fromG (sub.messages.final t))
      (fun j => G10.fromG ((sub.w .affineBatch : Coeff G) j))
      (G10.fromG (sub.w .fold₀ : G)) (G10.fromG (sub.w .fold₁ : G)) p.toStatement scan).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 513 hlen) _)
  have hspend : SpendHolds D p w := Payment.spend D w p hval hvalid
  exact hmiss ⟨glog, v, w, heq.trans hrec, hvalid, hcost, hspend⟩

#print axioms extractCoreM_cost_le
#print axioms extractCostM_bound
#print axioms extractCostM_total_bound
#print axioms perAcceptanceCost_exact
#print axioms perAcceptanceCost_lt_pow37
#print axioms extractCoreM_eq_dense_run
#print axioms extractCostM_eq_metered_recover
#print axioms costed_excluded
#print axioms costed_transform
#print axioms costed_byteOracle

end V2.Cost
