import nkmodel.Degree
import model.Bridge.Ordered

/-!
# Split-Key IOP Strategy, Tables, and Ordered Soundness (`V2-PIN-8` / `NKSPLIT`)

Instantiates the V2 IOP registration and ordered-query soundness theorem for the
139-link split-key AIR (`completeAirNK`, `linksNK`, `copiesNK`, `baseNK`):

1. `endpointNK`, `answersAtNK`, `booleanTotalNK`: terminal endpoint law, masked
   evaluation identity, and Boolean-cube sumcheck total identity for `completeAirNK`.
2. `fixedStrategyNK` & `tablesNK`: registers `copiesNK s D C₀ T.base` at `.copy`
   (using `copyTestsNK` / `capturesNK` / `logUpNK`) and `completeAirNK s D` at
   all remaining stages.
3. `OrderedTablesNK` & `ordered_sound_nk`: from any ordered acceptance of
   `completeAirNK s D` outside `rowEvent`, extracts a full `Solution` (using
   `copy_linksNK`) and hence a valid `baseNK` witness via `extract_solution`.
4. `completeAirNK_normStmt` & `linksNK_normStmt`: invariance under statement
   normalisation (`V2.SimSound.normStmt`), matching `model/Bridge/Book.lean`.
-/

noncomputable section
namespace V2.Sound.IOP.Payment.NKCopy

open Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.Pin3
open V2.Sound.RO V2.Sound.RO.Exchange V2.Refine.Fwd8 V2.Refine.Fwd8.Pin3 V2.SimSound
open V2.ZK.Concrete (row)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded

/-! ## 1. Endpoint law, masked evaluation, and Boolean-cube sumcheck total -/

theorem endpointNK (s : Statement) (D : Geometry M F G) (w : Coins D m)
    {v : Tuple F} (code : InCode D v) :
    EndpointLaw D (completeAirNK s D) m w v := by
  intro j
  exact ⟨clearedEndpoint D code j (points D m w).1,
    clearedEndpoint D code j (points D m w).2.1,
    clearedEndpoint D code j (points D m w).2.2⟩

theorem answersAtNK (s : Statement) (D : Geometry M F G) (w : Coins D m) (v : Tuple F) :
    terminal D (completeAirNK s D) m w (trueAnswers D (completeAirNK s D) m w v) =
    summandNK s (data D v) (w .copy) (w .theta) (w .equality) (w .mu) (w .eta) (w .masked) := by
  have h (b : Fin 4) (c : Col) :
      trueAnswers D (completeAirNK s D) m w v (Fin.castLE (by decide : 4 ≤ 7) b) c =
        openedAt (data D v) (w .masked) b c := by
    let r : Point := w .masked
    change trueAnswers D (completeAirNK s D) m w v (Fin.castLE (by decide : 4 ≤ 7) b) c =
      openedAt (data D v) r b c
    unfold trueAnswers
    rw [← Function.leftInverse_invFun D.e.injective (openedAt _ _ _ _)]
    apply congrArg (Function.invFun D.e)
    simp only [openedAt, map_sum, map_mul, dot, forms, completeAirNK, pointWeights, Fin.val_castLE,
      ite_eq_left b.isLt, pts, r]
  have he : (fun b : Fin 4 => trueAnswers D (completeAirNK s D) m w v
      (Fin.castLE (by decide : 4 ≤ 7) b)) = openedAt (data D v) (w .masked) :=
    funext fun b => funext (h b)
  rw [terminal, he]
  rfl

section CubeTotal
variable (s : Statement) (t : Trace F) (r : Fin 1024)
local notation "a" => openedAt t (cubePt r)

theorem actBitNK :
    activeAtNK (cubePt r) = if inactiveNK (number (rowOrder r)) then 0 else 1 := by
  rw [rowNumber, ← selSum r (fun k => if inactiveNK (row k) then 0 else 1)]
  apply sum_congr rfl
  intro k _
  split <;> simp

theorem patternBitNK (e : Endpoint) (he : e.r = r.val) (j : LinkNK) :
    patternNK (fun c _ => a 0 (baseCol c)) j e = patternNK (base t) j e := by
  have eq : (⟨e.r % 1024, by omega⟩ : Fin 1024) = r :=
    Fin.ext (by simp [he, Nat.mod_eq_of_lt r.isLt])
  simp only [patternNK, cell, eq, here, base, rowOrder, Equiv.trans_apply]

theorem slotBitNK {f : Edge → Endpoint} (side : SideNK f) (j : ℕ) (z : F × F) :
    atSlotNK s (cubePt r) a f j z = slotsNK s (base t) r.val f j z := by
  simp only [atSlotNK, slotsNK, sum_filter]
  apply Prod.mk.injEq _ _ _ _ |>.mpr
  constructor
  · apply congrArg (z.2 - ·)
    apply sum_congr rfl
    intro k _
    rw [selBit _ _ (usedSideNK side k).1]
    by_cases h : (f (edgeNK k)).r = r.val
    · simp only [patternBitNK t r _ h, h, true_and, ite_true, one_mul]
    · simp [h]
  · apply sum_congr rfl
    intro k _
    rw [selBit _ _ (usedSideNK side k).1]
    split_ifs <;> simp_all

theorem helperBitNK (z : F × F) (c : Col) :
    helperAtNK s (cubePt r) a z (a 0 c) =
    if inactiveNK (number (rowOrder r)) then 0 else copyLaneNK s (base t) r.val z (t c (rowOrder r)) := by
  simp only [helperAtNK, actBitNK, slotBitNK s t r (show SideNK Edge.src from .inl rfl),
    slotBitNK s t r (show SideNK Edge.dst from .inr rfl), here]
  split
  · rw [zero_mul]
  · rw [one_mul]; rfl

attribute [local irreducible] perm inactiveNK edgeNK in
theorem rowIdentityNK (z : Challenges F) (j : Fin 33) :
    atPointNK s z (cubePt r) a j = rowsNK s z t (rowOrder r) j := by
  have u : stateAt a 0 = cell (base t) r.val := by
    apply stateBit _ _ _ _ (by decide)
    rw [show wrap r.val = r from Fin.ext (Nat.mod_eq_of_lt r.isLt)]
    rfl
  have v := stateBit t r 1 (r.val + 1) (by decide) (funext (advanceBit r))
  have q := stateBit t r 2 (r.val ^^^ 12) (by decide) (funext (flippedBit r))
  have rowEq : perm.symm (rowOrder r) = number.symm r := perm.symm_apply_apply _
  unfold atPointNK
  change (if j.val < 7 then evaluatePoseidon24Quad _ _ (stateAt a 0) (stateAt a 1) (stateAt a 2) _
    else if j.val < 31 then ∑ k : Fin 1024, selector (cubePt r) k.val *
      pack (paymentNK s k.val (stateAt a 0) (stateAt a 1) (stateAt a 2)) (j.val - 7)
    else if j.val = 31 then helperAtNK s (cubePt r) a z.1 (a 0 27)
    else helperAtNK s (cubePt r) a z.2 (a 0 28)) = _
  rw [poseidonBit, selSum, helperBitNK, helperBitNK, rowsNK]
  by_cases h : j.val < 31
  · simp only [dite_eq_left h, ite_eq_left h, lanesNK, rowEq, Equiv.apply_symm_apply, u, v, q]
  · simp only [dite_eq_right h, ite_eq_right h, ite_eq_right (show ¬ j.val < 7 by omega), rowEq,
      Equiv.apply_symm_apply]
    split_ifs <;> rfl

end CubeTotal

def helperTermNK (t : Trace F) (μ : F) (x : Point) : F :=
  (μ + μ ^ 2 * (1 - activeAtNK x)) * (openedAt t x 0 27 + μ ^ 2 * openedAt t x 0 28)

theorem helperSumNK (t : Trace F) (μ : F) :
    ∑ b, helperTermNK t μ (bitPoint b) =
    sumsNK t 0 * μ + sumsNK t 1 * μ ^ 2 + sumsNK t 2 * μ ^ 3 + sumsNK t 3 * μ ^ 4 := by
  rw [← Equiv.sum_comp bitOrder]
  have e (j : Fin 4) : sumsNK t j = ∑ r : Fin 1024,
      if j.val % 2 = 0 ∨ inactiveNK (number (rowOrder r)) then
      t (if j.val < 2 then 27 else 28) (rowOrder r) else 0 :=
    (Equiv.sum_comp rowOrder _).symm
  simp only [e, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  change helperTermNK t μ (cubePt r) = _
  rw [helperTermNK, here, here, actBitNK]
  by_cases h : inactiveNK (number (rowOrder r)) <;> norm_num [h] <;> ring

def rowTermNK (s : Statement) (t : Trace F) (z : Challenges F) (θ : F) (y x : Point) : F :=
  (∏ i, ((1 - y i) * (1 - x i) + y i * x i)) * (ofFn 33 (atPointNK s z x (openedAt t x))).eval θ

theorem rowSumNK (s : Statement) (D : Geometry M F G) (w : Coins D m) (v : Tuple F) :
    ∑ b, rowTermNK s (data D v) (w .copy) (w .theta) (w .equality) (bitPoint b) =
    interp D (completeAirNK s D) m w booleanRows v := by
  let z : Challenges F := w .copy
  let θ : F := w .theta
  let y : Point := w .equality
  rw [interp]
  change ∑ b, rowTermNK s (data D v) z θ y (bitPoint b) =
    contract y (table D (completeAirNK s D) m w booleanRows v) 10 (fun _ => false)
  rw [interpolation, ← Equiv.sum_comp bitOrder, ← Equiv.sum_comp bitOrder
    (fun b => (∏ i, ((1 - y i) * (1 - bitPoint b i) + y i * bitPoint b i)) *
      table D (completeAirNK s D) m w booleanRows v b)]
  apply sum_congr rfl
  intro r _
  have h := funext (rowIdentityNK s (data D v) r z)
  change rowTermNK _ _ _ _ _ (cubePt r) = _
  rw [rowTermNK, h, table, rowPoly, show booleanRows (bitOrder r) = rowOrder r by simp [booleanRows]]
  rfl

theorem helperEvalNK (s : Statement) (D : Geometry M F G) (w : Coins D m) (v : Tuple F) :
    (helperPoly D (completeAirNK s D) m w booleanRows v).eval (show F from w .mu) =
    interp D (completeAirNK s D) m w booleanRows v + ∑ b, helperTermNK (data D v) (w .mu) (bitPoint b) := by
  let μ : F := w .mu
  change (helperPoly D (completeAirNK s D) m w booleanRows v).eval μ =
    interp D (completeAirNK s D) m w booleanRows v + ∑ b, helperTermNK (data D v) μ (bitPoint b)
  rw [helperSumNK]
  simp [helperPoly, ofFn_eq_sum_monomial, eval_monomial, Fin.sum_univ_succ, completeAirNK]
  ring

theorem booleanTotalNK (s : Statement) (D : Geometry M F G) (w : Coins D m) (v : Tuple F) :
    ∑ b, summandNK s (data D v) (w .copy) (w .theta) (w .equality)
      (w .mu) (w .eta) (bitPoint b) =
    trueTotal D (completeAirNK s D) m w booleanRows v := by
  let z : Challenges F := w .copy
  let θ : F := w .theta
  let y : Point := w .equality
  let μ : F := w .mu
  let η : F := w .eta
  change ∑ b, (openedAt (data D v) (bitPoint b) 3 29 + η *
    (rowTermNK s (data D v) z θ y (bitPoint b) +
     helperTermNK (data D v) μ (bitPoint b))) = _
  rw [sum_add_distrib, maskSum, ← mul_sum, sum_add_distrib, rowSumNK, trueTotal, helperEvalNK, mul_comm]
  rfl

/-! ## 2. Split-key fixed strategy, tables, and ordered IOP soundness -/

section StrategyTables
variable (D : Geometry M F G) (s : Statement)
local notation "A" => completeAirNK s D
local notation "S" => Game D m

def pairTestNK (T : Messages M F G) (w : Coins D m) : Polys G 1 1 :=
  fun _ => ⟨lastError D A m T w, Cube.linear _ _⟩

def quadraticsNK (T : Messages M F G) (w : Coins D m) : Sequence F G 6 1 2 := fun i r _ =>
  let u := Cube.steps 5 T.final (lastWeight D A m w) (D.e ∘ r) i
  ⟨(T.certificate i).val - u.val,
    natDegree_sub_le _ _ |>.trans (max_le (T.certificate i).property u.property)⟩

attribute [local irreducible] lastWeight in
theorem finalTestsNK (T : Messages M F G) (w : Coins D m) (p : Strategy S)
    (h₁ : msg D m w p .residual = residualTests D T w)
    (h₂ : msg D m w p .finalBatch = pairTestNK D s T w)
    (h₃ : msg D m w p .finalRounds = quadraticsNK D s T w) :
    FinalTests D A m T w p := by
  refine ⟨fun v i => (basisDot _ _ _).symm, ?_, ?_, ?_⟩
  · rw [h₁]; exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · rw [h₂]; exact ⟨0, rfl⟩
  · rw [h₃]
    refine ⟨_, Cube.chain 5 T.final (lastWeight D A m w) (lastPoint D m w), fun i => ⟨0, ?_⟩⟩
    apply congrArg (fun u : Short G 2 => (T.certificate i).val - u.val)
    apply Cube.causal
    intro j hj
    simp only [Function.comp_apply, prefixAt, earlier, dite_eq_left hj, lastPoint]
    rfl

structure TablesNK (T : Messages M F G) (w : Coins D m) (p : Strategy S)
    (bits : Bits ≃ Row) : Prop where
  final : FinalTests D A m T w p
  parity : ∀ v, listed D T v → DirectionTest (msg D m w p .affineBatch) (γ D m w) (parityVec D v)
  values : ∀ v, listed D T v → InCode D v →
    DirectionTest (msg D m w p .affineBatch) (γ D m w) (discrepancy D A m T w v)
  kappa : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .kappa : Polys G 469 7) (claimPoly D m T w - truePoly D A m w v)
  first : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₀ : Fold Line₁ G).discrepancy (firstError D A m T w v)
  second : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₁ : Fold Line₂ G).discrepancy (secondError D A m T w v)
  endpoint : ∀ v, listed D T v → InCode D v → EndpointLaw D A m w v
  semantic : ∀ v, listed D T v → InCode D v → SemanticTests D A m T w p bits v
  copy : CopyTestsNK D A m T w p (linksNK s)

structure OrderedTablesNK (T : Messages M F G) (w : Coins D m) (p : Strategy S)
    (bits : Bits ≃ Row) (ord : Fin 21 → Line₁) : Prop where
  final : OrderedFinalTests D A m T w p ord
  parity : ∀ v, listed D T v → DirectionTest (msg D m w p .affineBatch) (γ D m w) (parityVec D v)
  values : ∀ v, listed D T v → InCode D v →
    DirectionTest (msg D m w p .affineBatch) (γ D m w) (discrepancy D A m T w v)
  kappa : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .kappa : Polys G 469 7) (claimPoly D m T w - truePoly D A m w v)
  first : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₀ : Fold Line₁ G).discrepancy (firstError D A m T w v)
  second : ∀ v, listed D T v → InCode D v →
    Recorded (msg D m w p .fold₁ : Fold Line₂ G).discrepancy (secondError D A m T w v)
  endpoint : ∀ v, listed D T v → InCode D v → EndpointLaw D A m w v
  semantic : ∀ v, listed D T v → InCode D v → SemanticTests D A m T w p bits v
  copy : CopyTestsNK D A m T w p (linksNK s)

variable (C₀ : Codes D) (T : Messages M F G) (bits : Bits ≃ Row)
local notation "f" => Classical.choose (candidates D C₀ T)

/-- Split-key fixed registration strategy: uses `copiesNK s D C₀ T.base` at `.copy`
and `completeAirNK s D` at all remaining stages. -/
def fixedStrategyNK (truth : Truth D) : Strategy S
  | .copy => fun _ => copiesNK s D C₀ T.base
  | .theta => fun h j => singleTest (rowPoly D A m (extend D .theta h) (f j))
      (fun _ => Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 33) (by decide) _))
  | .equality => fun h i r j => singleTest
      (erasePoly r (table D A m (extend D .equality h) bits (f j)) i) (fun _ => Cube.linear _ _)
  | .mu => fun h j => ⟨helperPoly D A m (extend D .mu h) bits (f j),
      Nat.le_of_lt_succ (ofFn_natDegree_lt (n := 5) (by decide) _)⟩
  | .eta => fun h j => ⟨totalError D A m T (extend D .eta h) bits (f j), Cube.linear _ _⟩
  | .masked => fun h => (⟨fun i _ => T.semantic i, truth h⟩ : Rounds F)
  | .ood => fun _ => (circle_candidates _ (D.b.injective.comp (distinctNodes D C₀)) (word D T)).choose
  | .affineBatch => fun h => tests D T A (extend D .affineBatch h) f
  | .kappa => fun h => kappaTests D T A (extend D .kappa h) f
  | .fold₀ => fun h => firstTests D T A (extend D .fold₀ h) f
  | .fold₁ => fun h => secondTests D T A (extend D .fold₁ h) f
  | .queries => fun h => support D m T (extend D .queries h)
  | .residual => fun h => residualTests D T (extend D .residual h)
  | .finalBatch => fun h => pairTestNK D s T (extend D .finalBatch h)
  | .finalRounds => fun h => quadraticsNK D s T (extend D .finalRounds h)

theorem cutFixedNK (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    (g₁ g₂ : Truth D) (q : History S i) :
    fixedStrategyNK D s C₀ T bits g₁ i q =
      fixedStrategyNK D s C₀ (V2.Sound.RO.Exchange.Strict.Sequential.cut i T) bits g₂ i q := by
  cases i <;> first | contradiction | rfl

theorem firstTableNK (truth : Truth D) (w : Coins D m) (j : Fin 469) :
    ((msg D m w (fixedStrategyNK D s C₀ T bits truth) .fold₀ : Fold Line₁ G).discrepancy j).val =
    firstError D A m T w (f j) := by
  change firstError D A m T (extend D .fold₀ (before S .fold₀ w)) (f j) = _
  unfold firstError
  apply congrArg (T.first.val - ·)
  congr 1

set_option maxHeartbeats 400000 in
theorem tablesNK (truth : Truth D) (w : Coins D m)
    (semanticChain : ∀ v, listed D T v → InCode D v → ∃ j,
      Chain (fun i => (truth (before S .masked w) i j (prefixAt i (w .masked))).val)
        (w .masked) (trueTotal D A m w bits v) (terminal D A m w (trueAnswers D A m w v))) :
    TablesNK D s T w (fixedStrategyNK D s C₀ T bits truth) bits := by
  refine ⟨finalTestsNK D s T w _ rfl rfl rfl, ?_, ?_, ?_, ?_, ?_,
    fun _ _ => endpointNK s D w, ?_, copyTestsNK s D A w C₀ T _ rfl⟩
  · exact fun v h => (directions D C₀ T A w v h).1
  · exact fun v h _ => (directions D C₀ T A w v h).2
  · intro v h _
    obtain ⟨j, rfl⟩ := (candidates D C₀ T).choose_spec v h
    exact ⟨j, rfl⟩
  · intro v h _
    obtain ⟨j, rfl⟩ := (candidates D C₀ T).choose_spec v h
    exact ⟨j, firstTableNK D s C₀ T bits truth w j⟩
  · intro v h _
    obtain ⟨j, rfl⟩ := (candidates D C₀ T).choose_spec v h
    exact ⟨j, rfl⟩
  · intro v hv code
    obtain ⟨j, rfl⟩ := (candidates D C₀ T).choose_spec v hv
    refine ⟨selectedTest _ (fun _ => Nat.le_of_lt_succ
      (ofFn_natDegree_lt (n := 33) (by decide) _)) _ j rfl, ?_, ⟨j, rfl⟩, ⟨j, rfl⟩,
      fun _ => rfl, semanticChain _ hv code⟩
    intro i
    rw [← erasePrefix _ (w .equality) i]
    exact selectedTest _ (fun _ => Cube.linear _ _) _ j rfl

attribute [local irreducible] modelFailure rowEvent in
attribute [-instance] Fintype.decidablePiFintype in
/-- **Ordered-query IOP soundness for `completeAirNK`**: from any ordered acceptance of
`completeAirNK s D` outside `rowEvent` of the registered NK strategy, produces a listed
codeword satisfying all row equations and all 139 enabled copy links (via `copy_linksNK`). -/
theorem ordered_sound_nk {w : Coins D m} {p : Strategy S} {ord : Fin 21 → Line₁}
    (cover : ∀ u ∈ (w .queries : Sample).val, ∃ j : Fin 21, ord j = u)
    (prover : Prover D m) (hT : T = IOP.run D m prover w)
    (tables : OrderedTablesNK D s T w p bits ord)
    (acc : OrderedAccept D A m T w ord)
    (good : ∀ i, w ∉ rowEvent S (register D m C₀ prover p) i) :
    ∃ v, Solution D A m T w v := by
  subst hT
  have hout : w ∉ modelFailure D m (register D m C₀ prover p) := by
    intro bad
    have hg := (covered D m (register D m C₀ prover p)) (x := w) bad
    unfold groups at hg
    rw [mem_biUnion] at hg
    obtain ⟨i, _, hi⟩ := hg
    exact good i hi
  have safe := safe_of_outside D m w (register D m C₀ prover p) hout
  have horac : Oracles D m (IOP.run D m prover w) w (register D m C₀ prover p) :=
    actual_oracles D m w C₀ prover p
  have hfin : OrderedFinalTests D A m (IOP.run D m prover w) w (register D m C₀ prover p) ord := by
    obtain ⟨a, b, c, d⟩ := tables.final
    exact ⟨a, b, c, d⟩
  have hopen : OpeningTests D A m (IOP.run D m prover w) w (register D m C₀ prover p) :=
    ⟨tables.parity, tables.values, tables.kappa, tables.first, tables.second,
     fun v hv => (full_candidates D m w C₀ prover p v).mpr hv⟩
  have hsem : ∀ v, listed D (IOP.run D m prover w) v → InCode D v →
      SemanticTests D A m (IOP.run D m prover w) w (register D m C₀ prover p) bits v := by
    intro v hv hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tables.semantic v hv hc
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hcopy : CopyTestsNK D A m (IOP.run D m prover w) w (register D m C₀ prover p) (linksNK s) := by
    obtain ⟨a, b, c, d⟩ := tables.copy
    exact ⟨a, b, c, d⟩
  have hit := orderedSampled D A m (IOP.run D m prover w) w cover horac hfin safe acc
  have enough : Enough D m w (register D m C₀ prover p) := by
    by_contra hn
    apply hout
    unfold modelFailure
    rw [mem_union]
    right
    rw [occurs]
    exact ⟨hit, hn⟩
  obtain ⟨c, b⟩ := recover D m (IOP.run D m prover w) w (register D m C₀ prover p) C₀ horac enough
  obtain ⟨v, hv, ag, eq⟩ :=
    liftColumns D m (IOP.run D m prover w) w (register D m C₀ prover p) C₀ horac enough b
  obtain ⟨hc, rfl⟩ :=
    circle_member D A m (IOP.run D m prover w) w (register D m C₀ prover p) C₀ hopen safe hv eq
  have correct :=
    orderedBindClaims D A m (IOP.run D m prover w) w C₀ hopen hfin safe acc hv hc b
  have pin : Pins D m (IOP.run D m prover w) w v := by
    have ep := tables.endpoint v hv hc
    unfold EndpointLaw at ep
    rw [actual_answers D A m (IOP.run D m prover w) w correct] at ep
    exact ep
  have rows := orderedConstraints D A m (IOP.run D m prover w) w safe acc (hsem v hv hc) correct
  exact ⟨v, hv, hc, ag, b, base_descent D (IOP.run D m prover w) C₀ hv, pin,
    fun u hu pu => uniquePin D A m (IOP.run D m prover w) w (register D m C₀ prover p)
      hopen safe hu hv pu pin,
    correct, rows,
    copy_linksNK s D A w (IOP.run D m prover w) (register D m C₀ prover p) hcopy (safe .copy) hv hc rows⟩

end StrategyTables

/-! ## 3. Statement-normalisation invariance for `completeAirNK` and `linksNK` -/

attribute [local irreducible] Payment.poseidon edgeNK patternNK
  Payment.evaluatePoseidon24Quad Payment.cell Payment.pack paymentNK in
theorem lanesNK_normStmt (s : Statement) :
    lanesNK (normStmt s) = lanesNK s := by
  funext a i j
  unfold lanesNK
  dsimp only
  by_cases h : j.val < 7
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; congr 1; funext k; exact normPaymentNK s _ _ _ _ k

theorem enabledNK_normStmt (s : Statement) :
    enabledNK (normStmt s) = enabledNK s := by
  funext i; unfold enabledNK; cases (edgeNK i).kind <;> rfl

attribute [local irreducible] edgeNK patternNK in
theorem linksNK_normStmt (s : Statement) :
    linksNK (normStmt s) = linksNK s := by
  funext a
  unfold linksNK
  simp only [enabledNK_normStmt]

attribute [local irreducible] edgeNK patternNK in
theorem differenceNK_normStmt (s : Statement) :
    differenceNK (normStmt s) = differenceNK s := by
  funext a l
  unfold differenceNK
  simp only [enabledNK_normStmt]

attribute [local irreducible] edgeNK patternNK in
theorem slotsNK_normStmt (s : Statement) :
    slotsNK (normStmt s) = slotsNK s := by
  funext a r side j z
  unfold slotsNK
  simp only [enabledNK_normStmt]

attribute [local irreducible] slotsNK in
theorem copyLaneNK_normStmt (s : Statement) :
    copyLaneNK (normStmt s) = copyLaneNK s := by
  funext a r z h
  unfold copyLaneNK
  rw [slotsNK_normStmt]

attribute [local irreducible] edgeNK patternNK in
theorem atSlotNK_normStmt (s : Statement) :
    atSlotNK (normStmt s) = atSlotNK s := by
  funext x a side j z
  unfold atSlotNK
  simp only [enabledNK_normStmt]

attribute [local irreducible] atSlotNK activeAtNK in
theorem helperAtNK_normStmt (s : Statement) :
    helperAtNK (normStmt s) = helperAtNK s := by
  funext x a z h
  unfold helperAtNK
  rw [atSlotNK_normStmt]

attribute [local irreducible] lanesNK copyLaneNK perm in
theorem rowsNK_normStmt (s : Statement) :
    rowsNK (normStmt s) = rowsNK s := by
  funext z t i j
  unfold rowsNK
  split_ifs with h1 h2 h3
  · exact congrFun (congrFun (congrFun (lanesNK_normStmt s) _) _) _
  · rfl
  · rw [copyLaneNK_normStmt]
  · rw [copyLaneNK_normStmt]

attribute [local irreducible] helperAtNK Payment.evaluatePoseidon24Quad
  Payment.localSelector Payment.block Payment.selector Payment.pack paymentNK in
theorem atPointNK_normStmt (s : Statement) :
    atPointNK (normStmt s) = atPointNK s := by
  funext z x a j
  unfold atPointNK
  dsimp only
  by_cases h1 : j.val < 7
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : j.val < 31
  · rw [ite_eq_left h2, ite_eq_left h2]
    apply Finset.sum_congr rfl
    intro r _
    congr 1; congr 1; funext k
    exact normPaymentNK s r.val _ _ _ k
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : j.val = 31
  · rw [ite_eq_left h3, ite_eq_left h3, helperAtNK_normStmt]
  · rw [ite_eq_right h3, ite_eq_right h3, helperAtNK_normStmt]

attribute [local irreducible] rowsNK atPointNK in
theorem completeAirNK_normStmt (s : Statement) (D : Geometry M F G) :
    completeAirNK (normStmt s) D = completeAirNK s D := by
  unfold completeAirNK
  congr 1
  · funext z theta y mu eta x a
    unfold terminalAtNK
    rw [atPointNK_normStmt]
  · exact rowsNK_normStmt s
  · exact differenceNK_normStmt s

#print axioms endpointNK
#print axioms answersAtNK
#print axioms booleanTotalNK
#print axioms tablesNK
#print axioms ordered_sound_nk
#print axioms completeAirNK_normStmt
#print axioms linksNK_normStmt
end V2.Sound.IOP.Payment.NKCopy
