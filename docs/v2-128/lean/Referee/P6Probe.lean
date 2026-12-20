import P6.CopyReader
import P6.Guard
import P6.MaskMinor
import P6.Schedule
import P6.Squeeze
import P6.TreeSites
import P6.Win
import P5.Tree
import Referee.P4Probe

/-!
Independent referee probes for Pass 6 (`docs/v2-128/lean/P6/*.lean`).

Part 1 (F9):
  - `f9_chain_catches_zero_poly`: `Chain.fails` catches identically zero specialised
    polynomials (fixing Pass 5's `screen_zero_poly_vacuous`), and without `Chain` the
    `d * a` bound fails.
  - `f9_noPublication_counts_scan_abort`: `noPublication` counts early `scan = none`
    aborts (`t.join.isNone`), fixing Pass 5's `exhaustion_excludes_scan_abort`.
  - `f9_trial_publication_joint_probe`: non-degenerate joint instantiation of
    `V2.ZK.Honest.Trial.publication` over `(M, F, G)` with non-constant `Screen`s and
    `Chain`s, non-trivial `Helpers`, and `Minors`.
  - `f9_concrete_matrices_probe`: concrete instantiation of `trace_minor`, `helper_minor`,
    `mask_minor`, `mask_strict`, `constant_unit`, `joint_strict`, and `balanced` on
    concrete nonzero `Points`.

Part 2 (F5):
  - `f5_payment_transfer_withdrawal_probe`: concrete transfer and withdrawal statements
    jointly instantiating `Payment.layout`, `Payment.logUp`, `Payment.copyTests`, and
    `CopyReader.atCopy` over `probeGeometry` and `probeCodes`.
  - `f5_payment_air_opening_unconstrained_diagnostic`: witnesses two distinct `opening`
    records with different `terminal` functions both satisfying `RowLayout`.
  - `f5_payment_statement_unvalidated_diagnostic`: witnesses an invalid withdrawal statement
    (`amount = 0`, `appendIndex = 2^20 + 5`) still satisfying `RowLayout`.
  - `f5_payload_exact_probe`: canonical 2,560-byte payload roundtrip and malformed-limb
    rejection in `Payload.parseFinal` vs total `Payload.decode`.
  - `f5_squeeze_no_fallback_vs_reserve_diagnostic`: witnesses `Squeeze.unmatched` (`none`)
    vs `Reserve.oracleOffer` fallback on an unmatched length-33 squeeze.
  - `f5_lift_and_squeeze_probe`: instantiates `Squeeze.noFallback` on any `Lift`.

Part 3 (F8):
  - `f8_independent_blocks_probe`: joint instantiation of `PrivateDraws.independentBlocks`
    over `(M, F)`.
  - `f8_prior_public_digest_probe`: joint instantiation of `Prior.publicDigest` on a
    causal hidden-DAG `Circuit`/`Wiring` (`P5/Tree.lean`) preceded by one unpinned public
    query.
  - `f8_forest_tree_sites_probe`: concrete instantiation of `Forest.protects`, `separate`,
    `hidden`, and `sizes` (`150,994,920` sites / `150,994,944` labels), plus exact count of
    the `525,144` non-tree sites omitted from `Forest`.

Part 4 (F6):
  - `f6_metered_computable_eval`: computable (zero `Classical.choice`) execution witness for
    `Dense.Metered.search`, `Dense.Metered.filter`, and `Sound.RO.Metered.leaf`.
  - `f6_metered_win_transform_probe`: joint instantiation of `Dense.Metered.agreement`,
    `Dense.Metered.runSpec`, `Sound.RO.Metered.counts`, and `Sound.RO.Metered.transform`
    over `probeGeometry` and `probeCodes`.
  - `f6_uncounted_callback_diagnostic`: witnesses identical `Counts` across trivial vs
    non-trivial `d.good` callbacks, showing callback arithmetic is uncounted.
-/

open Polynomial Finset PMF
open scoped Classical V2.Sound.Concrete

namespace V2.Referee.P6

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.Hybrid.Lazy
open V2.Referee.Sound V2.Referee.P4

/-! ### Part 4a: Computable F6 Checks (outside `noncomputable section`) -/

section F6Computable

def p6SampleMid (k : ℕ) : Mid :=
  (⟨k / 4 % 64, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def p6SearchTest : Option Mid × ℕ :=
  V2.Dense.Metered.search (fun m => decide (m = p6SampleMid 2))
    [p6SampleMid 0, p6SampleMid 1, p6SampleMid 2, p6SampleMid 3]

def p6FilterTest : List Line₁ × ℕ :=
  V2.Dense.Metered.filter (fun x => decide (x.1.val = 0))
    [(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩),
     (⟨0, by decide⟩, ⟨1, by decide⟩)] [] 0

def p6LeafLog : Log Bytes Unit :=
  [(.leaf [0x10, 0x71], (⟨11, by decide⟩, ())),
   (.parent ⟨11, by decide⟩ ⟨22, by decide⟩, (⟨33, by decide⟩, ()))]

def p6Root : Root Bytes Unit :=
  ⟨p6LeafLog, ⟨0, by decide⟩, ⟨33, by decide⟩, [], (⟨33, by decide⟩, ())⟩

def p6LeafTest : Bytes × ℕ :=
  V2.Sound.RO.Metered.leaf p6Root [] [false]

theorem f6_metered_computable_eval :
    p6SearchTest = (some (p6SampleMid 2), 3) ∧
    p6FilterTest = ([(⟨0, by decide⟩, ⟨0, by decide⟩),
                     (⟨0, by decide⟩, ⟨1, by decide⟩)], 3) ∧
    p6LeafTest = ([0x10, 0x71], 3) := by
  refine ⟨rfl, rfl, rfl⟩

end F6Computable

noncomputable section

/-! ### Shared Concrete Helpers -/

private def p6DecodeF : Fin orderF ≃ F :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, orderF])

private def p6Bits21 (n : ℕ) : List Bool :=
  (List.range 21).map fun k => decide ((n / 2 ^ k) % 2 = 1)

private theorem p6Bits21_length (n : ℕ) : (p6Bits21 n).length = 21 := by
  simp [p6Bits21]

private theorem p6Bits21_inj {a b : ℕ} (ha : a < 2 ^ 21) (hb : b < 2 ^ 21)
    (h : p6Bits21 a = p6Bits21 b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 21
  · have hk' := congrArg (fun l => l[k]?) h
    simp only [p6Bits21, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.some.injEq] at hk'
    simpa only [Nat.testBit_eq_decide_div_mod_eq] using hk'
  · have h1 : a / 2 ^ k = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : b / 2 ^ k = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [Nat.testBit_eq_decide_div_mod_eq, h1, h2]

private def p6Layout : Layout M F G Bytes where
  zero := []
  c1 _ _ := (fun _ => 0, 0)
  c2 _ _ := fun _ => 0
  fold _ _ := 0
  path i := p6Bits21 (4 * i.1.val + i.2.val)
  height i := p6Bits21_length _
  distinct i j h := by
    have hi : 4 * i.1.val + i.2.val < 2 ^ 21 := by
      have := i.1.isLt; have := i.2.isLt; omega
    have hj : 4 * j.1.val + j.2.val < 2 ^ 21 := by
      have := j.1.isLt; have := j.2.isLt; omega
    have eq := p6Bits21_inj hi hj h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  foldedPath i := p6Bits21 i.val
  foldedHeight i := p6Bits21_length _
  foldedDistinct i j h := by
    have hi : i.val < 2 ^ 21 := lt_trans i.isLt (by decide)
    have hj : j.val < 2 ^ 21 := lt_trans j.isLt (by decide)
    exact Fin.ext (p6Bits21_inj hi hj h)

private def p6Triple : Fin 3 ↪ Outside Record.excluded := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  unfold Outside
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
    Record.excluded_size, ← Nat.card_eq_fintype_card, card_f]
  have h : 3 ≤ p := by unfold p; omega
  have h' := pow_le_pow_right₀ prime_p.one_lt.le (by decide : 2 ≤ 5)
  apply Nat.le_sub_of_add_le; nlinarith

private def p6TruncMap (K : Type) [Field K] (n m k : ℕ) (hkn : k ≤ n) (_hkm : k ≤ m) :
    V K n →ₗ[K] V K m where
  toFun v i := if hi : i.val < k then v ⟨i.val, lt_of_lt_of_le hi hkn⟩ else 0
  map_add' x y := by ext i; by_cases hi : i.val < k <;> simp [hi]
  map_smul' c x := by ext i; by_cases hi : i.val < k <;> simp [hi]

private theorem finrank_range_p6TruncMap (K : Type) [Field K] (n m k : ℕ)
    (hkn : k ≤ n) (hkm : k ≤ m) :
    Module.finrank K (LinearMap.range (p6TruncMap K n m k hkn hkm)) = k := by
  let emb : V K k →ₗ[K] LinearMap.range (p6TruncMap K n m k hkn hkm) :=
    { toFun := fun v =>
        ⟨fun i => if hi : i.val < k then v ⟨i.val, hi⟩ else 0,
         ⟨fun j => if hj : j.val < k then v ⟨j.val, hj⟩ else 0, by
            ext i; by_cases hi : i.val < k <;> simp [p6TruncMap, hi]⟩⟩
      map_add' := fun x y => by ext i; by_cases hi : i.val < k <;> simp [hi]
      map_smul' := fun c x => by ext i; by_cases hi : i.val < k <;> simp [hi] }
  have hbij : Function.Bijective emb := by
    constructor
    · intro x y h
      ext i
      have hi := congrFun (congrArg Subtype.val h) ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩
      simpa [emb, i.isLt] using hi
    · rintro ⟨w, ⟨u, rfl⟩⟩
      refine ⟨fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, ?_⟩
      apply Subtype.ext; ext i
      change (if hi : i.val < k then u ⟨i.val, lt_of_lt_of_le hi hkn⟩ else 0) =
             (if hi : i.val < k then u ⟨i.val, lt_of_lt_of_le hi hkn⟩ else 0)
      rfl
  rw [← (LinearEquiv.ofBijective emb hbij).finrank_eq, Module.finrank_fin_fun]

private def p6GToF2 : G ≃ₗ[F] (Fin 2 → F) :=
  let pb := AdjoinRoot.powerBasis field_tower.1.ne_zero
  let hdim : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  pb.basis.equivFun.trans (LinearEquiv.funCongrLeft F F (finCongr hdim).symm)

private theorem p6FinrankFG : Module.finrank F G = 2 := by
  rw [p6GToF2.finrank_eq, Module.finrank_fin_fun]

private def p6Full : Witness M →ₗ[M] Base M where
  toFun w col j := w col (Payment.number.symm ⟨j.val, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def p6Free : V M 8250 →ₗ[M] Witness M where
  toFun x col r :=
    if h : (Payment.number r).val < 119 then
      x ⟨col.val * 119 + (Payment.number r).val, by omega⟩
    else 0
  map_add' _ _ := by ext col r; by_cases h : (Payment.number r).val < 119 <;> simp [h]
  map_smul' _ _ := by ext col r; by_cases h : (Payment.number r).val < 119 <;> simp [h]

private def p6Blocks : Blocks F where
  spare := p6TruncMap F 2378 600 509 (by decide) (by decide)
  selected :=
    { toFun := fun v i => if i.val = 509 then v 0 else 0
      map_add' := fun _ _ => by ext i; by_cases h : i.val = 509 <;> simp [h]
      map_smul' := fun _ _ => by ext i; by_cases h : i.val = 509 <;> simp [h] }
  active := 0

private def p6TapeWith (c : Option (Fin 3 ↪ Outside Record.excluded)) (s : Option Sample) :
    Trial.Attempt where
  circle := c
  scan := s
  full := p6Full
  free := p6Free
  joint := p6Blocks
  balance := 0

private def p6Minors {c : Option (Fin 3 ↪ Outside Record.excluded)} {s : Option Sample}
    (hc : c ≠ none) (hs : s ≠ none) : Minors (p6TapeWith c s) G :=
  let Hmap := p6TruncMap G 817 254 209 (by decide) (by decide)
  let allowedSub : Submodule G (V G 254) := LinearMap.range Hmap
  let Dmap := p6TruncMap F 744 416 319 (by decide) (by decide)
  let allDmap := p6TruncMap F 1024 416 320 (by decide) (by decide)
  let Tmap : V F 416 →ₗ[F] F := LinearMap.proj (⟨319, by decide⟩ : Fin 416)
  let Wmap : V F 416 →ₗ[F] V F 91 := p6TruncMap F 416 91 91 (by decide) (by decide)
  let embedMap : (allowedSub × V F 91) →ₗ[F] V F 600 :=
    { toFun := fun p i =>
        if h : i.val < 418 then
          p6GToF2 (p.1.val ⟨i.val / 2, by omega⟩) ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
        else if h2 : i.val < 509 then
          p.2 ⟨i.val - 418, by omega⟩
        else 0
      map_add' := fun x y => by
        ext i; by_cases h : i.val < 418
        · simp [h, map_add]
        · by_cases h2 : i.val < 509 <;> simp [h, h2]
      map_smul' := fun c x => by
        ext i; by_cases h : i.val < 418
        · simp only [h, ↓reduceDIte, Prod.smul_fst, Submodule.coe_smul_of_tower,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact congrFun (map_smul p6GToF2 c (x.1.val ⟨i.val / 2, by omega⟩))
            ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
        · by_cases h2 : i.val < 509 <;> simp [h, h2] }
  let totalMap : V F 600 →ₗ[F] F := LinearMap.proj (⟨509, by decide⟩ : Fin 600)
  { degree := p6FinrankFG
    circle := hc
    scan := hs
    A := fun _ => p6TruncMap M 221 119 119 (by decide) (by decide)
    traceRank := fun _ => finrank_range_p6TruncMap M 221 119 119 (by decide) (by decide)
    common := fun x => by
      refine ⟨fun idx =>
        if h : idx.val < 27 * 119 then
          x ⟨idx.val / 119, by omega⟩ ⟨idx.val % 119, by omega⟩
        else 0, ?_⟩
      ext col j
      simp only [Tape.pub, p6TapeWith, LinearMap.comp_apply, p6Full, p6Free,
        LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply, j.isLt, ↓reduceDIte, p6TruncMap]
      have hlt : col.val * 119 + j.val < 27 * 119 := by omega
      rw [dif_pos hlt]
      have hc' : (⟨(col.val * 119 + j.val) / 119, by omega⟩ : Fin 27) = col :=
        Fin.ext (by dsimp only; omega)
      have hj' : (⟨(col.val * 119 + j.val) % 119, by omega⟩ : Fin 221) = ⟨j.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hc', hj']
    H := Hmap
    allowed := allowedSub
    equations := le_rfl
    helperRank := finrank_range_p6TruncMap G 817 254 209 (by decide) (by decide)
    constraints := (finrank_range_p6TruncMap G 817 254 209 (by decide) (by decide)).le
    D := Dmap
    allD := allDmap
    T := Tmap
    sub := by
      rintro _ ⟨x, rfl⟩
      refine ⟨fun i => if hi : i.val < 319 then x ⟨i.val, by omega⟩ else 0, ?_⟩
      ext j; by_cases hj : j.val < 319
      · simp [Dmap, allDmap, p6TruncMap, hj, show j.val < 320 by omega]
      · by_cases hj2 : j.val < 320 <;> simp [Dmap, allDmap, p6TruncMap, hj, hj2]
    zero := by
      rintro _ ⟨x, rfl⟩
      simp [Tmap, Dmap, p6TruncMap]
    unit := ⟨_, ⟨fun i => if i.val = 319 then 1 else 0, rfl⟩, by simp [Tmap, allDmap, p6TruncMap]⟩
    spareRank := finrank_range_p6TruncMap F 744 416 319 (by decide) (by decide)
    fullBound := (finrank_range_p6TruncMap F 1024 416 320 (by decide) (by decide)).le
    W := Wmap
    project := by
      intro y
      refine ⟨Dmap (fun i => if hi : i.val < 91 then y ⟨i.val, hi⟩ else 0), ⟨?_, ?_⟩, ?_⟩
      · exact ⟨fun i => if hi : i.val < 91 then y ⟨i.val, hi⟩ else 0, by
          ext j; by_cases hj : j.val < 91
          · simp [Dmap, allDmap, p6TruncMap, hj, show j.val < 319 by omega, show j.val < 320 by omega]
          · by_cases hj1 : j.val < 319
            · simp [Dmap, allDmap, p6TruncMap, hj, hj1, show j.val < 320 by omega]
            · by_cases hj2 : j.val < 320 <;> simp [Dmap, allDmap, p6TruncMap, hj, hj1, hj2]⟩
      · simp [Tmap, Dmap, p6TruncMap]
      · ext i; simp [Wmap, Dmap, p6TruncMap, i.isLt, show i.val < 319 by omega]
    embed := embedMap
    inj := by
      intro p1 p2 h
      apply Prod.ext
      · apply Subtype.ext
        rcases p1.1.2 with ⟨u1, hu1⟩
        rcases p2.1.2 with ⟨u2, hu2⟩
        ext i
        by_cases hi : i.val < 209
        · apply p6GToF2.injective
          ext b
          have hidx : 2 * i.val + b.val < 418 := by omega
          have heq := congrFun h ⟨2 * i.val + b.val, by omega⟩
          simp only [embedMap, LinearMap.coe_mk, AddHom.coe_mk, hidx, ↓reduceDIte] at heq
          have hdiv : (⟨(2 * i.val + b.val) / 2, by omega⟩ : Fin 254) = i :=
            Fin.ext (by dsimp only; omega)
          have hmod : (⟨(2 * i.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b :=
            Fin.ext (by dsimp only; omega)
          rwa [hdiv, hmod] at heq
        · rw [← hu1, ← hu2]; simp [Hmap, p6TruncMap, hi]
      · ext i
        have hidx1 : ¬ (418 + i.val < 418) := by omega
        have hidx2 : 418 + i.val < 509 := by omega
        have heq := congrFun h ⟨418 + i.val, by omega⟩
        simp only [embedMap, LinearMap.coe_mk, AddHom.coe_mk, hidx1, hidx2, ↓reduceDIte] at heq
        have hsub : (⟨418 + i.val - 418, by omega⟩ : Fin 91) = i := Fin.ext (by dsimp only; omega)
        rwa [hsub] at heq
    lift := by
      intro h d z hz
      refine ⟨fun idx =>
        if h1 : idx.val < 418 then
          p6GToF2 (z.val ⟨idx.val / 2, by omega⟩) ⟨idx.val % 2, Nat.mod_lt _ (by decide)⟩
        else if h2 : idx.val < 509 then
          Wmap (Dmap d) ⟨idx.val - 418, by omega⟩
        else 0, ?_⟩
      ext i
      by_cases h1 : i.val < 418
      · simp [p6TapeWith, p6Blocks, p6TruncMap, embedMap, h1, show i.val < 509 by omega]
      · by_cases h2 : i.val < 509 <;> simp [p6TapeWith, p6Blocks, p6TruncMap, embedMap, h1, h2]
    total := totalMap
    vanishes := by
      rintro _ ⟨x, rfl⟩
      simp [totalMap, p6TapeWith, p6Blocks, p6TruncMap]
    selected := by
      refine ⟨p6Blocks.selected (fun _ => 1), ?_, ?_⟩
      · rw [Blocks.random, LinearMap.range_coprod]
        exact Submodule.mem_sup_right ⟨fun _ => 1, rfl⟩
      · simp [totalMap, p6TapeWith, p6Blocks]
    upper := by
      have hsub : LinearMap.range (p6Blocks.whole) ≤
          LinearMap.range (p6TruncMap F 600 600 510 (by decide) (by decide)) := by
        rw [Blocks.whole, Blocks.random, LinearMap.range_coprod, LinearMap.range_coprod]
        refine sup_le (sup_le ?_ ?_) ?_
        · rintro _ ⟨x, rfl⟩
          refine ⟨fun i => if hi : i.val < 509 then x ⟨i.val, by omega⟩ else 0, ?_⟩
          ext i; by_cases h1 : i.val < 509
          · simp [p6Blocks, p6TruncMap, h1, show i.val < 510 by omega]
          · by_cases h2 : i.val < 510 <;> simp [p6Blocks, p6TruncMap, h1, h2]
        · rintro _ ⟨x, rfl⟩
          refine ⟨fun i => if i.val = 509 then x 0 else 0, ?_⟩
          ext i; by_cases h1 : i.val = 509
          · simp [p6Blocks, p6TruncMap, h1]
          · by_cases h2 : i.val < 510 <;> simp [p6Blocks, p6TruncMap, h1, h2]
        · rintro _ ⟨x, rfl⟩; exact ⟨0, by simp [p6Blocks]⟩
      exact (Submodule.finrank_mono hsub).trans
        (finrank_range_p6TruncMap F 600 600 510 (by decide) (by decide)).le }

/-! ### Part 1: F9 Probes (`Failure`, `Trial`, `Guard`, `Minors`, `MaskMinor`, `Joint`) -/

section F9Probes

/-- `Chain.fails` catches identically zero specialised polynomials (fixing Pass 5's
    `screen_zero_poly_vacuous`), and without `Chain` the `d * a` bound fails. -/
theorem f9_chain_catches_zero_poly :
    let μ : PMF Unit := PMF.uniformOfFintype Unit
    let s : Screen μ M Unit 1 0 1 := {
      degree := fun _ => 0
      total := by simp
      other := fun _ _ => ()
      point := fun _ _ => 0
      test := fun _ _ => 0
      small := fun _ _ => le_rfl
      fresh := fun _ _ => by simp [chance, avg, μ]; split_ifs <;> norm_num
    }
    Chain.fails s () ∧ ¬ (chance μ (Chain.fails s) ≤ (0 : ℕ) * (1 : ℝ)) := by
  intro μ s
  have hf : Chain.fails s () := Chain.zero () 0 rfl
  refine ⟨hf, ?_⟩
  have h1 : chance μ (Chain.fails s) = 1 := by simp [chance, avg, μ, hf]
  rw [h1]; norm_num

/-- `noPublication` (`t.join.isNone`) counts early `scan = none` aborts (fixing Pass 5's
    `exhaustion_excludes_scan_abort`). -/
theorem f9_noPublication_counts_scan_abort :
    let μ : PMF Unit := PMF.uniformOfFintype Unit
    let draw : Unit → Trial.Attempt := fun _ => p6TapeWith (some p6Triple) none
    yes (retry μ (Honest.guard draw) noPublication 8 []) = 1 := by
  intro μ draw
  have hguard : Honest.guard draw () = .inr none := by
    simp [Honest.guard, draw, p6TapeWith]
  rw [retry.eq_2, yes_bind]
  simp [avg, μ, hguard, noPublication, yes]

private abbrev P6X := (M × M) × (F × F)

private theorem p6Chance_equiv {A B C : Type} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    (e : A ≃ B × C) (g : B → C) :
    chance (uniformOfFintype A) (fun a => g (e a).1 = (e a).2) = (Fintype.card C : ℝ)⁻¹ := by
  unfold chance avg
  have hcard : Fintype.card A = Fintype.card B * Fintype.card C := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hsum : (∑ a : A, if g (e a).1 = (e a).2 then (1 : ℝ) else 0) =
      ∑ p : B × C, if g p.1 = p.2 then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hinner (b : B) : (∑ c : C, if g b = c then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have htot : (∑ a : A, if g (e a).1 = (e a).2 then (1 : ℝ) else 0) = (Fintype.card B : ℝ) := by
    rw [hsum, Fintype.sum_prod_type]
    simp [hinner]
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, htot]
  rw [hcard, Nat.cast_mul, mul_inv]
  have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm (Fintype.card B : ℝ)⁻¹ (Fintype.card C : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hb, mul_one]

private theorem p6Base_atom_le_half : base * V2.Sound.atom ≤ 1 / 2 := by
  have hm : base ≤ (2 : ℚ) ^ 69 :=
    (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) (by decide : 31 ≤ 69))
  have h := mul_le_mul_of_nonneg_left hm atom_nonneg
  have sm := small_atom
  rw [show 70 = 69 + 1 by decide, pow_succ, ← mul_assoc] at sm
  have ht := (le_div_iff₀ (by norm_num : (0 : ℚ) < 2)).mpr sm
  exact (mul_comm _ _).le.trans (h.trans ht)

private theorem p6Atom_le_accepted : (V2.Sound.atom : ℝ) ≤ (V2.Sound.accepted : ℝ) := by
  have hq : V2.Sound.atom ≤ V2.Sound.accepted := by
    unfold V2.Sound.accepted
    have hden : 0 < 1 - base * V2.Sound.atom := by linarith [p6Base_atom_le_half]
    have hden1 : 1 - base * V2.Sound.atom ≤ 1 := by
      have := mul_nonneg (by linarith [base_lower] : (0 : ℚ) ≤ base) atom_nonneg
      linarith
    exact (le_div_iff₀ hden).mpr (mul_le_of_le_one_right atom_nonneg hden1)
  exact_mod_cast hq

private theorem p6Inv_p_le_lines : (Fintype.card M : ℝ)⁻¹ ≤ 1 / (2097152 - 20) := by
  have hM : (Fintype.card M : ℝ) = (2 ^ 31 - 1 : ℝ) := by
    rw [ZMod.card]; norm_num [p]
  rw [hM, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num)

private theorem p6Inv_p_le_trace :
    (Fintype.card M : ℝ)⁻¹ ≤ (Rate.density : ℝ) / (base : ℝ) := by
  have hM : (Fintype.card M : ℝ) = (base : ℝ) := by
    rw [ZMod.card]; norm_num [p, base]
  have hbase : (0 : ℝ) < (base : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 200) base_lower)
    simpa using this
  have h1 : (1 : ℝ) ≤ (Rate.density : ℝ) := by
    have hbf : (0 : ℚ) < base ^ 5 := pow_pos (lt_of_lt_of_le (by norm_num) base_lower) 5
    have ha : (1 : ℚ) ≤ V2.Sound.atom * base ^ 5 := by
      unfold V2.Sound.atom
      have hrad : (0 : ℚ) < (2 : ℚ) ^ 256 := by positivity
      have hceil := Nat.le_ceil ((2 : ℚ) ^ 256 / base ^ 5)
      have hmul := (div_le_iff₀ hbf).mp hceil
      rw [div_mul_eq_mul_div, one_le_div hrad]
      exact hmul
    have hc : (1 : ℚ) ≤ V2.Sound.accepted * base ^ 5 := by
      have hle : V2.Sound.atom ≤ V2.Sound.accepted := by exact_mod_cast p6Atom_le_accepted
      exact ha.trans (mul_le_mul_of_nonneg_right hle hbf.le)
    have hq : (1 : ℚ) ≤ Rate.density := by
      unfold Rate.density
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hc)
    exact_mod_cast hq
  rw [hM, inv_eq_one_div]
  exact div_le_div_of_nonneg_right h1 hbase.le

private theorem p6Inv_f_le_atom : (Fintype.card F : ℝ)⁻¹ ≤ (V2.Sound.atom : ℝ) := by
  have hq : ((Fintype.card F : ℚ))⁻¹ ≤ V2.Sound.atom := by
    have hF : (Fintype.card F : ℚ) = base ^ 5 := by
      rw [← Nat.card_eq_fintype_card, card_f]; norm_num [p, base]
    rw [hF]
    unfold V2.Sound.atom
    have hbf : (0 : ℚ) < base ^ 5 := pow_pos (lt_of_lt_of_le (by norm_num) base_lower) 5
    have hrad : (0 : ℚ) < (2 : ℚ) ^ 256 := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hbf hrad, one_mul]
    exact (div_le_iff₀ hbf).mp (Nat.le_ceil _)
  have hcast := (Rat.cast_le (K := ℝ)).mpr hq
  simpa using hcast

private def p6ScreenM {n d : ℕ} {a : ℝ} (hn : 0 < n) (hd : 1 ≤ d)
    (ha : (Fintype.card M : ℝ)⁻¹ ≤ a) :
    Screen (uniformOfFintype (Trial.Words P6X)) M (M × F) n d a where
  degree j := if j.val = 0 then 1 else 0
  total := by
    have hsum : (∑ j : Fin n, if j.val = 0 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp
      · intro b _ hb; simp [show b.val ≠ 0 from fun h0 => hb (Fin.ext h0)]
      · simp
    omega
  other j i := if j.val = 0 then (0, 0) else (i.2.1.1 - 1, 0)
  point j i := if j.val = 0 then i.2.1.1 else i.2.1.2
  test j e := if j.val = 0 then X - 1 else C e.1
  small j e := by
    split_ifs
    · exact Polynomial.natDegree_X_sub_C_le 1
    · simp
  fresh j g := by
    by_cases hj : j.val = 0
    · let e : Trial.Words P6X ≃ ((Trial.Triple × Trial.ScanWords) × (M × (F × F))) × M :=
        { toFun := fun w => ((w.1, (w.2.1.2, w.2.2)), w.2.1.1)
          invFun := fun z => (z.1.1, ((z.2, z.1.2.1), z.1.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h := p6Chance_equiv e (fun _ => g (0, 0))
      simpa [hj, e] using h.le.trans ha
    · let e : Trial.Words P6X ≃ ((Trial.Triple × Trial.ScanWords) × (M × (F × F))) × M :=
        { toFun := fun w => ((w.1, (w.2.1.1, w.2.2)), w.2.1.2)
          invFun := fun z => (z.1.1, ((z.1.2.1, z.2), z.1.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h := p6Chance_equiv e (fun u => g (u.2.1 - 1, 0))
      simpa [hj, e] using h.le.trans ha

private def p6ChainM {n d : ℕ} {a : ℝ} (hn : 0 < n) (hd : 1 ≤ d)
    (ha : (Fintype.card M : ℝ)⁻¹ ≤ a) : Chain (p6ScreenM hn hd ha) where
  state j i := if j.val = 0 then 1 else i.2.1.1 - 1
  initial _ := one_ne_zero
  index j := if j.val = 0 then 1 else 0
  coeff j i := by
    by_cases hj : j.val = 0
    · simp [p6ScreenM, hj, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
    · simp [p6ScreenM, hj]
  step j i := by
    have hsucc : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
    by_cases hj : j.val = 0
    · simp [p6ScreenM, hj, hsucc, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    · simp [p6ScreenM, hj, hsucc]

private def p6ScreenF {n d : ℕ} {a : ℝ} (hn : 0 < n) (hd : 1 ≤ d)
    (ha : (Fintype.card F : ℝ)⁻¹ ≤ a) :
    Screen (uniformOfFintype (Trial.Words P6X)) F (M × F) n d a where
  degree j := if j.val = 0 then 1 else 0
  total := by
    have hsum : (∑ j : Fin n, if j.val = 0 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp
      · intro b _ hb; simp [show b.val ≠ 0 from fun h0 => hb (Fin.ext h0)]
      · simp
    omega
  other j i := if j.val = 0 then (0, 0) else (0, i.2.2.1 - 1)
  point j i := if j.val = 0 then i.2.2.1 else i.2.2.2
  test j e := if j.val = 0 then X - 1 else C e.2
  small j e := by
    split_ifs
    · exact Polynomial.natDegree_X_sub_C_le 1
    · simp
  fresh j g := by
    by_cases hj : j.val = 0
    · let e : Trial.Words P6X ≃ ((Trial.Triple × Trial.ScanWords) × ((M × M) × F)) × F :=
        { toFun := fun w => ((w.1, (w.2.1, w.2.2.2)), w.2.2.1)
          invFun := fun z => (z.1.1, (z.1.2.1, (z.2, z.1.2.2)))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h := p6Chance_equiv e (fun _ => g (0, 0))
      simpa [hj, e] using h.le.trans ha
    · let e : Trial.Words P6X ≃ ((Trial.Triple × Trial.ScanWords) × ((M × M) × F)) × F :=
        { toFun := fun w => ((w.1, (w.2.1, w.2.2.1)), w.2.2.2)
          invFun := fun z => (z.1.1, (z.1.2.1, (z.1.2.2, z.2)))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h := p6Chance_equiv e (fun u => g (0, u.2.2 - 1))
      simpa [hj, e] using h.le.trans ha

private def p6ChainF {n d : ℕ} {a : ℝ} (hn : 0 < n) (hd : 1 ≤ d)
    (ha : (Fintype.card F : ℝ)⁻¹ ≤ a) : Chain (p6ScreenF hn hd ha) where
  state j i := if j.val = 0 then 1 else i.2.2.1 - 1
  initial _ := one_ne_zero
  index j := if j.val = 0 then 1 else 0
  coeff j i := by
    by_cases hj : j.val = 0
    · simp [p6ScreenF, hj, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
    · simp [p6ScreenF, hj]
  step j i := by
    have hsucc : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
    by_cases hj : j.val = 0
    · simp [p6ScreenF, hj, hsucc, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    · simp [p6ScreenF, hj, hsucc]

private def p6Helpers : Helpers (uniformOfFintype (Trial.Words P6X)) F (V2.Sound.atom : ℝ) where
  x i := i.2.2.1
  y _ := 1
  z _ := 0
  w i := i.2.2.2
  first := by
    let e : Trial.Words P6X ≃ ((Trial.Triple × Trial.ScanWords) × ((M × M) × F)) × F :=
      { toFun := fun w => ((w.1, (w.2.1, w.2.2.2)), w.2.2.1)
        invFun := fun z => (z.1.1, (z.1.2.1, (z.2, z.1.2.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := p6Chance_equiv e (fun _ => (0 : F))
    have hsym : (fun i : Trial.Words P6X => i.2.2.1 = 0) =
        (fun i => (0 : F) = (e i).2) := funext fun _ => propext eq_comm
    rw [hsym]
    exact h.le.trans p6Inv_f_le_atom
  last g := by
    let e : Trial.Words P6X ≃ ((Trial.Triple × Trial.ScanWords) × ((M × M) × F)) × F :=
      { toFun := fun w => ((w.1, (w.2.1, w.2.2.1)), w.2.2.2)
        invFun := fun z => (z.1.1, (z.1.2.1, (z.1.2.2, z.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := p6Chance_equiv e (fun u => g u.2.2 1 0)
    have hsym : (fun i : Trial.Words P6X => i.2.2.2 = g i.2.2.1 1 0) =
        (fun i => g (e i).1.2.2 1 0 = (e i).2) := funext fun _ => propext eq_comm
    rw [hsym]
    exact h.le.trans p6Inv_f_le_atom

theorem f9_trial_publication_joint_probe :
    let maps : Trial.Words P6X → Trial.Attempt := fun _ => p6TapeWith none none
    let run := Trial.trial p6DecodeF maps
    9387089 / 10000000 < chance (uniformOfFintype (Trial.Words P6X))
      (fun i => guard run i = .inr (some i)) ∧
    yes (retry (uniformOfFintype (Trial.Words P6X)) (guard run) noPublication 8 []) <
      1992 / 10 ^ 13 := by
  intro maps run
  exact Trial.publication p6DecodeF maps
    (p6ScreenM (n := 21) (d := 128520) (by decide) (by decide) p6Inv_p_le_lines)
    (p6ScreenM (n := 65) (d := 15870) (by decide) (by decide) p6Inv_p_le_trace)
    (p6ScreenF (n := 18) (d := 47770) (by decide) (by decide) (p6Inv_f_le_atom.trans p6Atom_le_accepted))
    (p6ScreenF (n := 18) (d := 70386) (by decide) (by decide) (p6Inv_f_le_atom.trans p6Atom_le_accepted))
    (p6ChainM (n := 21) (d := 128520) (by decide) (by decide) p6Inv_p_le_lines)
    (p6ChainM (n := 65) (d := 15870) (by decide) (by decide) p6Inv_p_le_trace)
    (p6ChainF (n := 18) (d := 47770) (by decide) (by decide) (p6Inv_f_le_atom.trans p6Atom_le_accepted))
    (p6ChainF (n := 18) (d := 70386) (by decide) (by decide) (p6Inv_f_le_atom.trans p6Atom_le_accepted))
    p6Helpers
    (fun i hc hs _ _ _ _ _ => p6Minors hc hs)

private def p6ConcretePoints : Points where
  x _ := 1
  t _ := 1
  node _ := 1
  kappa := 1
  alpha := 1
  beta := 1
  g _ := 1

private theorem p6Line_one (j bits : ℕ) : V2.ZK.Concrete.line (1 : M) j bits = 1 := by
  unfold V2.ZK.Concrete.line
  apply Finset.prod_eq_one
  intro k _
  split_ifs
  · have hstep : ∀ n : ℕ, (fun y : M => 2 * y ^ 2 - 1)^[n] 1 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [Function.iterate_succ_apply', ih]; ring
    exact hstep k
  · rfl

theorem f9_concrete_matrices_probe (x : V M 8250) :
    3 ≤ (traceMatrix p6ConcretePoints).rank ∧
    64 ≤ (helperMatrix p6ConcretePoints).rank ∧
    64 ≤ (maskMatrix p6ConcretePoints).rank ∧
    Module.finrank F (LinearMap.range (maskMatrix p6ConcretePoints).mulVecLin) <
      Module.finrank F (LinearMap.range (allMask p6ConcretePoints).mulVecLin) ∧
    (∃ z, positive z = 0 ∧ Concrete.terminal ((Concrete.blocks p6ConcretePoints).selected z) = 1) ∧
    Module.finrank F (LinearMap.range (Concrete.blocks p6ConcretePoints).spare) <
      Module.finrank F (LinearMap.range (Concrete.blocks p6ConcretePoints).random) ∧
    observe (fun j => if inactive j then 1 else 0) (freeMap x) = 0 := by
  refine ⟨trace_minor p6ConcretePoints ?_,
          helper_minor p6ConcretePoints one_ne_zero one_ne_zero,
          mask_minor p6ConcretePoints one_ne_zero one_ne_zero,
          mask_strict p6ConcretePoints,
          constant_unit p6ConcretePoints,
          joint_strict p6ConcretePoints,
          balanced x⟩
  change V2.ZK.Concrete.line (1 : M) 240 8 ≠ 0
  rw [p6Line_one]
  exact one_ne_zero

end F9Probes

/-! ### Part 2: F5 Probes (`Payment`, `Copy`, `CopyReader`, `Payload`, `Lift`, `Squeeze`) -/

section F5Probes

private def p6TransferStmt : Payment.Statement where
  transfer := true
  asset := 1
  fee := 37
  amount := 100
  anchor _ := 1
  nullifier _ := 2
  recipient _ := 3
  change _ := 4
  nextRoot _ := 5
  appendIndex := 7
  frontier _ _ := 0
  after _ _ := 0

private def p6WithdrawalStmt : Payment.Statement where
  transfer := false
  asset := 1
  fee := 37
  amount := 100
  anchor _ := 1
  nullifier _ := 2
  recipient _ := 0
  change _ := 4
  nextRoot _ := 5
  appendIndex := 7
  frontier _ _ := 0
  after _ _ := 0

private def p6DummyOpening (val : F) : Air F G where
  terminal _ _ _ _ _ _ _ := val
  weight _ _ _ _ := 0
  inactive _ := 0
  finalEval _ _ := 0
  queryWeight _ _ := 0
  rows _ _ _ _ := 0
  sums _ _ := 0
  maskTotal _ := 0
  link _ _ := 0

private def p6DummyPick : Sampler (Game probeGeometry Record.excluded) Unit :=
  fun _ _ => Classical.arbitrary _

private def p6DummyRest : Auxiliary probeGeometry Unit := fun pre path key i =>
  let z := partialMessages p6Layout pre key path (fun _ => 0)
  let w := coin probeGeometry p6DummyPick path
  play (Game probeGeometry Record.excluded) (p4Strategy (constant probeGeometry z)) i w

theorem f5_payment_transfer_withdrawal_probe
    (w : Coins probeGeometry Record.excluded)
    (v : Tuple F)
    (u : Submission probeGeometry Bytes Unit)
    (b : PathData Unit)
    (hpre : (b .copy 0).pre = u.roots.first.pre)
    (hroot : (b .copy 0).root = u.roots.first.digest) :
    let open0 := p6DummyOpening 0
    RowLayout probeGeometry (Payment.air p6TransferStmt open0) Payment.perm
      (Payment.relation p6TransferStmt probeGeometry) ∧
    RowLayout probeGeometry (Payment.air p6WithdrawalStmt open0) Payment.perm
      (Payment.relation p6WithdrawalStmt probeGeometry) ∧
    (let z := w .copy
     let Lt := Payment.links p6TransferStmt (trace probeGeometry v)
     LogUp probeGeometry (Payment.air p6TransferStmt open0) Record.excluded w Lt z.1 31 0 1 v ∧
     LogUp probeGeometry (Payment.air p6TransferStmt open0) Record.excluded w Lt z.2 32 2 3 v) ∧
    CopyTests probeGeometry (Payment.air p6TransferStmt open0) Record.excluded
      (completed probeGeometry p6Layout u) u.w
      (combine probeGeometry (readPrefix probeGeometry p6Layout p6DummyPick Payload.decode
        (copyAux probeGeometry probeCodes p6TransferStmt p6Layout p6DummyRest)) b)
      (Payment.links p6TransferStmt) := by
  intro open0
  refine ⟨Payment.layout p6TransferStmt probeGeometry open0,
          Payment.layout p6WithdrawalStmt probeGeometry open0,
          Payment.logUp p6TransferStmt probeGeometry open0 w v,
          atCopy probeGeometry probeCodes p6TransferStmt p6Layout p6DummyPick p6DummyRest u b
            hpre hroot open0⟩

/-- Diagnostic: `Payment.air` leaves `opening.terminal` completely unconstrained. Two
    distinct `opening` records with different `terminal` functions both satisfy `RowLayout`. -/
theorem f5_payment_air_opening_unconstrained_diagnostic
    (w : Coins probeGeometry Record.excluded) :
    let o0 := p6DummyOpening 0
    let o1 := p6DummyOpening 1
    (Payment.air p6TransferStmt o0).terminal ≠ (Payment.air p6TransferStmt o1).terminal ∧
    RowLayout probeGeometry (Payment.air p6TransferStmt o0) Payment.perm
      (Payment.relation p6TransferStmt probeGeometry) ∧
    RowLayout probeGeometry (Payment.air p6TransferStmt o1) Payment.perm
      (Payment.relation p6TransferStmt probeGeometry) := by
  intro o0 o1
  refine ⟨?_, Payment.layout p6TransferStmt probeGeometry o0,
              Payment.layout p6TransferStmt probeGeometry o1⟩
  intro h
  have h01 : (0 : F) = 1 :=
    congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h
      (w .copy)) 0) (fun _ => 0)) 0) 0) (fun _ => 0)) (fun _ _ => 0)
  exact zero_ne_one h01

/-- Diagnostic: `Payment.Statement` omits `stmt.payment.validate()` and
    `validate_transition_24` (positive withdrawal amount, `appendIndex < 2^20`, frontier
    update checks). -/
theorem f5_payment_statement_unvalidated_diagnostic :
    let badStmt : Payment.Statement := {
      p6WithdrawalStmt with
      amount := 0
      appendIndex := 2 ^ 20 + 5
    }
    badStmt.transfer = false ∧ badStmt.amount = 0 ∧ 2 ^ 20 ≤ badStmt.appendIndex ∧
    RowLayout probeGeometry (Payment.air badStmt (p6DummyOpening 0)) Payment.perm
      (Payment.relation badStmt probeGeometry) := by
  intro badStmt
  exact ⟨rfl, rfl, by decide, Payment.layout badStmt probeGeometry (p6DummyOpening 0)⟩

/-- Canonical 2,560-byte payload roundtrip and malformed non-canonical limb rejection in
    `Payload.parseFinal`, vs total `Payload.decode`. -/
theorem f5_payload_exact_probe :
    let zeroBytes : Bytes := List.replicate 2560 0
    let badBytes : Bytes := [0xff, 0xff, 0xff, 0x7f] ++ List.replicate 2556 0
    Payload.parseFinal zeroBytes = some (fun _ => 0) ∧
    Payload.decode zeroBytes = (fun _ => 0) ∧
    Payload.parseFinal badBytes = none := by
  intro zeroBytes badBytes
  have hgetZero (t : ℕ) (ht : t < 2560) : zeroBytes[t]? = some 0 := by
    rw [show zeroBytes = List.replicate 2560 0 from rfl, List.getElem?_replicate, if_pos ht]
  have hz : Payload.parseFinal zeroBytes = some (fun _ => 0) := by
    rw [Payload.exactPayload]
    refine ⟨List.length_replicate, fun i j k => ?_⟩
    have hlt := Payload.lastByte i j k
    have h0 : Payload.word zeroBytes (Payload.offset i j k) = 0 := by
      unfold Payload.word
      rw [hgetZero _ (by omega), hgetZero _ (by omega), hgetZero _ (by omega), hgetZero _ (by omega)]
      rfl
    have hzero : Payload.limbs (0 : G) j k = 0 := by
      unfold Payload.limbs Payload.quinticBasis Payload.basis
      simp only [Equiv.trans_apply, Equiv.piCongrRight_apply]
      change (AdjoinRoot.powerBasis quintic_irreducible.ne_zero).basis.repr
        ((AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.repr 0 _) _ = 0
      simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [h0, hzero]; rfl
  refine ⟨hz, Payload.coeffs hz, ?_⟩
  unfold Payload.parseFinal
  split_ifs with hc
  · exfalso
    have h0 := hc.2 0 0 0
    have hw : Payload.word badBytes (Payload.offset 0 0 0) = p := by
      have ho : Payload.offset 0 0 0 = 0 := rfl
      rw [ho, Payload.word]
      have hb0 : badBytes[0]? = some 0xff := rfl
      have hb1 : badBytes[1]? = some 0xff := rfl
      have hb2 : badBytes[2]? = some 0xff := rfl
      have hb3 : badBytes[3]? = some 0x7f := rfl
      rw [hb0, hb1, hb2, hb3]
      decide
    omega
  · rfl

/-- `Squeeze.unmatched` returns `none` when an unmatched length-33 squeeze occurs (no
    fallback), whereas `Reserve.oracleOffer` in Pass 5 still returns the unreserved raw digest
    `(w 0).1`. -/
theorem f5_squeeze_no_fallback_vs_reserve_diagnostic
    (d : Noise p6DecodeF 1) (w : Exchange.Group p6DecodeF 1) (r : Reservoir p6DecodeF 1) :
    let x : Bytes := List.replicate 32 0 ++ [1]
    let u : User := fun _ _ => x
    let offers := exposed p6DecodeF u d w
    let t := byteRun u 1 [] offers
    squeeze p6DecodeF t x r = none ∧ offers 0 = (w 0).1 := by
  intro x u offers t
  have hno : proposed p6DecodeF u 0 (past 0 offers) = none := by
    change (do
      let q := request u 0 (past 0 offers)
      let (j, r0, n) ← locate (history u 0 (past 0 offers)) (digest q 0) 0 8
      let k ← slot p6DecodeF r0 (q.drop 32) n
      if hj : j < 0 then some (⟨j, hj.trans (by decide)⟩, k) else none) = none
    have hh : history u 0 (past 0 offers) = [] := rfl
    rw [hh]
    rfl
  have honce : Exchange.once (proposed p6DecodeF u) 0 (past 0 offers) = none := by
    unfold Exchange.once
    rw [if_neg (by rintro ⟨j, hj, _⟩; exact Nat.not_lt_zero j.val hj), hno]
  have hraw : offers 0 = (w 0).1 := by
    have hr := oracleOffer p6DecodeF u d w 0
    simpa [offers, honce] using hr
  refine ⟨?_, hraw⟩
  rw [unmatched]
  rintro ⟨y, i, _, _, hass⟩
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  have hroute : route p6DecodeF t (0 : Fin 1) = none := by
    have hbr : beforeRead t (0 : Fin 1) = [] := by
      unfold beforeRead t
      change (byteRun u 1 [] offers).drop 1 = []
      rfl
    unfold route
    rw [hbr]
    cases entry t (0 : Fin 1) with
    | none => rfl
    | some p0 => rfl
  simp [assignment, hroute] at hass

/-- Joint instantiation of `Squeeze.noFallback` on any clean or arbitrary `Lift`. -/
theorem f5_lift_and_squeeze_probe
    {Q : ℕ} {u : User} {t : Exchange.Trace} {l : Log Bytes (Raw (v2 p6DecodeF))}
    (v : Lift p6DecodeF u Q t l)
    {x : Bytes} {r : Reservoir p6DecodeF Q} {y : Digest}
    (hs : squeeze p6DecodeF t x r = some y) :
    y = bundle p6DecodeF ((v.calls r.1).2, v.noise r.1) r.2 :=
  noFallback v hs

end F5Probes

/-! ### Part 3: F8 Probes (`Schedule`, `Prior`, `Forest`, `TreeSites`) -/

section F8Probes

private def p6Public : Public M F where
  trace := p6Full.comp p6Free
  O := p6Blocks
  B := 0

private def p6Projection : PrivateDraws.Projection p6Public where
  project := LinearMap.id.codRestrict _ (by
    intro x
    rfl)
  fixes _ := Subtype.ext rfl

private def p6Private : Private p6Public where
  offset _ _ := 0
  batch _ := 0
  linear _ := 0
  constant _ := 0

theorem f8_independent_blocks_probe :
    let pub : Unit → Public M F := fun _ => p6Public
    let priv : ∀ i : Unit, Private (pub i) := fun _ => p6Private
    let encode : List Unit → Unit → Decode M F Bool := fun _ _ _ _ => PMF.pure true
    let error : List Unit → Bool → PMF Bool := fun _ b => PMF.pure b
    let failure : List Unit → PMF Bool := fun _ => PMF.pure false
    let pDist : PMF Bool := PMF.uniformOfFintype Bool
    let g : Bool → Unit ⊕ Option Unit := fun b => if b then .inr (some ()) else .inl ()
    Close (PrivateDraws.hashed p6DecodeF pub (fun _ => p6Projection) priv encode error failure pDist g 8 [])
      (retry pDist g (actual pub priv encode error) 8 [])
      (tail radix + 8 * 3072 * rejected radix orderF ^ 2) :=
  PrivateDraws.independentBlocks p6DecodeF _ (fun _ => p6Projection) _ _ _ _ _ _

/-- Joint instantiation of `Prior.publicDigest` on a concrete causal hidden-DAG `Circuit`
    and `Wiring` (`P5/Tree.lean`) preceded by one unpinned public statement digest read. -/
theorem f8_prior_public_digest_probe
    (h : History (Tree.Input radix) radix 5) (k : Tree.Input radix)
    (payload : Digest → Bool → List UInt8) (ask : Digest → Tree.State radix → Tree.Input radix) :
    let build : Digest → Circuit (Tree.Input radix) (Tree.State radix) (Option (Tree.State radix))
        Digest Digest radix 8 9 4 :=
      fun d => Tree.circuit (payload d) (ask d) 4
    Close (V2.ZK.Hybrid.experiment (execute (prefetch h k).2 (build (prefetch h k).1)))
      (((uniformOfFintype Digest).map (build (h.base k)).observe).bind
        (applyPublic (prefetch h k).2 (build (h.base k)).publicView))
      (cost 8 9 (5 + 1) 4 / (radix : ℝ)) := by
  intro build
  exact publicDigest h k build (fun b => Tree.wire (payload (h.base k)) (ask (h.base k)) b)

/-- Concrete instantiation of `Forest.protects`, `Forest.separate`, `Forest.hidden`, and
    `Forest.sizes`, together with the exact count of the `525,144` non-tree call sites in
    V2's `151,520,064`-site schedule omitted from `Forest`. -/
theorem f8_forest_tree_sites_probe :
    let eLbl : Forest.Label ≃ Fin 150994944 :=
      Fintype.equivFinOfCardEq Forest.sizes.2
    let x : Forest.Label → Digest := fun l => ⟨(eLbl l).val, by
      have := (eLbl l).isLt; unfold radix; omega⟩
    let payload : Forest.Payload := fun _ _ _ => 1
    let s0 : Forest.Site := ((0, 0), .inl ⟨0, by unfold N; decide⟩)
    let opened : Forest.Tree → Forest.Leaf → Prop := fun _ _ => False
    let through : Forest.Tree → Forest.Parent → Prop := fun _ _ => False
    Forest.field (Forest.key x payload s0) = x (Forest.pin s0) ∧
    Function.Injective (Forest.key x payload) ∧
    ¬ Forest.visible opened through (Forest.pin s0) ∧
    Fintype.card Forest.Site = 150994920 ∧
    Fintype.card Forest.Label = 150994944 ∧
    150994920 + 525144 = 151520064 ∧
    150994944 - 150994920 = 24 := by
  intro eLbl x payload s0 opened through
  have hx : Function.Injective x := by
    intro a b hab
    have hval : (eLbl a).val = (eLbl b).val := by
      have hv := congrArg Fin.val hab
      simpa [x] using hv
    exact eLbl.injective (Fin.ext hval)
  refine ⟨Forest.protects x payload s0,
          Forest.separate x payload hx,
          Forest.hidden opened through s0 (by simp [Forest.publish, s0]),
          Forest.sizes.1,
          Forest.sizes.2,
          by decide,
          by decide⟩

end F8Probes

/-! ### Part 4b: F6 Joint Instantiation and Uncounted-Callback Diagnostic -/

section F6Probes

private def p6DummyBook : Book (Game probeGeometry Record.excluded) Bytes Unit :=
  fun pre _ i =>
    let z := partialMessages p6Layout pre (.leaf []) [] (fun _ => 0)
    let w := coin probeGeometry p6DummyPick []
    play (Game probeGeometry Record.excluded) (p4Strategy (constant probeGeometry z)) i w

theorem f6_metered_win_transform_probe
    (bch : BCH25_Theorem_4_6 G)
    (scan : Scan)
    (T : Messages M F G) (w : Coins probeGeometry Record.excluded)
    (perm : IOP.Row ≃ IOP.Row) (R : Relation M F)
    (u : Submission probeGeometry Bytes Unit)
    (policy : Policy Bytes Unit) (Q : ℕ) :
    let d := Dense.Metered.data probeGeometry T w perm R
    let submit : Log Bytes Unit → Submission probeGeometry Bytes Unit → Prop := fun _ _ => False
    V2.Dense.Agreement probeGeometry Record.excluded T w perm R d ∧
    ((Dense.Metered.run d scan).1 = (Dense.run d scan).1 ∧ (Dense.Metered.run d scan).2.bounded) ∧
    ((Sound.RO.Metered.recover probeGeometry p6Layout scan u).2.1.bounded ∧
      (Sound.RO.Metered.recover probeGeometry p6Layout scan u).2.2 ≤
        Sound.RO.Metered.comparisons u.roots) ∧
    (∀ (b : Test → ℚ) (_ : ∀ i, 0 ≤ b i) (_ : ∀ i, Density (p6DummyPick i) (b i))
       {ε : ℚ} (_ : ∀ i, b i * Sound.cost i ≤ ε),
      prob (event fun tape =>
        let l := RO.run policy Q [] tape
        RO.win probeGeometry p6Layout scan submit l ∨
          Sound.RO.Metered.win probeGeometry p6Layout scan submit l) ≤ Q * ε + J Q) := by
  intro d submit
  let restore : Restoration probeGeometry p6Layout submit p6DummyPick p6DummyBook probeCodes :=
    ⟨fun _ _ hs _ _ => False.elim hs⟩
  refine ⟨Dense.Metered.agreement probeGeometry T w perm R,
          Dense.Metered.runSpec d scan,
          Sound.RO.Metered.counts probeGeometry p6Layout scan u,
          fun b hnn hdens _ hcap =>
            Sound.RO.Metered.transform probeGeometry p6Layout scan submit p6DummyPick p6DummyBook
              probeCodes restore bch b hnn hdens hcap policy Q⟩

/-- Diagnostic: `Dense.Metered.Counts` charges `tests = N` regardless of the arithmetic
    work inside `d.good`, `d.left`, `d.right`, `d.down`, `d.move`, or `d.check`. -/
theorem f6_uncounted_callback_diagnostic (scan : Scan) :
    let dTrivial : Dense.Data M M := {
      good := fun _ => false
      left := fun _ _ => 0
      right := fun _ _ => 0
      down := id
      move := id
      check := fun _ => false
    }
    let dPoly : Dense.Data M M := {
      good := fun i => decide (((i.1.val : M) ^ 256 + 1) = ((i.1.val : M) ^ 256))
      left := fun i j => ((i.1.val + j.1.val : ℕ) : M) ^ 100
      right := fun i j => ((i.2.val + j.1.val : ℕ) : M) ^ 100
      down := fun x => x ^ 50
      move := Payment.perm
      check := fun _ => false
    }
    (Dense.Metered.run dTrivial scan).2 = (Dense.Metered.run dPoly scan).2 ∧
    (Dense.Metered.run dTrivial scan).2.tests = N := by
  intro dTrivial dPoly
  have hg : dPoly.good = fun _ => false := by
    funext i
    simp [dPoly]
  have h1 := (Dense.Metered.runSpec dTrivial scan).2.1
  have hf1 : Dense.Metered.filter dTrivial.good scan.order [] 0 = ([], N) := by
    rw [Dense.Metered.filterSpec, List.reverse_nil, List.nil_append, Nat.zero_add,
      (Cost.scan_limit scan).1]
    simp [dTrivial]
  have hf2 : Dense.Metered.filter dPoly.good scan.order [] 0 = ([], N) := by
    rw [hg]
    exact hf1
  refine ⟨?_, h1⟩
  simp [Dense.Metered.run, hf1, hf2]

end F6Probes

end

#print axioms f6_metered_computable_eval
#print axioms f9_chain_catches_zero_poly
#print axioms f9_noPublication_counts_scan_abort
#print axioms f9_trial_publication_joint_probe
#print axioms f9_concrete_matrices_probe
#print axioms f5_payment_transfer_withdrawal_probe
#print axioms f5_payment_air_opening_unconstrained_diagnostic
#print axioms f5_payment_statement_unvalidated_diagnostic
#print axioms f5_payload_exact_probe
#print axioms f5_squeeze_no_fallback_vs_reserve_diagnostic
#print axioms f5_lift_and_squeeze_probe
#print axioms f8_independent_blocks_probe
#print axioms f8_prior_public_digest_probe
#print axioms f8_forest_tree_sites_probe
#print axioms f6_metered_win_transform_probe
#print axioms f6_uncounted_callback_diagnostic

end V2.Referee.P6
