import AspisHonestWideW1X
import AspisHonestMaskedW1

/-! W4, part 2: W3 (masks) joined with W1X (QM31 challenges on the embedded trace).

The committed trace of the Rust prover (codex/demo-relayer-20261201 at ca8ecf2f3c4, under crates/),
read before writing this module:
* aspis-r1-cost-probe/src/prover.rs `prove_masked_with_attempt`: the c1 masks are applied to a
  clone of `compiled.semantic_c1` by `apply_pool_v1_pair_forest_mask_material_v1`; `d` comes from
  `derive_pool_v1_pair_forest_zero_factor_d_with_digest`; `g` and the H1 padding come from the
  applied material. All are passed to host_semantic.rs `build_with_material`.
* host_semantic.rs `build_with_helper_mode` takes `c1 : &[Vec<M31>; 26]` (the sixteen masked C1
  columns, then the ten mask-only columns) and `d, g : &[QM31; 1024]`. `first_columns` commits
  columns 0..25 as `Column::Base` (M31) and `d` as `Column::Extension`; `semantic_columns` lifts
  columns 0..25 from M31 (`lift_column`) and places h1 at 26, g at 27, d at 28.
* aspis-prover/src/state_only_hiding.rs: `StateOnlyMaskMaterial.c1 : Vec<M31>`,
  `mask_only_c1 : [Vec<M31>; 10]`, `g, h1_padding : Vec<QM31>`; `add_cell_mask` adds an M31 mask
  to an M31 cell of `trace.c1`, and `balance_m31_copy_inactive` overwrites an M31 cell.
* aspis-prover/src/state_only_entropy.rs `derive_pool_v1_zero_factor_d`: 1024 QM31 draws, then the
  first copy-inactive row is overwritten with minus the sum of the other inactive rows.
* The helper is built from the UNMASKED `compiled.trace` (`build_pool_v1_pair_forest_copy_helper_v1`),
  and the native `no_pole` reads the unmasked `compiled.trace` too.

So the committed columns 0..25 are the image of an M31 trace and only 26 (h1), 27 (g) and 28 (d)
are QM31. `committed C g d` below is that trace before the helper: `C` is any M31 trace (the
masked C1 columns and the mask-only columns), embedded; g and d are arbitrary QM31 columns
placed at 27 and 28 by `liftQ`. Column 26 of `committed` is overwritten by `withHelper`.

`BaseTyped embed.fieldRange` of `committed C g d` is proved, not assumed. `Agree` (W3) of
`committed C g d` with the embedded model trace follows from `Agree C (traceOf ..)` over M31: on a
non-mask cell the column is below 26 or equal to 26 (27 and 28 are mask cells). The off-pole
premise stays on the unmasked trace, which is what the Rust `no_pole` reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.MaskedWideW4
open R0P R0P.SemSource R0P.Mask R0P.Sumcheck AspisR1 AspisRefine.HonestCopyHelper
open AspisRefine.HonestHelperW2 AspisRefine.CompleteV2.Arith AspisRefine.WideW1X
open AspisRefine.HonestMaskReads
open AspisV8R15.ExactTowerBase AspisWideTower

/-- The committed trace before the helper: columns other than 27 and 28 are the embedded M31
trace `C`; g at 27 and d at 28 are QM31 columns lifted to `WideExact`. -/
def committed (C : Trace M31) (g d : Fin 1024 → QM31Exact) : Trace E :=
  fun c b => if c.val = 27 then liftQ (g b) else if c.val = 28 then liftQ (d b) else embed (C c b)

theorem committed_low (C : Trace M31) (g d : Fin 1024 → QM31Exact) (c : Fin 29) (b : Fin 1024)
    (h27 : c.val ≠ 27) (h28 : c.val ≠ 28) : committed C g d c b = embed (C c b) := by
  simp only [committed, if_neg h27, if_neg h28]

/-- Columns 0..25 of the committed trace are base-typed, for every M31 trace and every QM31 g, d. -/
theorem baseTyped_committed (C : Trace M31) (g d : Fin 1024 → QM31Exact) :
    BaseTyped embed.fieldRange (committed C g d) := by
  intro c hc b
  rw [committed_low C g d c b (by omega) (by omega)]
  exact embed.mem_fieldRange_self _

/-- Over M31, `C` agrees with the model trace off the mask cells; then the committed wide trace
agrees with the embedded model trace off the mask cells, whatever g and d are. -/
theorem agree_committed (C T : Trace M31) (g d : Fin 1024 → QM31Exact) (hM : Agree C T) :
    Agree (committed C g d) (mapTrace embed T) := by
  intro c b hc
  have h27 : c.val ≠ 27 := fun h => hc (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have h28 : c.val ≠ 28 := fun h => hc (Or.inr (Or.inl ⟨by omega, by omega⟩))
  rw [committed_low C g d c b h27 h28]
  show embed (C c b) = embed (T c b)
  rw [hM c b hc]

/-! ### W1 and W2 on the masked committed trace, at QM31 challenges -/

theorem production_balance_withdrawal_masked_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) (C : Trace M31) (g d : Fin 1024 → QM31Exact)
    (hM : Agree C (traceOf x w h.1 hv))
    (hpole : OffPole lam chi (mapTrace embedQ (traceOf x w h.1 hv))) :
    ProductionHolds (pubE x) (liftQ lam) (liftQ chi)
        (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)) ∧
      CopyLinkBalance (pubE x) (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)) :=
  masked_of_unmasked (pubE x) (liftQ lam) (liftQ chi) pad pad (traceE x w h hv) (committed C g d)
    (agree_committed C _ g d hM) (production_balance_wallet_wide x w h hv lam chi pad hpole)

theorem production_balance_transfer_masked_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) (C : Trace M31) (g d : Fin 1024 → QM31Exact)
    (hM : Agree C (traceOfT x w h hv))
    (hpole : OffPole lam chi (mapTrace embedQ (traceOfT x w h hv))) :
    ProductionHolds (pubE x) (liftQ lam) (liftQ chi)
        (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)) ∧
      CopyLinkBalance (pubE x) (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)) :=
  masked_of_unmasked (pubE x) (liftQ lam) (liftQ chi) pad pad (traceET x w h hv) (committed C g d)
    (agree_committed C _ g d hM) (production_balance_transfer_wide x w h hv lam chi pad hpole)

theorem production_balance_withdrawal_masked_wide_total (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) (C : Trace M31) (g d : Fin 1024 → QM31Exact)
    (hM : Agree C (traceOf x w h.1 hv)) :
    ProductionHolds (pubE x) (liftQ lam) (liftQ chi)
        (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)) ∧
      CopyLinkBalance (pubE x) (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)) :=
  masked_of_unmasked (pubE x) (liftQ lam) (liftQ chi) pad pad (traceE x w h hv) (committed C g d)
    (agree_committed C _ g d hM) (production_balance_wallet_wide_total x w h hv lam chi pad)

theorem production_balance_transfer_masked_wide_total (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) (C : Trace M31) (g d : Fin 1024 → QM31Exact)
    (hM : Agree C (traceOfT x w h hv)) :
    ProductionHolds (pubE x) (liftQ lam) (liftQ chi)
        (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)) ∧
      CopyLinkBalance (pubE x) (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)) :=
  masked_of_unmasked (pubE x) (liftQ lam) (liftQ chi) pad pad (traceET x w h hv) (committed C g d)
    (agree_committed C _ g d hM) (production_balance_transfer_wide_total x w h hv lam chi pad)

theorem semantic_accept_withdrawal_masked_total (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : E) (alpha : Fin 10 → E)
    (pad : Fin 1024 → E) (hp : ProverPad pad)
    (C : Trace M31) (g d : Fin 1024 → QM31Exact) (hM : Agree C (traceOf x w h.1 hv)) :
    let B := ConcretePackBasis.basis
    let preE : Fin 14 → E := fun i => liftQ (pre i)
    let t := withHelper (pubE x) (preE 0) (preE 1) pad (committed C g d)
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi (pubE x) B t preE eta)
      (maskTotal (maskClaimsR0 B) pi t)
      (HonestSemanticSumcheck.polys B pi (pubE x) t preE eta alpha) alpha := by
  obtain ⟨hprod, hbal⟩ :=
    production_balance_withdrawal_masked_wide_total x w h hv (pre 0) (pre 1) pad C g d hM
  exact semantic_accept_helper ConcretePackBasis.basis pi (pubE x) (committed C g d)
    (fun i => liftQ (pre i)) eta alpha pad hp (baseTyped_committed C g d)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

theorem semantic_accept_transfer_masked_total (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : E) (alpha : Fin 10 → E)
    (pad : Fin 1024 → E) (hp : ProverPad pad)
    (C : Trace M31) (g d : Fin 1024 → QM31Exact) (hM : Agree C (traceOfT x w h hv)) :
    let B := ConcretePackBasis.basis
    let preE : Fin 14 → E := fun i => liftQ (pre i)
    let t := withHelper (pubE x) (preE 0) (preE 1) pad (committed C g d)
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi (pubE x) B t preE eta)
      (maskTotal (maskClaimsR0 B) pi t)
      (HonestSemanticSumcheck.polys B pi (pubE x) t preE eta alpha) alpha := by
  obtain ⟨hprod, hbal⟩ :=
    production_balance_transfer_masked_wide_total x w h hv (pre 0) (pre 1) pad C g d hM
  exact semantic_accept_helper ConcretePackBasis.basis pi (pubE x) (committed C g d)
    (fun i => liftQ (pre i)) eta alpha pad hp (baseTyped_committed C g d)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

theorem helper_facts_withdrawal_masked_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) (hp : ProverPad pad)
    (C : Trace M31) (g d : Fin 1024 → QM31Exact) (hM : Agree C (traceOf x w h.1 hv))
    (hpole : OffPole lam chi (mapTrace embedQ (traceOf x w h.1 hv))) :
    let t := withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)
    (ProductionHolds (pubE x) (liftQ lam) (liftQ chi) t ∧ CopyLinkBalance (pubE x) t) ∧
    (∀ r, t 26 r = helperBase (pubE x) (liftQ lam) (liftQ chi) (committed C g d) r +
      PTOP.LateRows.balanced inactiveB (padColumn pad) (rowBits r)) ∧
    (∀ r ∈ copyInactiveRows, helperBase (pubE x) (liftQ lam) (liftQ chi) (committed C g d) r = 0) ∧
    ¬ CopyActiveRow (rowOf zeroRow) ∧
    bsumB 10 (fun b => t 26 (rowOf b)) = 0 ∧
    bsumB 10 (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
      t 26 (rowOf b)) = 0 := by
  have hw := production_balance_withdrawal_masked_wide x w h hv lam chi pad C g d hM hpole
  have hbal : CopyLinkBalance (pubE x) (committed C g d) := (balance_withHelper _ _ _ _ _).mp hw.2
  exact ⟨hw, helper_facts (pubE x) (liftQ lam) (liftQ chi) pad _ hp hbal⟩

theorem helper_facts_transfer_masked_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) (hp : ProverPad pad)
    (C : Trace M31) (g d : Fin 1024 → QM31Exact) (hM : Agree C (traceOfT x w h hv))
    (hpole : OffPole lam chi (mapTrace embedQ (traceOfT x w h hv))) :
    let t := withHelper (pubE x) (liftQ lam) (liftQ chi) pad (committed C g d)
    (ProductionHolds (pubE x) (liftQ lam) (liftQ chi) t ∧ CopyLinkBalance (pubE x) t) ∧
    (∀ r, t 26 r = helperBase (pubE x) (liftQ lam) (liftQ chi) (committed C g d) r +
      PTOP.LateRows.balanced inactiveB (padColumn pad) (rowBits r)) ∧
    (∀ r ∈ copyInactiveRows, helperBase (pubE x) (liftQ lam) (liftQ chi) (committed C g d) r = 0) ∧
    ¬ CopyActiveRow (rowOf zeroRow) ∧
    bsumB 10 (fun b => t 26 (rowOf b)) = 0 ∧
    bsumB 10 (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
      t 26 (rowOf b)) = 0 := by
  have hw := production_balance_transfer_masked_wide x w h hv lam chi pad C g d hM hpole
  have hbal : CopyLinkBalance (pubE x) (committed C g d) := (balance_withHelper _ _ _ _ _).mp hw.2
  exact ⟨hw, helper_facts (pubE x) (liftQ lam) (liftQ chi) pad _ hp hbal⟩

/-! ### W4 part 1 on the masked committed trace at the concrete packing basis -/

theorem semantic_accept_withdrawal_masked (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : E) (alpha : Fin 10 → E)
    (pad : Fin 1024 → E) (hp : ProverPad pad)
    (C : Trace M31) (g d : Fin 1024 → QM31Exact) (hM : Agree C (traceOf x w h.1 hv))
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOf x w h.1 hv))) :
    let B := ConcretePackBasis.basis
    let preE : Fin 14 → E := fun i => liftQ (pre i)
    let t := withHelper (pubE x) (preE 0) (preE 1) pad (committed C g d)
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi (pubE x) B t preE eta)
      (maskTotal (maskClaimsR0 B) pi t)
      (HonestSemanticSumcheck.polys B pi (pubE x) t preE eta alpha) alpha := by
  obtain ⟨hprod, hbal⟩ :=
    production_balance_withdrawal_masked_wide x w h hv (pre 0) (pre 1) pad C g d hM hpole
  exact semantic_accept_helper ConcretePackBasis.basis pi (pubE x) (committed C g d)
    (fun i => liftQ (pre i)) eta alpha pad hp (baseTyped_committed C g d)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

theorem semantic_accept_transfer_masked (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : E) (alpha : Fin 10 → E)
    (pad : Fin 1024 → E) (hp : ProverPad pad)
    (C : Trace M31) (g d : Fin 1024 → QM31Exact) (hM : Agree C (traceOfT x w h hv))
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOfT x w h hv))) :
    let B := ConcretePackBasis.basis
    let preE : Fin 14 → E := fun i => liftQ (pre i)
    let t := withHelper (pubE x) (preE 0) (preE 1) pad (committed C g d)
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi (pubE x) B t preE eta)
      (maskTotal (maskClaimsR0 B) pi t)
      (HonestSemanticSumcheck.polys B pi (pubE x) t preE eta alpha) alpha := by
  obtain ⟨hprod, hbal⟩ :=
    production_balance_transfer_masked_wide x w h hv (pre 0) (pre 1) pad C g d hM hpole
  exact semantic_accept_helper ConcretePackBasis.basis pi (pubE x) (committed C g d)
    (fun i => liftQ (pre i)) eta alpha pad hp (baseTyped_committed C g d)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

theorem originalTotal_withdrawal_masked (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (pre : Fin 14 → QM31Exact) (pad : Fin 1024 → E) (hp : ProverPad pad)
    (C : Trace M31) (g d : Fin 1024 → QM31Exact) (hM : Agree C (traceOf x w h.1 hv))
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOf x w h.1 hv))) :
    originalTotal (pubE x) ConcretePackBasis.basis
      (withHelper (pubE x) (liftQ (pre 0)) (liftQ (pre 1)) pad (committed C g d))
      (fun i => liftQ (pre i)) = 0 := by
  obtain ⟨hprod, hbal⟩ :=
    production_balance_withdrawal_masked_wide x w h hv (pre 0) (pre 1) pad C g d hM hpole
  exact originalTotal_helper ConcretePackBasis.basis (pubE x) (committed C g d)
    (fun i => liftQ (pre i)) pad hp (baseTyped_committed C g d)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

theorem originalTotal_transfer_masked (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (pre : Fin 14 → QM31Exact) (pad : Fin 1024 → E) (hp : ProverPad pad)
    (C : Trace M31) (g d : Fin 1024 → QM31Exact) (hM : Agree C (traceOfT x w h hv))
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOfT x w h hv))) :
    originalTotal (pubE x) ConcretePackBasis.basis
      (withHelper (pubE x) (liftQ (pre 0)) (liftQ (pre 1)) pad (committed C g d))
      (fun i => liftQ (pre i)) = 0 := by
  obtain ⟨hprod, hbal⟩ :=
    production_balance_transfer_masked_wide x w h hv (pre 0) (pre 1) pad C g d hM hpole
  exact originalTotal_helper ConcretePackBasis.basis (pubE x) (committed C g d)
    (fun i => liftQ (pre i)) pad hp (baseTyped_committed C g d)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

/-! ### The additive form: every M31 mask value `m` (W3 `maskedBy`) -/

theorem semantic_accept_withdrawal_maskedBy (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : E) (alpha : Fin 10 → E)
    (pad : Fin 1024 → E) (hp : ProverPad pad)
    (m : Fin 29 → Fin 1024 → M31) (g d : Fin 1024 → QM31Exact)
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOf x w h.1 hv))) :
    let B := ConcretePackBasis.basis
    let preE : Fin 14 → E := fun i => liftQ (pre i)
    let t := withHelper (pubE x) (preE 0) (preE 1) pad
      (committed (maskedBy (traceOf x w h.1 hv) m) g d)
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi (pubE x) B t preE eta)
      (maskTotal (maskClaimsR0 B) pi t)
      (HonestSemanticSumcheck.polys B pi (pubE x) t preE eta alpha) alpha :=
  semantic_accept_withdrawal_masked x w h hv pi pre eta alpha pad hp _ g d
    (agree_maskedBy _ m) hpole

theorem semantic_accept_transfer_maskedBy (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : E) (alpha : Fin 10 → E)
    (pad : Fin 1024 → E) (hp : ProverPad pad)
    (m : Fin 29 → Fin 1024 → M31) (g d : Fin 1024 → QM31Exact)
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOfT x w h hv))) :
    let B := ConcretePackBasis.basis
    let preE : Fin 14 → E := fun i => liftQ (pre i)
    let t := withHelper (pubE x) (preE 0) (preE 1) pad
      (committed (maskedBy (traceOfT x w h hv) m) g d)
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi (pubE x) B t preE eta)
      (maskTotal (maskClaimsR0 B) pi t)
      (HonestSemanticSumcheck.polys B pi (pubE x) t preE eta alpha) alpha :=
  semantic_accept_transfer_masked x w h hv pi pre eta alpha pad hp _ g d
    (agree_maskedBy _ m) hpole

#print axioms committed_low
#print axioms baseTyped_committed
#print axioms agree_committed
#print axioms production_balance_withdrawal_masked_wide
#print axioms production_balance_transfer_masked_wide
#print axioms helper_facts_withdrawal_masked_wide
#print axioms helper_facts_transfer_masked_wide
#print axioms semantic_accept_withdrawal_masked
#print axioms semantic_accept_transfer_masked
#print axioms originalTotal_withdrawal_masked
#print axioms originalTotal_transfer_masked
#print axioms semantic_accept_withdrawal_maskedBy
#print axioms semantic_accept_transfer_maskedBy
end AspisRefine.MaskedWideW4
