import AspisHonestWideTransportW1X
import AspisHonestSemanticW4
import AspisHonestWalletHonest
import AspisHonestCopyHelperT
import R1PublicBaseMap
import R1ConcretePackBasis

/-! W1X, part 2: W1 and W2 for the embedded W1 traces at QM31 challenges, and W4 part 1 at the
concrete packing basis.

The trace is `mapTrace embed (traceOf ..)` (resp. `traceOfT`), with
`embed = ExactBaseProjection.embed : M31Exact →+* WideExact` (the map the soundness side's
`R1ConcreteSpendExtraction.of_production` uses), and the public is `SpendDataMap.mapPublic embed x`.
The challenges are QM31 values `lam chi : QM31Exact`, placed in `WideExact` by the algebra map
`liftQ`. `embed` is `liftQ` after `embedQ : M31Exact →+* QM31Exact` by definition, so the
off-pole premise is stated over QM31, on the trace embedded in QM31, and carried to `WideExact` by
`offPole_map` (injectivity of `liftQ`).

Sources of each conjunct:
* seven non-copy families: proved over M31 in W1 (`production_balanceG`/`production_balanceT`,
  at the statement `x` via `statementG_ofSpend`/`statementT_ofSpend`), transported by
  `seven_map embed`;
* copy family at the run's lam, chi: `copy_holds_helper` at `WideExact` (field-generic, W1 round
  6), from the transported off-pole condition;
* copy balance: proved over M31 in W1 (`balanceG`/`balanceT`), transported by `balance_map embed`;
* W2: `helper_facts` (field-generic) at `WideExact`;
* W4 part 1: `semantic_accept_helper` with `ConcretePackBasis.basis : PackBasis embed.fieldRange`,
  `baseTyped_map embed`, `PublicBaseMap.mapPublic_base embed`.

Premises: the wallet-honest instance and `x.variant`, `ProverPad pad` (every sampler output), and
`OffPole` over QM31. No premise was added relative to W1/W2; the off-pole premise moved from
M31 challenges to QM31 challenges (the prover's real challenge field). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.WideW1X
open R0P R0P.SemSource R0P.Mask R0P.Sumcheck AspisR1 AspisRefine.HonestCopyHelper
open AspisRefine.HonestHelperW2 AspisRefine.CompleteV2.Arith
open AspisV8R15.ExactTowerBase AspisWideTower

abbrev M31 := HonestSpend.M31
abbrev E := WideExact

/-- M31 into QM31 (the two nested quadratic steps). -/
abbrev embedQ : M31Exact →+* QM31Exact :=
  (algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)

/-- QM31 into the exact wide tower. -/
abbrev liftQ : QM31Exact →+* WideExact := algebraMap QM31Exact WideExact

abbrev embed : M31Exact →+* WideExact := ExactBaseProjection.embed

theorem embed_eq : embed = liftQ.comp embedQ := rfl

/-- The embedded public and traces. -/
abbrev pubE (x : Public M31) : Public E := SpendDataMap.mapPublic embed x

abbrev traceE (x : Public M31) (w : SpendRelation.Wspend) (h : HonestWallet.WalletHonest x w)
    (hv : x.variant = .withdrawal) : Trace E :=
  mapTrace embed (traceOf x w h.1 hv)

abbrev traceET (x : Public M31) (w : SpendRelation.Wspend) (h : HonestWallet.WalletHonest x w)
    (hv : x.variant = .privateTransfer) : Trace E :=
  mapTrace embed (traceOfT x w h hv)

/-! ### Over M31: the seven families and the balance, without any challenge -/

theorem m31_withdrawal (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal) :
    SevenHolds x (traceOf x w h.1 hv) ∧ CopyLinkBalance x (traceOf x w h.1 hv) := by
  have hg := HonestPlacedClosure.production_balanceG (HonestSpend.ofSpend x w h.1 hv) 0
  rw [HonestSpend.statementG_ofSpend] at hg
  exact ⟨seven_of_production _ _ _ _ hg.1, hg.2⟩

theorem m31_transfer (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer) :
    SevenHolds x (traceOfT x w h hv) ∧ CopyLinkBalance x (traceOfT x w h hv) := by
  have hg := HonestPlacedClosure.production_balanceT (HonestSpend.ofSpendT x w h hv)
    (change_sentinelT x w h hv) 0
  rw [HonestSpend.statementT_ofSpend] at hg
  exact ⟨seven_of_production _ _ _ _ hg.1, hg.2⟩

/-! ### The off-pole condition from QM31 to WideExact -/

theorem offPole_wide (lam chi : QM31Exact) (A : Trace M31)
    (hpole : OffPole lam chi (mapTrace embedQ A)) :
    OffPole (liftQ lam) (liftQ chi) (mapTrace embed A) :=
  offPole_map liftQ lam chi (mapTrace embedQ A) hpole

/-! ### W1 at WideExact, QM31 challenges -/

theorem production_balance_wallet_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (lam chi : QM31Exact) (pad : Fin 1024 → E)
    (hpole : OffPole lam chi (mapTrace embedQ (traceOf x w h.1 hv))) :
    ProductionHolds (pubE x) (liftQ lam) (liftQ chi)
        (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceE x w h hv)) ∧
      CopyLinkBalance (pubE x) (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceE x w h hv)) := by
  obtain ⟨h7, hb⟩ := m31_withdrawal x w h hv
  exact ⟨production_withHelper _ _ _ pad _ (seven_map embed x _ h7)
      (offPole_wide lam chi _ hpole),
    (balance_withHelper _ _ _ _ _).mpr (balance_map embed x _ hb)⟩

theorem production_balance_transfer_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : QM31Exact) (pad : Fin 1024 → E)
    (hpole : OffPole lam chi (mapTrace embedQ (traceOfT x w h hv))) :
    ProductionHolds (pubE x) (liftQ lam) (liftQ chi)
        (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceET x w h hv)) ∧
      CopyLinkBalance (pubE x) (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceET x w h hv)) := by
  obtain ⟨h7, hb⟩ := m31_transfer x w h hv
  exact ⟨production_withHelper _ _ _ pad _ (seven_map embed x _ h7)
      (offPole_wide lam chi _ hpole),
    (balance_withHelper _ _ _ _ _).mpr (balance_map embed x _ hb)⟩

theorem production_balance_wallet_wide_total (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) :
    ProductionHolds (pubE x) (liftQ lam) (liftQ chi)
        (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceE x w h hv)) ∧
      CopyLinkBalance (pubE x) (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceE x w h hv)) := by
  obtain ⟨h7, hb⟩ := m31_withdrawal x w h hv
  exact ⟨production_withHelper_total _ _ _ pad _ (seven_map embed x _ h7),
    (balance_withHelper _ _ _ _ _).mpr (balance_map embed x _ hb)⟩

theorem production_balance_transfer_wide_total (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) :
    ProductionHolds (pubE x) (liftQ lam) (liftQ chi)
        (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceET x w h hv)) ∧
      CopyLinkBalance (pubE x) (withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceET x w h hv)) := by
  obtain ⟨h7, hb⟩ := m31_transfer x w h hv
  exact ⟨production_withHelper_total _ _ _ pad _ (seven_map embed x _ h7),
    (balance_withHelper _ _ _ _ _).mpr (balance_map embed x _ hb)⟩

/-! ### W2 at WideExact, QM31 challenges -/

theorem helper_facts_withdrawal_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) (hp : ProverPad pad)
    (hpole : OffPole lam chi (mapTrace embedQ (traceOf x w h.1 hv))) :
    let t := withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceE x w h hv)
    (ProductionHolds (pubE x) (liftQ lam) (liftQ chi) t ∧ CopyLinkBalance (pubE x) t) ∧
    (∀ r, t 26 r = helperBase (pubE x) (liftQ lam) (liftQ chi) (traceE x w h hv) r +
      PTOP.LateRows.balanced inactiveB (padColumn pad) (rowBits r)) ∧
    (∀ r ∈ copyInactiveRows, helperBase (pubE x) (liftQ lam) (liftQ chi) (traceE x w h hv) r = 0) ∧
    ¬ CopyActiveRow (rowOf zeroRow) ∧
    bsumB 10 (fun b => t 26 (rowOf b)) = 0 ∧
    bsumB 10 (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
      t 26 (rowOf b)) = 0 := by
  have hw := production_balance_wallet_wide x w h hv lam chi pad hpole
  have hbal : CopyLinkBalance (pubE x) (traceE x w h hv) := (balance_withHelper _ _ _ _ _).mp hw.2
  exact ⟨hw, helper_facts (pubE x) (liftQ lam) (liftQ chi) pad _ hp hbal⟩

theorem helper_facts_transfer_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : QM31Exact) (pad : Fin 1024 → E) (hp : ProverPad pad)
    (hpole : OffPole lam chi (mapTrace embedQ (traceOfT x w h hv))) :
    let t := withHelper (pubE x) (liftQ lam) (liftQ chi) pad (traceET x w h hv)
    (ProductionHolds (pubE x) (liftQ lam) (liftQ chi) t ∧ CopyLinkBalance (pubE x) t) ∧
    (∀ r, t 26 r = helperBase (pubE x) (liftQ lam) (liftQ chi) (traceET x w h hv) r +
      PTOP.LateRows.balanced inactiveB (padColumn pad) (rowBits r)) ∧
    (∀ r ∈ copyInactiveRows, helperBase (pubE x) (liftQ lam) (liftQ chi) (traceET x w h hv) r = 0) ∧
    ¬ CopyActiveRow (rowOf zeroRow) ∧
    bsumB 10 (fun b => t 26 (rowOf b)) = 0 ∧
    bsumB 10 (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
      t 26 (rowOf b)) = 0 := by
  have hw := production_balance_transfer_wide x w h hv lam chi pad hpole
  have hbal : CopyLinkBalance (pubE x) (traceET x w h hv) := (balance_withHelper _ _ _ _ _).mp hw.2
  exact ⟨hw, helper_facts (pubE x) (liftQ lam) (liftQ chi) pad _ hp hbal⟩

/-! ### W4 part 1 at the concrete packing basis

`pre` is the run's 14 pre-challenges in QM31, `lam = pre 0`, `chi = pre 1`; `eta` and `alpha`
are arbitrary wide values (so in particular every QM31 value). -/

theorem semantic_accept_withdrawal_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : E) (alpha : Fin 10 → E)
    (pad : Fin 1024 → E) (hp : ProverPad pad)
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOf x w h.1 hv))) :
    let B := ConcretePackBasis.basis
    let preE : Fin 14 → E := fun i => liftQ (pre i)
    let t := withHelper (pubE x) (preE 0) (preE 1) pad (traceE x w h hv)
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi (pubE x) B t preE eta)
      (maskTotal (maskClaimsR0 B) pi t)
      (HonestSemanticSumcheck.polys B pi (pubE x) t preE eta alpha) alpha := by
  obtain ⟨hprod, hbal⟩ := production_balance_wallet_wide x w h hv (pre 0) (pre 1) pad hpole
  exact semantic_accept_helper ConcretePackBasis.basis pi (pubE x) (traceE x w h hv)
    (fun i => liftQ (pre i)) eta alpha pad hp (baseTyped_map embed _)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

theorem semantic_accept_transfer_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : E) (alpha : Fin 10 → E)
    (pad : Fin 1024 → E) (hp : ProverPad pad)
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOfT x w h hv))) :
    let B := ConcretePackBasis.basis
    let preE : Fin 14 → E := fun i => liftQ (pre i)
    let t := withHelper (pubE x) (preE 0) (preE 1) pad (traceET x w h hv)
    accept 27 10 (virtualPolyZ (maskClaimsR0 B) pi (pubE x) B t preE eta)
      (maskTotal (maskClaimsR0 B) pi t)
      (HonestSemanticSumcheck.polys B pi (pubE x) t preE eta alpha) alpha := by
  obtain ⟨hprod, hbal⟩ := production_balance_transfer_wide x w h hv (pre 0) (pre 1) pad hpole
  exact semantic_accept_helper ConcretePackBasis.basis pi (pubE x) (traceET x w h hv)
    (fun i => liftQ (pre i)) eta alpha pad hp (baseTyped_map embed _)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

/-- The terminal Boolean sum is zero at the run's QM31 challenges (withdrawals). -/
theorem originalTotal_withdrawal_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (pre : Fin 14 → QM31Exact) (pad : Fin 1024 → E) (hp : ProverPad pad)
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOf x w h.1 hv))) :
    originalTotal (pubE x) ConcretePackBasis.basis
      (withHelper (pubE x) (liftQ (pre 0)) (liftQ (pre 1)) pad (traceE x w h hv))
      (fun i => liftQ (pre i)) = 0 := by
  obtain ⟨hprod, hbal⟩ := production_balance_wallet_wide x w h hv (pre 0) (pre 1) pad hpole
  exact originalTotal_helper ConcretePackBasis.basis (pubE x) (traceE x w h hv)
    (fun i => liftQ (pre i)) pad hp (baseTyped_map embed _)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

/-- The terminal Boolean sum is zero at the run's QM31 challenges (private transfers). -/
theorem originalTotal_transfer_wide (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (pre : Fin 14 → QM31Exact) (pad : Fin 1024 → E) (hp : ProverPad pad)
    (hpole : OffPole (pre 0) (pre 1) (mapTrace embedQ (traceOfT x w h hv))) :
    originalTotal (pubE x) ConcretePackBasis.basis
      (withHelper (pubE x) (liftQ (pre 0)) (liftQ (pre 1)) pad (traceET x w h hv))
      (fun i => liftQ (pre i)) = 0 := by
  obtain ⟨hprod, hbal⟩ := production_balance_transfer_wide x w h hv (pre 0) (pre 1) pad hpole
  exact originalTotal_helper ConcretePackBasis.basis (pubE x) (traceET x w h hv)
    (fun i => liftQ (pre i)) pad hp (baseTyped_map embed _)
    (PublicBaseMap.mapPublic_base embed x) hprod ((balance_withHelper _ _ _ _ _).mp hbal)

#print axioms embed_eq
#print axioms m31_withdrawal
#print axioms m31_transfer
#print axioms offPole_wide
#print axioms production_balance_wallet_wide
#print axioms production_balance_transfer_wide
#print axioms helper_facts_withdrawal_wide
#print axioms helper_facts_transfer_wide
#print axioms semantic_accept_withdrawal_wide
#print axioms semantic_accept_transfer_wide
#print axioms originalTotal_withdrawal_wide
#print axioms originalTotal_transfer_wide
end AspisRefine.WideW1X
