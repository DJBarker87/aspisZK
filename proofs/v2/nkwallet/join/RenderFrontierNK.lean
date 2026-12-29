import nkwallet.join.RenderInjectNK
import B12P14Frontier

/-!
# NK Ideal Trace, Frontier Bad Events (`B1NK..B4eNK`), and Deep-Leaf Swap Map (`B12P14FrontierNK`)

Ports `B12P14Frontier.lean` to the `V2-PIN-8` / `NKSPLIT` layout driven by `report8NK`
and the certified NK rank guard `check12NK` (`fourNK`, `ColumnsNK.passes`).

Provides:
1. `CoinsForNK n r := (Fin n → AllWords) × (Fin r → RO.Digest)` (matching `nkwallet/INTERFACE.md`).
2. `traceIdealNK`: deterministic ideal (`report8NK`) execution trace with monotonicity
   (`traceIdealNK_mono`), prefix-ask independence (`traceIdealNK_ask_indep_ge`), and
   payment-outcome congruence (`traceIdealNK_eq_of_payOut_eq`).
3. `B1NK`, `B2NK`, `B3NK`, `B4aNK`, `B4bNK`, `B4cNK`, `B4dNK`, `B4eNK`, and `GoodIdealNK`:
   complete NK frontier bad-event decomposition driven by `attemptLiveNK`, `wonAttemptNK`,
   `isFrontierLeafNK`, `isOpenedLeafNK`, `isDisclosedParentNK`, and `isDeepLeafNK`.
4. `deepAgreeNK` and its invariance properties (`deepAgreeNK_isDeepLeafNK`, `deepAgreeNK_symm`).
5. `IsSwapNK` and `swapCoinsNK : CoinsForNK n r → CoinsForNK n r`: explicit deep-leaf salt
   swap map with `swapCoinsNK_deepAgreeNK` and `swapCoinsNK_inj_all`.
-/

noncomputable section
namespace V2.NKWallet.Join.RenderFrontierNK

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Mask.MatchNK V2.NKWallet.Join.RenderInjectNK V2.NKWallet.Join.RealArithInstanceNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

/-- Campaign tape space matching `nkwallet/INTERFACE.md`: `n` payment `AllWords` tapes and
`r` external oracle answers. -/
abbrev CoinsForNK (n r : ℕ) := (Fin n → AllWords) × (Fin r → V2.Sound.RO.Digest)

/-! ## 1. Ideal NK execution trace (`traceIdealNK`) and structural lemmas -/

section TraceNK
variable {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
  (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i))

/-- Deterministic ideal (`report8NK`) execution trace of client `t` on tape `y : CoinsForNK n r`. -/
def traceIdealNK : {n r : ℕ} → Client I V n r → Store → CoinsForNK n r → ℕ → IdealTrace I n r
  | _, _, .done _, _, _, _ =>
    ⟨fun _ => none, fun _ => start, fun _ => 0, fun _ => none, fun _ => start, fun _ => .failedSeed⟩
  | _, _, .ask b k, h, y, pDone =>
    let ans := response R h b (y.2 0)
    let sub := traceIdealNK (k ans) (save R h b (y.2 0)) (y.1, Fin.tail y.2) pDone
    ⟨Fin.cons (some b) sub.askKey,
     Fin.cons h sub.askStore,
     Fin.cons pDone sub.askPay,
     sub.payReq, sub.payStore, sub.payOut⟩
  | _, _, .pay i k, h, y, pDone =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    let sub := traceIdealNK (k (serialise o)) (publish h o) (Fin.tail y.1, y.2) (pDone + 1)
    ⟨sub.askKey, sub.askStore, sub.askPay,
     Fin.cons (some i) sub.payReq,
     Fin.cons h sub.payStore,
     Fin.cons o sub.payOut⟩

/-- If two tapes have equal external answers and produce equal `report8NK` outcomes at every
payment index, their ideal traces are identically equal. -/
theorem traceIdealNK_eq_of_payOut_eq :
    ∀ {n r : ℕ} (t : Client I V n r) (h : Store) (y₁ y₂ : CoinsForNK n r) (pDone : ℕ),
      y₁.2 = y₂.2 →
      (∀ (m : Fin n) (idx : I),
        report8NK e (renderPaymentNK e (a idx)) (w8 idx).D (w8 idx).vt (w8 idx).f (y₁.1 m) =
        report8NK e (renderPaymentNK e (a idx)) (w8 idx).D (w8 idx).vt (w8 idx).f (y₂.1 m)) →
      traceIdealNK R e a w8 t h y₁ pDone = traceIdealNK R e a w8 t h y₂ pDone
  | _, _, .done _, _, _, _, _, _, _ => rfl
  | _, _, .ask b k, h, y₁, y₂, pDone, hy2, hout => by
    have h0 : y₁.2 0 = y₂.2 0 := congrFun hy2 0
    have ht : Fin.tail y₁.2 = Fin.tail y₂.2 := congrArg Fin.tail hy2
    simp only [traceIdealNK, h0]
    have hsub := traceIdealNK_eq_of_payOut_eq (k (response R h b (y₂.2 0)))
      (save R h b (y₂.2 0)) (y₁.1, Fin.tail y₁.2) (y₂.1, Fin.tail y₂.2) pDone ht hout
    rw [hsub]
  | _, _, .pay i k, h, y₁, y₂, pDone, hy2, hout => by
    have ho : report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₁.1 0) =
        report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0) := hout 0 i
    simp only [traceIdealNK, ho]
    have hsub := traceIdealNK_eq_of_payOut_eq
      (k (serialise (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0))))
      (publish h (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)))
      (Fin.tail y₁.1, y₁.2) (Fin.tail y₂.1, y₂.2) (pDone + 1) hy2 (fun m idx => hout m.succ idx)
    rw [hsub]

/-- External query `j` depends only on payment tapes and strictly earlier external answers `j' < j`. -/
theorem traceIdealNK_ask_indep_ge :
    ∀ {n r : ℕ} (t : Client I V n r) (h : Store) (y₁ y₂ : CoinsForNK n r) (pDone : ℕ) (j : Fin r),
      y₁.1 = y₂.1 →
      (∀ j' : Fin r, j' < j → y₁.2 j' = y₂.2 j') →
      (traceIdealNK R e a w8 t h y₁ pDone).askKey j =
        (traceIdealNK R e a w8 t h y₂ pDone).askKey j ∧
      (traceIdealNK R e a w8 t h y₁ pDone).askStore j =
        (traceIdealNK R e a w8 t h y₂ pDone).askStore j ∧
      (traceIdealNK R e a w8 t h y₁ pDone).askPay j =
        (traceIdealNK R e a w8 t h y₂ pDone).askPay j
  | _, _, .done _, _, _, _, _, j, _, _ => Fin.elim0 j
  | _, _, .ask b k, h, y₁, y₂, pDone, j, hy1, hy2 => by
    cases j using Fin.cases with
    | zero => simp [traceIdealNK]
    | succ j' =>
      have h0 : y₁.2 0 = y₂.2 0 := hy2 0 (Fin.succ_pos j')
      simp only [traceIdealNK, h0, Fin.cons_succ]
      exact traceIdealNK_ask_indep_ge (k (response R h b (y₂.2 0)))
        (save R h b (y₂.2 0)) (y₁.1, Fin.tail y₁.2) (y₂.1, Fin.tail y₂.2) pDone j' hy1
        (fun k' hk' => hy2 k'.succ (Fin.succ_lt_succ_iff.mpr hk'))
  | _, _, .pay i k, h, y₁, y₂, pDone, j, hy1, hy2 => by
    have h0 : y₁.1 0 = y₂.1 0 := congrFun hy1 0
    simp only [traceIdealNK, h0]
    exact traceIdealNK_ask_indep_ge
      (k (serialise (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0))))
      (publish h (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)))
      (Fin.tail y₁.1, y₁.2) (Fin.tail y₂.1, y₂.2) (pDone + 1) j (congrArg Fin.tail hy1) hy2

/-- Every non-`none` external query in `traceIdealNK` occurs at `askPay j ≥ pDone`. -/
theorem traceIdealNK_askPay_ge :
    ∀ {n r : ℕ} (t : Client I V n r) (h : Store) (y : CoinsForNK n r) (pDone : ℕ) (j : Fin r),
      (traceIdealNK R e a w8 t h y pDone).askKey j ≠ none →
      pDone ≤ (traceIdealNK R e a w8 t h y pDone).askPay j
  | _, _, .done _, _, _, _, j, hne => Fin.elim0 j
  | _, _, .ask b k, h, y, pDone, j, hne => by
    cases j using Fin.cases with
    | zero => simp [traceIdealNK]
    | succ j' =>
      simp only [traceIdealNK, Fin.cons_succ] at hne ⊢
      exact traceIdealNK_askPay_ge (k (response R h b (y.2 0)))
        (save R h b (y.2 0)) (y.1, Fin.tail y.2) pDone j' hne
  | _, _, .pay i k, h, y, pDone, j, hne => by
    simp only [traceIdealNK] at hne ⊢
    exact Nat.le_of_succ_le (traceIdealNK_askPay_ge _ _ (Fin.tail y.1, y.2) (pDone + 1) j hne)

/-- If `askKey j ≠ none` and `askPay j ≤ pDone + m.val`, then external query `j` is completely
independent of payment tape `m`! -/
theorem traceIdealNK_ask_indep_pay :
    ∀ {n r : ℕ} (t : Client I V n r) (h : Store) (y₁ y₂ : CoinsForNK n r) (pDone : ℕ)
      (j : Fin r) (m : Fin n),
      y₁.2 = y₂.2 →
      (∀ m' : Fin n, m' < m → y₁.1 m' = y₂.1 m') →
      (traceIdealNK R e a w8 t h y₁ pDone).askKey j ≠ none →
      (traceIdealNK R e a w8 t h y₁ pDone).askPay j ≤ pDone + m.val →
      (traceIdealNK R e a w8 t h y₁ pDone).askKey j =
        (traceIdealNK R e a w8 t h y₂ pDone).askKey j ∧
      (traceIdealNK R e a w8 t h y₁ pDone).askStore j =
        (traceIdealNK R e a w8 t h y₂ pDone).askStore j ∧
      (traceIdealNK R e a w8 t h y₁ pDone).askPay j =
        (traceIdealNK R e a w8 t h y₂ pDone).askPay j
  | _, _, .done _, _, _, _, _, j, _, _, _, _, _ => Fin.elim0 j
  | _, _, .ask b k, h, y₁, y₂, pDone, j, m, hy2, hy1, hne, hle => by
    cases j using Fin.cases with
    | zero => simp [traceIdealNK]
    | succ j' =>
      have h0 : y₁.2 0 = y₂.2 0 := congrFun hy2 0
      simp only [traceIdealNK, h0, Fin.cons_succ] at hne hle ⊢
      exact traceIdealNK_ask_indep_pay (k (response R h b (y₂.2 0)))
        (save R h b (y₂.2 0)) (y₁.1, Fin.tail y₁.2) (y₂.1, Fin.tail y₂.2) pDone j' m
        (congrArg Fin.tail hy2) hy1 hne hle
  | _, _, .pay i k, h, y₁, y₂, pDone, j, m, hy2, hy1, hne, hle => by
    cases m using Fin.cases with
    | zero =>
      exfalso
      simp only [traceIdealNK, Fin.val_zero, add_zero] at hne hle
      have hge := traceIdealNK_askPay_ge R e a w8 _ _ (Fin.tail y₁.1, y₁.2) (pDone + 1) j hne
      omega
    | succ m' =>
      have h0 : y₁.1 0 = y₂.1 0 := hy1 0 (Fin.succ_pos m')
      simp only [traceIdealNK, h0] at hne hle ⊢
      have hle' : (traceIdealNK R e a w8
          (k (serialise (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0))))
          (publish h (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)))
          (Fin.tail y₁.1, y₁.2) (pDone + 1)).askPay j ≤ (pDone + 1) + m'.val := by
        simp only [Fin.val_succ] at hle; omega
      exact traceIdealNK_ask_indep_pay _ _ (Fin.tail y₁.1, y₁.2) (Fin.tail y₂.1, y₂.2) (pDone + 1) j m'
        hy2 (fun k' hk' => hy1 k'.succ (Fin.succ_lt_succ_iff.mpr hk')) hne hle'

end TraceNK

/-! ## 2. NK frontier bad events (`B1NK..B4eNK`), `GoodIdealNK`, `deepAgreeNK`, and `swapCoinsNK` -/

/-- Internal parent `qp` is disclosed if attempt `i` wins under `check12NK` and `disclose i q`
covers parent `qp`. -/
def isDisclosedParentNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3) (qp : Parent) : Prop :=
  wonAttemptNK e x i ∧
    ∃ q : V2.Sound.Sample, chooseSet ((byQuery x).1 i).2.2.1.2 = some q ∧
      disclose i q (treeAt i t (vertex (.inr qp)))

/-- Two tapes agreeing on every slot that is NOT a deep-leaf output slot of `x₁` under `check12NK`. -/
def deepAgreeNK (e : Fin orderF ≃ F) (x₁ x₂ : AllWords) : Prop :=
  ∀ s : Fin internal, (∀ ev, isDeepLeafNK e x₁ ev → Online.slot ev ≠ s) → x₁ s = x₂ s

theorem deepAgreeNK_coinsAt {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} (h : deepAgreeNK e x₁ x₂) :
    coinsAt e x₁ = coinsAt e x₂ := by
  apply Online.apart
  intro j hj
  apply h
  intro ev _ heq
  exact hj ⟨order ev, by rw [Online.reserve, Equiv.symm_apply_apply]; exact heq⟩

theorem deepAgreeNK_byQuery_fst {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} (h : deepAgreeNK e x₁ x₂) :
    (byQuery x₁).1 = (byQuery x₂).1 := by
  have h1 : ∀ a : Chosen, x₁ (Schedule.selected a) = x₂ (Schedule.selected a) := fun a =>
    h (Schedule.selected a) (fun ev ⟨i, t, u, heq, _⟩ hs => by
      subst heq; exact slot_ne_selected (i, t) (vertex (.inl u)) a hs)
  have hpart : (partition Schedule.selected selectedInj x₁).1 =
      (partition Schedule.selected selectedInj x₂).1 := funext h1
  change (Schedule.extract (partition Schedule.selected selectedInj x₁).1).1 =
    (Schedule.extract (partition Schedule.selected selectedInj x₂).1).1
  rw [hpart]

theorem deepAgreeNK_attemptLiveNK {e : Fin orderF ≃ F} {x₁ x₂ : AllWords}
    (h : deepAgreeNK e x₁ x₂) (i : Fin 8) :
    attemptLiveNK e x₁ i ↔ attemptLiveNK e x₂ i := by
  simp only [attemptLiveNK, deepAgreeNK_coinsAt h, deepAgreeNK_byQuery_fst h]

theorem deepAgreeNK_wonAttemptNK {e : Fin orderF ≃ F} {x₁ x₂ : AllWords}
    (h : deepAgreeNK e x₁ x₂) (i : Fin 8) :
    wonAttemptNK e x₁ i ↔ wonAttemptNK e x₂ i := by
  simp only [wonAttemptNK, deepAgreeNK_attemptLiveNK h, deepAgreeNK_byQuery_fst h]

theorem deepAgreeNK_isFrontierLeafNK {e : Fin orderF ≃ F} {x₁ x₂ : AllWords}
    (h : deepAgreeNK e x₁ x₂) (i : Fin 8) (t : Fin 3) (u : Leaf) :
    isFrontierLeafNK e x₁ i t u ↔ isFrontierLeafNK e x₂ i t u := by
  simp only [isFrontierLeafNK, deepAgreeNK_wonAttemptNK h, deepAgreeNK_byQuery_fst h]

theorem deepAgreeNK_isDeepLeafNK {e : Fin orderF ≃ F} {x₁ x₂ : AllWords}
    (h : deepAgreeNK e x₁ x₂) (ev : Event) :
    isDeepLeafNK e x₁ ev ↔ isDeepLeafNK e x₂ ev := by
  simp only [isDeepLeafNK, deepAgreeNK_isFrontierLeafNK h]

theorem deepAgreeNK_symm {e : Fin orderF ≃ F} {x₁ x₂ : AllWords}
    (h : deepAgreeNK e x₁ x₂) : deepAgreeNK e x₂ x₁ := fun s hs =>
  (h s (fun ev hd => hs ev ((deepAgreeNK_isDeepLeafNK h ev).mp hd))).symm

section BadEventsNK
variable {I V : Type} {n r : ℕ} (U : Finset Bytes) (e : Fin orderF ≃ F)
  (family : I → PublicPayment)
  (w8 : ∀ i, Witness8NK (statement (family i)))
  (t : Client I V n r)

local notation "trOf" => traceIdealNK U e (statement ∘ family) w8 t start

/-- `B1NK`: two distinct payment tape slots collide across the `n` payments (`151,520,000` words each). -/
def B1NK (y : CoinsForNK n r) : Prop :=
  ∃ (m₁ m₂ : Fin n) (s₁ s₂ : Fin internal), (m₁, s₁) ≠ (m₂, s₂) ∧ y.1 m₁ s₁ = y.1 m₂ s₂

/-- `B2NK`: an external query hits a frontier leaf (before payment `m`, or unopened after). -/
def B2NK (y : CoinsForNK n r) : Prop :=
  let tr := trOf y 0
  ∃ (j : Fin r) (b : Bytes) (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (u : Leaf),
    tr.askKey j = some b ∧ isFrontierLeafNK e (y.1 m) i trIdx u ∧
    (tr.askPay j ≤ m.val ∨ ¬ isOpenedLeafNK e (y.1 m) i trIdx u) ∧
    origin2 (y.1 m) b (treeAt i trIdx (vertex (.inl u)))

/-- `B3NK`: an external query hits a live transcript key (before payment `m`, or non-winning live attempt). -/
def B3NK (y : CoinsForNK n r) : Prop :=
  let tr := trOf y 0
  ∃ (j : Fin r) (b : Bytes) (m : Fin n) (i : Fin 8) (k : Fin 245),
    tr.askKey j = some b ∧ attemptLiveNK e (y.1 m) i ∧
    (tr.askPay j ≤ m.val ∨ ¬ wonAttemptNK e (y.1 m) i) ∧
    marked2 (y.1 m) b i k

/-- `B4aNK`: external queries hit both deep-leaf children of some height-1 parent. -/
def B4aNK (y : CoinsForNK n r) : Prop :=
  let tr := trOf y 0
  ∃ (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (qp : Parent),
    N / 2 - 1 ≤ qp.val ∧ isDeepLeafNK e (y.1 m) (treeAt i trIdx (Forest.left qp)) ∧
    (∃ jL bL, tr.askKey jL = some bL ∧ origin2 (y.1 m) bL (treeAt i trIdx (Forest.left qp))) ∧
    (∃ jR bR, tr.askKey jR = some bR ∧ origin2 (y.1 m) bR (treeAt i trIdx (Forest.right qp)))

/-- `B4bNK`: one deep-leaf child is hit AND its sibling's digest appears in a branch query. -/
def B4bNK (y : CoinsForNK n r) : Prop :=
  let tr := trOf y 0
  ∃ (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (qp : Parent) (j₁ j₂ : Fin r) (b₁ b₂ : Bytes),
    N / 2 - 1 ≤ qp.val ∧ isDeepLeafNK e (y.1 m) (treeAt i trIdx (Forest.left qp)) ∧
    tr.askKey j₁ = some b₁ ∧ tr.askKey j₂ = some b₂ ∧
    b₂.length = 66 ∧ b₂.head? = some 0x52 ∧
    ((origin2 (y.1 m) b₁ (treeAt i trIdx (Forest.left qp)) ∧
        digest b₂ 34 = y.1 m (Online.slot (treeAt i trIdx (Forest.right qp)))) ∨
     (origin2 (y.1 m) b₁ (treeAt i trIdx (Forest.right qp)) ∧
        digest b₂ 2 = y.1 m (Online.slot (treeAt i trIdx (Forest.left qp)))))

/-- `B4cNK`: an external query hits an internal branch node (before payment `m`, or undisclosed after). -/
def B4cNK (y : CoinsForNK n r) : Prop :=
  let tr := trOf y 0
  ∃ (j : Fin r) (b : Bytes) (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (qp : Parent),
    tr.askKey j = some b ∧
    (tr.askPay j ≤ m.val ∨ ¬ isDisclosedParentNK e (y.1 m) i trIdx qp) ∧
    origin2 (y.1 m) b (treeAt i trIdx (vertex (.inr qp)))

/-- `B4dNK`: a fresh external answer on a deep-leaf query collides with some payment word. -/
def B4dNK (y : CoinsForNK n r) : Prop :=
  let tr := trOf y 0
  ∃ (j : Fin r) (b : Bytes) (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (u : Leaf)
    (m' : Fin n) (s' : Fin internal),
    tr.askKey j = some b ∧ tr.askStore j b = none ∧
    isDeepLeafNK e (y.1 m) (treeAt i trIdx (vertex (.inl u))) ∧
    origin2 (y.1 m) b (treeAt i trIdx (vertex (.inl u))) ∧
    y.2 j = y.1 m' s'

/-- `B4eNK`: two distinct external queries, the earlier hitting a deep leaf, receive equal fresh answers. -/
def B4eNK (y : CoinsForNK n r) : Prop :=
  let tr := trOf y 0
  ∃ (j₁ j₂ : Fin r), j₁ < j₂ ∧
    (∃ (b₁ : Bytes) (m₁ : Fin n) (i₁ : Fin 8) (trIdx₁ : Fin 3) (u₁ : Leaf),
      tr.askKey j₁ = some b₁ ∧ tr.askStore j₁ b₁ = none ∧
      isDeepLeafNK e (y.1 m₁) (treeAt i₁ trIdx₁ (vertex (.inl u₁))) ∧
      origin2 (y.1 m₁) b₁ (treeAt i₁ trIdx₁ (vertex (.inl u₁)))) ∧
    y.2 j₂ = y.2 j₁

/-- Combined good-tape predicate on `CoinsForNK n r` for the NK frontier hybrid. -/
def GoodIdealNK (y : CoinsForNK n r) : Prop :=
  ¬ B1NK y ∧ ¬ B2NK U e family w8 t y ∧ ¬ B3NK U e family w8 t y ∧
  ¬ B4aNK U e family w8 t y ∧ ¬ B4bNK U e family w8 t y ∧
  ¬ B4cNK U e family w8 t y ∧ ¬ B4dNK U e family w8 t y ∧ ¬ B4eNK U e family w8 t y

/-- Swap relation between post-payment external query `j` and deep leaf `(m, ev)` parameterized
by any leaf-key extractor `lk : I → AllWords → Event → Option Bytes`. -/
def IsSwapNK (lk : I → AllWords → Event → Option Bytes)
    (y : CoinsForNK n r) (j : Fin r) (m : Fin n) (ev : Event) : Prop :=
  let tr := trOf y 0
  ∃ (b : Bytes) (idx : I),
    tr.askKey j = some b ∧ tr.askStore j b = none ∧
    m.val < tr.askPay j ∧ tr.payReq m = some idx ∧
    isDeepLeafNK e (y.1 m) ev ∧
    lk idx (y.1 m) ev = some b

/-- Deep-leaf salt swap map `swapCoinsNK : CoinsForNK n r → CoinsForNK n r` exchanging each
swapped deep-leaf output slot with its matching post-payment external query answer. -/
def swapCoinsNK (lk : I → AllWords → Event → Option Bytes) (y : CoinsForNK n r) : CoinsForNK n r :=
  (fun m s =>
     if h : ∃ j ev, IsSwapNK U e family w8 t lk y j m ev ∧ Online.slot ev = s then
       y.2 h.choose
     else y.1 m s,
   fun j =>
     if h : ∃ m ev, IsSwapNK U e family w8 t lk y j m ev then
       y.1 h.choose (Online.slot h.choose_spec.choose)
     else y.2 j)

theorem swapCoinsNK_word_of_not_swap (lk : I → AllWords → Event → Option Bytes)
    {y : CoinsForNK n r} {m : Fin n} {s : Fin internal}
    (hns : ¬ ∃ j ev, IsSwapNK U e family w8 t lk y j m ev ∧ Online.slot ev = s) :
    (swapCoinsNK U e family w8 t lk y).1 m s = y.1 m s := by
  simp only [swapCoinsNK, dite_eq_right hns]

theorem swapCoinsNK_ask_of_not_swap (lk : I → AllWords → Event → Option Bytes)
    {y : CoinsForNK n r} {j : Fin r}
    (hns : ¬ ∃ m ev, IsSwapNK U e family w8 t lk y j m ev) :
    (swapCoinsNK U e family w8 t lk y).2 j = y.2 j := by
  simp only [swapCoinsNK, dite_eq_right hns]

theorem swapCoinsNK_deepAgreeNK (lk : I → AllWords → Event → Option Bytes)
    {y : CoinsForNK n r} (m : Fin n) :
    deepAgreeNK e (y.1 m) ((swapCoinsNK U e family w8 t lk y).1 m) := by
  intro s hs
  symm
  apply swapCoinsNK_word_of_not_swap
  rintro ⟨j, ev, hsw, rfl⟩
  exact hs ev hsw.choose_spec.choose_spec.2.2.2.2.1 rfl

end BadEventsNK

#print axioms traceIdealNK_eq_of_payOut_eq
#print axioms traceIdealNK_ask_indep_ge
#print axioms deepAgreeNK_isDeepLeafNK
#print axioms swapCoinsNK_deepAgreeNK

end V2.NKWallet.Join.RenderFrontierNK
