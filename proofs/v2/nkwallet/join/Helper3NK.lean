import nkwallet.join.Normal12NK

/-!
# Pole-Safe 139-Link Split-Key LogUp Active Helper Construction (`Helper3NK`)

Ports `B12HelperRows.lean` (`V2.Helper3`) to the `V2-PIN-8` / `NKSPLIT` split-key layout:
- `215` active rows (`!inactiveBoolNK`), `809` inactive rows (`inactiveBoolNK`),
- `139` copy links (`LinkNK`, `edgesNK`, `enabledNK`, `patternNK`, `copyLaneNK`),
- `430` active helper values (`ActiveFnNK := V M 8246 → IOP.Challenges F → V F 430`).

Proves `validPaymentNK_of_valid_nk` (`ValidPaymentNK`) and `validPaymentRowsNK_of_valid_nk`
(`ValidPaymentRowsNK`) for any valid 139-link `baseNK` trace.
-/

noncomputable section
namespace V2.NKWallet.Join.Helper3NK

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model.NK V2Model.NK.Rank
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Join.Normal12NK
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def rustSkipInvNK (d : F) : F :=
  if d = 0 then 0 else d⁻¹

theorem rustSkipInvNK_eq_inv (d : F) : rustSkipInvNK d = d⁻¹ := by
  unfold rustSkipInvNK
  split_ifs with h
  · rw [h, inv_zero]
  · rfl

def termNK (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (i : LinkNK) (f : Payment.Edge → Payment.Endpoint) : F :=
  if enabledNK s i then
    (z.2 - (patternNK a i (f (edgeNK i))).eval z.1)⁻¹
  else 0

def rustSkipTermNK (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (i : LinkNK) (f : Payment.Edge → Payment.Endpoint) : F :=
  if enabledNK s i then
    rustSkipInvNK (z.2 - (patternNK a i (f (edgeNK i))).eval z.1)
  else 0

theorem rustSkipTermNK_eq_term (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (i : LinkNK) (f : Payment.Edge → Payment.Endpoint) :
    rustSkipTermNK s a z i f = termNK s a z i f := by
  unfold rustSkipTermNK termNK
  rw [rustSkipInvNK_eq_inv]

def shareNK (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (r : ℕ) (f : Payment.Edge → Payment.Endpoint) (j : ℕ) : F :=
  ∑ i : LinkNK, if (f (edgeNK i)).r = r ∧ (f (edgeNK i)).slot = j then termNK s a z i f else 0

def pairNK (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (f : Payment.Edge → Payment.Endpoint) (r : ℕ) : F :=
  shareNK s a z r f 0 + shareNK s a z r f 1

def rustHelperRowNK (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F) (r : ℕ) : F :=
  (∑ i : LinkNK, if (Payment.Edge.src (edgeNK i)).r = r then
      rustSkipTermNK s a z i Payment.Edge.src else 0) -
  (∑ i : LinkNK, if (Payment.Edge.dst (edgeNK i)).r = r then
      rustSkipTermNK s a z i Payment.Edge.dst else 0)

private theorem sum_linksNK_eq_pair_side (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    {f : Payment.Edge → Payment.Endpoint} (side : SideNK f) (r : ℕ) :
    (∑ i : LinkNK, if (f (edgeNK i)).r = r then rustSkipTermNK s a z i f else 0) =
      pairNK s a z f r := by
  unfold pairNK shareNK
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rustSkipTermNK_eq_term]
  have hslot := (usedSideNK side i).2.1
  rcases (show (f (edgeNK i)).slot = 0 ∨ (f (edgeNK i)).slot = 1 by omega) with h0 | h1
  · by_cases hr : (f (edgeNK i)).r = r <;> simp [hr, h0]
  · by_cases hr : (f (edgeNK i)).r = r <;> simp [hr, h1]

theorem rustHelperRowNK_eq_pair (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (r : ℕ) :
    rustHelperRowNK s a z r = pairNK s a z Payment.Edge.src r - pairNK s a z Payment.Edge.dst r := by
  unfold rustHelperRowNK
  rw [sum_linksNK_eq_pair_side s a z (.inl rfl) r,
      sum_linksNK_eq_pair_side s a z (.inr rfl) r]

theorem activeSizeNK :
    ((List.range 1024).filter (fun j => !inactiveBoolNK j)).length = 215 := by
  decide

def rustActiveIdxNK (k : Fin 215) : Fin 1024 :=
  ⟨V2.ZK5.Concrete.column (fun j => !inactiveBoolNK j) k.val,
    (V2.ZK5.Concrete.column_spec (fun j => !inactiveBoolNK j) k.val).1⟩

theorem rustActiveIdxNK_active (k : Fin 215) :
    inactiveBoolNK (rustActiveIdxNK k).val = false := by
  have lt : k.val < ((List.range 1024).filter (fun j => !inactiveBoolNK j)).length :=
    k.isLt.trans_eq activeSizeNK.symm
  have hmem := List.getElem_mem (l := (List.range 1024).filter (fun j => !inactiveBoolNK j)) lt
  have hfl := (List.mem_filter.mp hmem).2
  have heq : (rustActiveIdxNK k).val =
      ((List.range 1024).filter (fun j => !inactiveBoolNK j))[k.val]'lt := by
    unfold rustActiveIdxNK V2.ZK5.Concrete.column
    simp only [List.getElem?_eq_getElem lt, Option.getD_some]
  rw [heq]
  simpa using hfl

theorem rustActiveIdxNK_inj : Function.Injective rustActiveIdxNK := by
  intro k₁ k₂ heq
  have hnodup : ((List.range 1024).filter (fun j => !inactiveBoolNK j)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hlt1 : k₁.val < ((List.range 1024).filter (fun j => !inactiveBoolNK j)).length :=
    k₁.isLt.trans_eq activeSizeNK.symm
  have hlt2 : k₂.val < ((List.range 1024).filter (fun j => !inactiveBoolNK j)).length :=
    k₂.isLt.trans_eq activeSizeNK.symm
  have hv := congrArg Fin.val heq
  unfold rustActiveIdxNK V2.ZK5.Concrete.column at hv
  simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some] at hv
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hv)

theorem rustActiveIdxNK_surj (j : Fin 1024) (hj : inactiveBoolNK j.val = false) :
    ∃ k : Fin 215, rustActiveIdxNK k = j := by
  obtain ⟨k, hk⟩ := V2.ZK5.Concrete.member activeSizeNK j.isLt (by simp [hj])
  exact ⟨k, Fin.ext hk⟩

def rustActiveRowNK (k : Fin 215) : IOP.Row := Payment.number.symm (rustActiveIdxNK k)

theorem rustActiveRowNK_inj : Function.Injective rustActiveRowNK :=
  fun _ _ h => rustActiveIdxNK_inj (Payment.number.symm.injective h)

def rustHelperOneNK (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (k : Fin 215) : F :=
  rustHelperRowNK s a z (Payment.number (Payment.perm.symm (rustActiveRowNK k))).val

def rustActOfNK (s : Payment.Statement) (t : IOP.Witness M) : ActiveFnNK :=
  fun _ z k =>
    let a := Payment.base (realTraceNK t 0 0)
    if h : k.val < 215 then
      rustHelperOneNK s a z.1 ⟨k.val, h⟩
    else
      rustHelperOneNK s a z.2 ⟨k.val - 215, by omega⟩

theorem slotLawNK_local (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    {f : Payment.Edge → Payment.Endpoint} (side : SideNK f) (r j : ℕ)
    (hnz : (slotsNK s a r f j z).1 ≠ 0) :
    (slotsNK s a r f j z).2 = shareNK s a z r f j * (slotsNK s a r f j z).1 := by
  let keys := Finset.univ.filter fun i : LinkNK => (f (edgeNK i)).r = r ∧ (f (edgeNK i)).slot = j
  have eq : shareNK s a z r f j = ∑ i ∈ keys, termNK s a z i f :=
    (Finset.sum_filter _ _).symm
  rw [eq]
  unfold slotsNK at hnz ⊢
  change z.2 - (∑ i ∈ keys, _) ≠ 0 at hnz
  change (∑ i ∈ keys, _) = _ * (z.2 - (∑ i ∈ keys, _))
  by_cases ne : keys.Nonempty
  · obtain ⟨i, hi⟩ := ne
    have one : keys = {i} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hi, fun k hk => ?_⟩
      obtain ⟨e, b⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨c, d⟩ := (Finset.mem_filter.mp hi).2
      exact uniqueSlotNK side (e.trans c.symm) (b.trans d.symm)
    simp only [one, Finset.sum_singleton] at hnz ⊢
    unfold termNK
    split
    · exact (inv_mul_cancel₀ hnz).symm
    · exact (zero_mul _).symm
  · simp only [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty, zero_mul]

theorem rustHelperOneNK_copyLane (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (k : Fin 215) :
    copyLaneNK s a (Payment.number (Payment.perm.symm (rustActiveRowNK k))).val z (rustHelperOneNK s a z k) = 0 := by
  unfold rustHelperOneNK
  rw [rustHelperRowNK_eq_pair]
  unfold copyLaneNK
  dsimp only
  set r := (Payment.number (Payment.perm.symm (rustActiveRowNK k))).val
  set u := slotsNK s a r Payment.Edge.src 0 z
  set v := slotsNK s a r Payment.Edge.src 1 z
  set x := slotsNK s a r Payment.Edge.dst 0 z
  set y := slotsNK s a r Payment.Edge.dst 1 z
  by_cases hzero : (u.1 * v.1) * (x.1 * y.1) = 0
  · rw [hzero, zero_mul]
  · have hpd : u.1 * v.1 ≠ 0 := (mul_ne_zero_iff.mp hzero).1
    have hcd : x.1 * y.1 ≠ 0 := (mul_ne_zero_iff.mp hzero).2
    have hu := slotLawNK_local s a z (.inl rfl) r 0 (mul_ne_zero_iff.mp hpd).1
    have hv := slotLawNK_local s a z (.inl rfl) r 1 (mul_ne_zero_iff.mp hpd).2
    have hx := slotLawNK_local s a z (.inr rfl) r 0 (mul_ne_zero_iff.mp hcd).1
    have hy := slotLawNK_local s a z (.inr rfl) r 1 (mul_ne_zero_iff.mp hcd).2
    unfold pairNK
    rw [hu, hv, hx, hy]
    ring

private theorem swapDigits_eq_row (j : Fin 1024) :
    (Payment.swapDigits j).val = V2.ZK.Concrete.row j.val := by
  rfl

private theorem number_perm_symm_activeRow (k : Fin 215) :
    (Payment.number (Payment.perm.symm (rustActiveRowNK k))) =
      Payment.swapDigits (rustActiveIdxNK k) := by
  unfold rustActiveRowNK Payment.perm
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

private theorem sum_pairNK_active (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    {f : Payment.Edge → Payment.Endpoint} (side : SideNK f) :
    (∑ k : Fin 215, pairNK s a z f (Payment.number (Payment.perm.symm (rustActiveRowNK k))).val) =
      ∑ i : LinkNK, termNK s a z i f := by
  have h1 : ∀ k : Fin 215, pairNK s a z f (Payment.number (Payment.perm.symm (rustActiveRowNK k))).val =
      ∑ i : LinkNK, if (f (edgeNK i)).r = (Payment.swapDigits (rustActiveIdxNK k)).val then termNK s a z i f else 0 := by
    intro k
    rw [← sum_linksNK_eq_pair_side s a z side]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rustSkipTermNK_eq_term, number_perm_symm_activeRow]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hocc := usedSideNK side i
  let rFin : Fin 1024 := ⟨(f (edgeNK i)).r, hocc.1⟩
  let cIdx : Fin 1024 := Payment.swapDigits rFin
  have hact : inactiveBoolNK cIdx.val = false := by
    have hin : inactiveNK (V2.ZK.Concrete.row (f (edgeNK i)).r) = false := hocc.2.2
    have hcval : cIdx.val = V2.ZK.Concrete.row (f (edgeNK i)).r := swapDigits_eq_row rFin
    rw [← inactiveNK_eq_inactiveBoolNK cIdx, hcval]
    exact hin
  obtain ⟨k0, hk0⟩ := rustActiveIdxNK_surj cIdx hact
  rw [Finset.sum_eq_single k0]
  · have hval : (Payment.swapDigits (rustActiveIdxNK k0)).val = (f (edgeNK i)).r := by
      rw [hk0]
      change (Payment.swapDigits (Payment.swapDigits rFin)).val = (f (edgeNK i)).r
      rw [Payment.involution]
    simp [hval]
  · intro k _ hne
    have hne_val : (f (edgeNK i)).r ≠ (Payment.swapDigits (rustActiveIdxNK k)).val := by
      intro heq
      apply hne
      have hsw : Payment.swapDigits (rustActiveIdxNK k) = rFin := Fin.ext heq.symm
      have hidx : rustActiveIdxNK k = cIdx := by
        have := congrArg Payment.swapDigits hsw
        rw [Payment.involution] at this
        exact this
      exact rustActiveIdxNK_inj (hidx.trans hk0.symm)
    simp [hne_val]
  · simp

theorem rustHelperOneNK_sum (s : Payment.Statement) (a : Payment.BaseTrace)
    (hdiff : ∀ i : LinkNK, enabledNK s i = true →
      patternNK a i (edgeNK i).src = patternNK a i (edgeNK i).dst) (z : F × F) :
    ∑ k : Fin 215, rustHelperOneNK s a z k = 0 := by
  have heq : ∀ k : Fin 215, rustHelperOneNK s a z k =
      pairNK s a z Payment.Edge.src (Payment.number (Payment.perm.symm (rustActiveRowNK k))).val -
      pairNK s a z Payment.Edge.dst (Payment.number (Payment.perm.symm (rustActiveRowNK k))).val :=
    fun k => rustHelperRowNK_eq_pair s a z (Payment.number (Payment.perm.symm (rustActiveRowNK k))).val
  simp_rw [heq]
  rw [Finset.sum_sub_distrib, sum_pairNK_active s a z (.inl rfl),
      sum_pairNK_active s a z (.inr rfl), ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i _
  unfold termNK
  by_cases hen : enabledNK s i = true
  · simp only [hen, ↓reduceIte, hdiff i hen, sub_self]
  · simp [hen]

private theorem scatterNK_activeColNK_eq (h0 h1 : Fin 215 → F) (b : Fin 2) (r : IOP.Row) :
    scatterNK activeColNK (fun k : Fin 430 => if h : k.val < 215 then h0 ⟨k.val, h⟩ else h1 ⟨k.val - 215, by omega⟩)
      (atColNK ⟨b.val, by omega⟩ (Payment.number r)) =
    if h : inactiveBoolNK (Payment.number r).val = false then
      let k := (rustActiveIdxNK_surj (Payment.number r) h).choose
      if b = 0 then h0 k else h1 k
    else 0 := by
  unfold scatterNK
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hact : inactiveBoolNK (Payment.number r).val = false
  · simp only [hact, ↓reduceDIte]
    let k0 := (rustActiveIdxNK_surj (Payment.number r) hact).choose
    have hk0 : rustActiveIdxNK k0 = Payment.number r := (rustActiveIdxNK_surj (Payment.number r) hact).choose_spec
    let idx : Fin 430 := ⟨215 * b.val + k0.val, by omega⟩
    have hhit : activeColNK idx = atColNK ⟨b.val, by omega⟩ (Payment.number r) := by
      apply Fin.ext
      have hdiv : idx.val / 215 = b.val := by change (215 * b.val + k0.val) / 215 = b.val; omega
      have hmod : idx.val % 215 = k0.val := by change (215 * b.val + k0.val) % 215 = k0.val; omega
      simp only [activeColNK, atColNK, hdiv, hmod]
      have := congrArg Fin.val hk0
      simp only [rustActiveIdxNK] at this
      omega
    rw [Finset.sum_eq_single idx]
    · simp only [hhit, ↓reduceIte]
      by_cases hb0 : b = 0
      · subst hb0
        have hlt : idx.val < 215 := by change 215 * 0 + k0.val < 215; omega
        simp only [hlt, ↓reduceDIte, ↓reduceIte]
        exact congrArg h0 (Fin.ext (by change 215 * 0 + k0.val = k0.val; omega))
      · have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.val ≠ 0 := fun h => hb0 (Fin.ext h); omega)
        subst hb1
        have hge : ¬ idx.val < 215 := by change ¬ (215 * 1 + k0.val < 215); omega
        simp only [hge, ↓reduceDIte, hb0, ↓reduceIte]
        exact congrArg h1 (Fin.ext (by change 215 * 1 + k0.val - 215 = k0.val; omega))
    · intro k _ hne
      have hne_col : atColNK ⟨b.val, by omega⟩ (Payment.number r) ≠ activeColNK k := by
        intro heq
        apply hne
        have hv := congrArg Fin.val heq.symm
        have hlt := (V2.ZK5.Concrete.column_spec (fun m => !inactiveBoolNK m) (k.val % 215)).1
        simp only [activeColNK, atColNK] at hv
        have hdiv : k.val / 215 = b.val := by omega
        have hcol : rustActiveIdxNK ⟨k.val % 215, Nat.mod_lt _ (by decide)⟩ = rustActiveIdxNK k0 := by
          rw [hk0]; apply Fin.ext; simp only [rustActiveIdxNK]; omega
        have hmod : k.val % 215 = k0.val := congrArg Fin.val (rustActiveIdxNK_inj hcol)
        exact Fin.ext (by simp only [idx]; omega)
      simp only [hne_col, ↓reduceIte]
    · simp
  · rw [dite_eq_right_of_eq_false (eq_false hact)]
    apply Finset.sum_eq_zero
    intro k _
    have hne_col : atColNK ⟨b.val, by omega⟩ (Payment.number r) ≠ activeColNK k := by
      intro heq
      have hv := congrArg Fin.val heq.symm
      have hlt := (V2.ZK5.Concrete.column_spec (fun m => !inactiveBoolNK m) (k.val % 215)).1
      simp only [activeColNK, atColNK] at hv
      have hact_k := rustActiveIdxNK_active ⟨k.val % 215, Nat.mod_lt _ (by decide)⟩
      simp only [rustActiveIdxNK] at hact_k
      have hnr : (Payment.number r).val = V2.ZK5.Concrete.column (fun m => !inactiveBoolNK m) (k.val % 215) := by omega
      rw [hnr] at hact
      exact hact hact_k
    simp only [hne_col, ↓reduceIte]

attribute [local irreducible] V2.NKWallet.Mask.RealArithNK.freeMapNK V2.ZK5.Concrete.column V2Model.NK.Rank.activeColNK

theorem validPaymentRowsNK_of_valid_nk (s : Payment.Statement) (D : Geometry M F G)
    (v : V2.ZK5.Honest.ValidTrace (baseNK s D)) :
    ValidPaymentRowsNK s (coeffWitness v.1) (rustActOfNK s (coeffWitness v.1)) := by
  intro x z
  let tC := coeffWitness v.1
  let act := rustActOfNK s tC x z
  have hbase0 : Payment.base (realTraceNK tC 0 0) = Payment.ordered D v.1 :=
    base_realTraceNK_zero_eq_ordered D v.1 0
  have hdiff : ∀ i : LinkNK, enabledNK s i = true →
      patternNK (Payment.base (realTraceNK tC 0 0)) i (edgeNK i).src =
      patternNK (Payment.base (realTraceNK tC 0 0)) i (edgeNK i).dst := by
    intro i hen
    rw [hbase0]
    have hc := v.2.2 0
    dsimp only [baseNK] at hc
    unfold differenceNK at hc
    split at hc
    · rename_i ok; exact ok i hen
    · exact (one_ne_zero hc).elim
  have hrt27 (r : IOP.Row) : realTraceNK tC x act 27 r = scatterNK activeColNK act (atColNK 0 (Payment.number r)) := by
    unfold realTraceNK
    split_ifs with h1 h2 h3
    · exact absurd h1 (by decide)
    · rfl
    · exact absurd rfl h2
    · exact absurd rfl h2
  have hrt28 (r : IOP.Row) : realTraceNK tC x act 28 r = scatterNK activeColNK act (atColNK 1 (Payment.number r)) := by
    unfold realTraceNK
    split_ifs with h1 h2 h3
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · rfl
    · exact absurd rfl h3
  constructor
  · intro r j
    unfold rowsNK
    by_cases hj31 : j.val < 31
    · simp only [hj31, ↓reduceDIte]
      rw [realTraceNK_lanes_indep s tC x act 0, hbase0]
      exact v.2.1 (Payment.perm.symm r) ⟨j.val, hj31⟩
    · simp only [hj31, ↓reduceDIte]
      by_cases hin : inactiveNK (Payment.number r) = true
      · simp only [hin, ↓reduceIte]
      · have hact : inactiveBoolNK (Payment.number r).val = false := by
          rw [← inactiveNK_eq_inactiveBoolNK]
          exact Bool.eq_false_iff.mpr hin
        simp only [hin, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k, hk⟩ := rustActiveIdxNK_surj (Payment.number r) hact
        have hr_eq : r = rustActiveRowNK k := by
          unfold rustActiveRowNK; rw [hk, Equiv.symm_apply_apply]
        have hk_choose : (rustActiveIdxNK_surj (Payment.number r) hact).choose = k :=
          rustActiveIdxNK_inj ((rustActiveIdxNK_surj (Payment.number r) hact).choose_spec.trans hk.symm)
        by_cases hj31e : j.val = 31
        · simp only [hj31e, ↓reduceIte]
          rw [realTraceNK_copyLane_indep s tC x act 0]
          have ht27 : realTraceNK tC x act 27 r =
              rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.1 k := by
            rw [hrt27 r]
            have hsc := scatterNK_activeColNK_eq
              (rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.1)
              (rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.2) 0 r
            simp only [hact, ↓reduceDIte, hk_choose, ↓reduceIte] at hsc
            exact hsc
          rw [ht27, hr_eq]
          exact rustHelperOneNK_copyLane s (Payment.base (realTraceNK tC 0 0)) z.1 k
        · simp only [hj31e, ↓reduceIte]
          rw [realTraceNK_copyLane_indep s tC x act 0]
          have ht28 : realTraceNK tC x act 28 r =
              rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.2 k := by
            rw [hrt28 r]
            have hsc := scatterNK_activeColNK_eq
              (rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.1)
              (rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.2) 1 r
            simp only [hact, ↓reduceDIte, hk_choose, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hsc
            exact hsc
          rw [ht28, hr_eq]
          exact rustHelperOneNK_copyLane s (Payment.base (realTraceNK tC 0 0)) z.2 k
  · intro j
    unfold sumsNK
    have hval (r : IOP.Row) :
        realTraceNK tC x act (if j.val < 2 then 27 else 28) r =
        if h : inactiveBoolNK (Payment.number r).val = false then
          let k := (rustActiveIdxNK_surj (Payment.number r) h).choose
          if j.val < 2 then
            rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.1 k
          else
            rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.2 k
        else 0 := by
      by_cases hj2 : j.val < 2
      · simp only [hj2, ↓reduceIte]
        rw [hrt27 r]
        have hsc := scatterNK_activeColNK_eq
          (rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.1)
          (rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.2) 0 r
        simp only [↓reduceIte] at hsc
        exact hsc
      · simp only [hj2, ↓reduceIte]
        rw [hrt28 r]
        have hsc := scatterNK_activeColNK_eq
          (rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.1)
          (rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.2) 1 r
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hsc
        exact hsc
    by_cases hmod : j.val % 2 = 0
    · have hsum : (∑ r : IOP.Row,
          if j.val % 2 = 0 ∨ inactiveNK (Payment.number r) = true then
            realTraceNK tC x act (if j.val < 2 then 27 else 28) r
          else 0) =
        ∑ k : Fin 215,
          (if j.val < 2 then
            rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.1 k
           else
            rustHelperOneNK s (Payment.base (realTraceNK tC 0 0)) z.2 k) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image rustActiveRowNK) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun k₁ _ k₂ _ heq => rustActiveRowNK_inj heq)]
          apply Finset.sum_congr rfl
          intro k _
          simp only [hmod, true_or, ↓reduceIte]
          rw [hval]
          have ha : inactiveBoolNK (Payment.number (rustActiveRowNK k)).val = false := by
            unfold rustActiveRowNK; simp only [Equiv.apply_symm_apply]; exact rustActiveIdxNK_active k
          simp only [ha, ↓reduceDIte]
          have hch : (rustActiveIdxNK_surj (Payment.number (rustActiveRowNK k)) ha).choose = k :=
            rustActiveIdxNK_inj ((rustActiveIdxNK_surj (Payment.number (rustActiveRowNK k)) ha).choose_spec.trans (by
              unfold rustActiveRowNK; simp))
          rw [hch]
        · intro r _ hr
          simp only [hmod, true_or, ↓reduceIte]
          rw [hval]
          by_cases hact : inactiveBoolNK (Payment.number r).val = false
          · exfalso; apply hr
            obtain ⟨k, hk⟩ := rustActiveIdxNK_surj (Payment.number r) hact
            refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
            unfold rustActiveRowNK; rw [hk, Equiv.symm_apply_apply]
          · rw [dite_eq_right_of_eq_false (eq_false hact)]
      rw [hsum]
      split_ifs
      · exact rustHelperOneNK_sum s _ hdiff z.1
      · exact rustHelperOneNK_sum s _ hdiff z.2
    · apply Finset.sum_eq_zero
      intro r _
      by_cases hc : j.val % 2 = 0 ∨ inactiveNK (Payment.number r) = true
      · simp only [hc, ↓reduceIte]
        have hin : inactiveBoolNK (Payment.number r).val = true := by
          rw [← inactiveNK_eq_inactiveBoolNK]
          exact hc.resolve_left hmod
        rw [hval]
        simp only [hin, Bool.true_eq_false, ↓reduceDIte]
      · simp only [hc, ↓reduceIte]

theorem validPaymentNK_of_valid_nk (s : Payment.Statement) (D : Geometry M F G)
    (v : V2.ZK5.Honest.ValidTrace (baseNK s D)) (hnorm : normalNK (coeffWitness v.1)) :
    ValidPaymentNK s D (coeffWitness v.1) (rustActOfNK s (coeffWitness v.1)) where
  valid_baseNK := by
    have h : IOP.unpermute Payment.perm (coeffWitness v.1) = v.1 := by
      funext c r
      simp only [IOP.unpermute, coeffWitness, Payment.perm, Equiv.trans_apply,
        Equiv.apply_symm_apply, Function.Involutive.coe_toPerm]
      rw [Payment.involution, Equiv.symm_apply_apply]
    rw [h]
    exact v.2
  normal_trace := hnorm
  act_indep_free := fun _ _ _ => rfl

#print axioms rustActiveIdxNK_active
#print axioms rustActiveIdxNK_inj
#print axioms rustActiveIdxNK_surj
#print axioms rustHelperOneNK_copyLane
#print axioms rustHelperOneNK_sum
#print axioms validPaymentRowsNK_of_valid_nk
#print axioms validPaymentNK_of_valid_nk
end V2.NKWallet.Join.Helper3NK
