import AspisRRIdxLawAvg
import MultiRplLaw

/-! Campaign-level averaging theorem for `MultiRpl.lawInd`:
for any event `Ev` depending on the draw only through the oracle, `ownCoins`, and the
`realCoins` of the first `n` calls, the mass under a product wallet law with uniform
nonces is bounded above by the permutation average over `s : Equiv.Perm State` of the
mass under the tagged wallet law `(muTag s nu, nuTag s nu)` plus `errIdx n`. -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace AspisRRIdxLaw

open V1Close
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.PrivacyGame
open PTOP.T1AssemblyPivot (indicator)
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62 PTOP.Satisfier
open HonestCall ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open ManySpend.PublicCampaign ManySpend.Multi ManySpend.MultiRpl

attribute [local irreducible] Finset.univ Fintype.card

/-- Expectation of `ofWeights` as a finite weighted sum. -/
theorem expectation_ofWeights {T : Type} [Fintype T]
    (w : T → ℚ) (nonneg : ∀ t, 0 ≤ w t) (total : ∑ t, w t = 1) (test : T → ℚ) :
    expectation (ofWeights w nonneg total) test = ∑ t : T, w t * test t := by
  simp only [expectation, listExpect, ofWeights, List.map_map, Function.comp_def,
    Finset.sum_map_toList]

/-- Expectation of `tapeLaw (ofWeights w _ _)` as a product-weighted sum over `Fin n → T`. -/
theorem expectation_tapeLaw_ofWeights {T : Type} [Fintype T]
    (w : T → ℚ) (nonneg : ∀ t, 0 ≤ w t) (total : ∑ t, w t = 1) :
    ∀ (n : ℕ) (test : (Fin n → T) → ℚ),
      expectation (tapeLaw (ofWeights w nonneg total) n) test =
        ∑ rc : Fin n → T, (∏ i : Fin n, w (rc i)) * test rc := by
  intro n
  induction n with
  | zero =>
    intro test
    rw [tapeLaw, expectation_point]
    have huniq : (∑ rc : Fin 0 → T, (∏ i : Fin 0, w (rc i)) * test rc) =
        (∏ i : Fin 0, w (Fin.elim0 i)) * test Fin.elim0 := by
      refine Finset.sum_eq_single Fin.elim0 ?_ ?_
      · intro rc _ hne
        exfalso
        apply hne
        funext i
        exact Fin.elim0 i
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [huniq, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  | succ n ih =>
    intro test
    simp only [tapeLaw, expectation_bind, expectation_push, expectation_ofWeights]
    simp_rw [ih]
    calc
      ∑ head : T, w head *
          ∑ tail : Fin n → T, (∏ i : Fin n, w (tail i)) * test (Fin.cons head tail)
          = ∑ head : T, ∑ tail : Fin n → T,
              (w head * ∏ i : Fin n, w (tail i)) * test (Fin.cons head tail) := by
                refine Finset.sum_congr rfl fun head _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun tail _ => ?_
                ring
      _ = ∑ p : T × (Fin n → T),
            (∏ i : Fin (n + 1), w (Fin.consEquiv (fun _ : Fin (n + 1) => T) p i)) *
              test (Fin.consEquiv (fun _ : Fin (n + 1) => T) p) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun head _ => Finset.sum_congr rfl fun tail _ => ?_
              rw [Fin.prod_univ_succ]
              simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      _ = ∑ rc : Fin (n + 1) → T, (∏ i : Fin (n + 1), w (rc i)) * test rc := by
              exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => T)) _ _ (fun _ => rfl)

/-- Non-nonce coordinates of `CoinCoord50`. -/
abbrev OtherCoord := {cn : CoinCoord50 // ¬ nonceKey63 cn}

/-- Non-nonce coins across `n` calls. -/
abbrev OtherTuple (n : ℕ) := Fin n → OtherCoord → State

/-- Equivalence splitting `Fin n → PC50` into `NonceTuple n` and `OtherTuple n`. -/
def splitCoinsEquiv (n : ℕ) :
    _root_.Equiv (Fin n → PC50) (NonceTuple n × OtherTuple n) where
  toFun rc := (fun p => rc p.1 (p.2, .nonce), fun i cn => rc i cn.1)
  invFun p i cn :=
    if h : nonceKey63 cn then p.1 (i, cn.1) else p.2 i ⟨cn, h⟩
  left_inv rc := by
    funext i cn
    by_cases h : nonceKey63 cn
    · simp only [dif_pos h]
      rw [← (nonceKey63_iff cn).mp h]
    · simp only [dif_neg h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨i, k⟩
      have hnk : nonceKey63 (k, .nonce) := rfl
      simp only [dif_pos hnk]
    · funext i ⟨cn, h⟩
      simp only [dif_neg h]

/-- Joint weight of the non-nonce coordinates across `n` calls. -/
def otherWeight (nu : CoinCoord50 → State → ℚ) (n : ℕ) (oth : OtherTuple n) : ℚ :=
  ∏ i : Fin n, ∏ cn : OtherCoord, nu cn.1 (oth i cn)

theorem otherWeight_nonneg (nu : CoinCoord50 → State → ℚ) (hnonneg : ∀ cn b, 0 ≤ nu cn b)
    (n : ℕ) (oth : OtherTuple n) : 0 ≤ otherWeight nu n oth := by
  unfold otherWeight
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun cn _ => hnonneg cn.1 _

theorem otherWeight_sum (nu : CoinCoord50 → State → ℚ) (htotal : ∀ cn, ∑ b, nu cn b = 1)
    (n : ℕ) : (∑ oth : OtherTuple n, otherWeight nu n oth) = 1 := by
  unfold otherWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (f : OtherCoord → State) =>
    ∏ cn : OtherCoord, nu cn.1 (f cn))]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Fintype.prod_sum (fun (cn : OtherCoord) (b : State) => nu cn.1 b)]
  exact Finset.prod_eq_one fun cn _ => htotal cn.1

/-- Product of `nu cn (pc cn)` over `CoinCoord50` factors into nonce and non-nonce parts. -/
theorem prod_coinCoord_split (nu : CoinCoord50 → State → ℚ) (pc : PC50) :
    (∏ cn : CoinCoord50, nu cn (pc cn)) =
      (∏ k : Fin 8, nu (k, .nonce) (pc (k, .nonce))) *
      (∏ cn : OtherCoord, nu cn.1 (pc cn.1)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := nonceKey63)]
  congr 1
  · rw [nonceKey63_filter_eq_image, Finset.prod_image]
    intro k1 _ k2 _ h
    exact congrArg Prod.fst h
  · exact Finset.prod_subtype (Finset.univ.filter (fun cn : CoinCoord50 => ¬ nonceKey63 cn))
      (p := fun cn => ¬ nonceKey63 cn)
      (fun cn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun cn => nu cn (pc cn))

/-- Factorization of `tapeLaw (walletLaw mu nu keys) n` when nonce coordinates are uniform. -/
theorem expectation_tapeLaw_wallet_unif
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (hUnifNonce : ∀ (k : Fin 8) (b : State), nu (k, .nonce) b = 1 / (Fintype.card State : ℚ))
    (n : ℕ) (f : (Fin n → PC50) → ℚ) :
    expectation (tapeLaw (PublicCampaign.walletLaw mu nu keys) n) f =
      ∑ oth : OtherTuple n, otherWeight nu n oth *
        unifNonceExpect n (fun nonces => f ((splitCoinsEquiv n).symm (nonces, oth))) := by
  unfold PublicCampaign.walletLaw
  rw [expectation_tapeLaw_ofWeights]
  rw [Fintype.sum_equiv (splitCoinsEquiv n) _ (fun p =>
    (∏ i : Fin n, mu ((splitCoinsEquiv n).symm p i)) * f ((splitCoinsEquiv n).symm p))
    (fun rc => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun oth _ => ?_
  unfold unifNonceExpect
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun nonces _ => ?_
  have hprod :
      (∏ i : Fin n, mu ((splitCoinsEquiv n).symm (nonces, oth) i)) =
        otherWeight nu n oth / (Fintype.card (NonceTuple n) : ℚ) := by
    have hstep : ∀ i : Fin n,
        mu ((splitCoinsEquiv n).symm (nonces, oth) i) =
          (∏ _k : Fin 8, (1 / (Fintype.card State : ℚ))) *
          (∏ cn : OtherCoord, nu cn.1 (oth i cn)) := by
      intro i
      rw [keys.prod, prod_coinCoord_split]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        exact hUnifNonce k _
      · refine Finset.prod_congr rfl fun cn _ => ?_
        change nu cn.1 (if h : nonceKey63 cn.1 then nonces (i, cn.1.1) else oth i ⟨cn.1, h⟩) =
          nu cn.1 (oth i cn)
        rw [dif_neg cn.2]
    simp_rw [hstep, Finset.prod_mul_distrib]
    unfold otherWeight
    have hcard : (Fintype.card (NonceTuple n) : ℚ) = ((Fintype.card State : ℚ) ^ 8) ^ n := by
      have hc : Fintype.card (NonceTuple n) = (Fintype.card State ^ 8) ^ n := by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Nat.mul_comm, pow_mul]
      exact_mod_cast hc
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [one_div_pow, one_div_pow, hcard, one_div_mul_eq_div]
  rw [hprod]
  ring

/-- Factorization of `tapeLaw (walletLaw (muTag s nu) (nuTag s nu) (keysTag s keys)) n`. -/
theorem expectation_tapeLaw_wallet_tag (s : Equiv.Perm State)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (n : ℕ) (f : (Fin n → PC50) → ℚ) :
    expectation (tapeLaw (PublicCampaign.walletLaw (muTag s nu) (nuTag s nu) (keysTag s keys)) n) f =
      ∑ oth : OtherTuple n, otherWeight nu n oth *
        tagNonceExpect n s (fun nonces => f ((splitCoinsEquiv n).symm (nonces, oth))) := by
  unfold PublicCampaign.walletLaw
  rw [expectation_tapeLaw_ofWeights]
  rw [Fintype.sum_equiv (splitCoinsEquiv n) _ (fun p =>
    (∏ i : Fin n, muTag s nu ((splitCoinsEquiv n).symm p i)) * f ((splitCoinsEquiv n).symm p))
    (fun rc => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun oth _ => ?_
  unfold tagNonceExpect
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun nonces : NonceTuple n => ∀ i k, tag s (nonces (i, k)) = k)]
  have hzero :
      (∑ nonces ∈ Finset.univ.filter (fun nonces : NonceTuple n => ¬ ∀ i k, tag s (nonces (i, k)) = k),
        (∏ i : Fin n, muTag s nu ((splitCoinsEquiv n).symm (nonces, oth) i)) *
          f ((splitCoinsEquiv n).symm (nonces, oth))) = 0 := by
    refine Finset.sum_eq_zero fun nonces hnonces => ?_
    have hnot : ¬ ∀ i k, tag s (nonces (i, k)) = k := (Finset.mem_filter.mp hnonces).2
    push Not at hnot
    rcases hnot with ⟨i, k, hne⟩
    have hmu0 : muTag s nu ((splitCoinsEquiv n).symm (nonces, oth) i) = 0 := by
      by_contra hnz
      have htag := muTag_support_tagged s nu _ hnz k
      have hnk : nonceKey63 (k, .nonce) := rfl
      simp only [splitCoinsEquiv, Equiv.coe_fn_symm_mk, dif_pos hnk] at htag
      exact hne htag
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hmu0, zero_mul]
  rw [hzero, add_zero]
  change ∑ nonces ∈ tagTupleSet n s, _ = _
  refine Finset.sum_congr rfl fun nonces hnonces => ?_
  have htagAll : ∀ i k, tag s (nonces (i, k)) = k := (Finset.mem_filter.mp hnonces).2
  have hprod :
      (∏ i : Fin n, muTag s nu ((splitCoinsEquiv n).symm (nonces, oth) i)) =
        otherWeight nu n oth / ((tagTupleSet n s).card : ℚ) := by
    have hstep : ∀ i : Fin n,
        muTag s nu ((splitCoinsEquiv n).symm (nonces, oth) i) =
          (∏ _k : Fin 8, (1 / (2 ^ 253 : ℚ))) *
          (∏ cn : OtherCoord, nu cn.1 (oth i cn)) := by
      intro i
      rw [muTag, prod_coinCoord_split]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        have hnk : nonceKey63 (k, .nonce) := rfl
        change nuTag s nu (k, .nonce)
          (if h : nonceKey63 (k, .nonce) then nonces (i, k) else oth i ⟨(k, .nonce), h⟩) =
          1 / (2 ^ 253 : ℚ)
        rw [dif_pos hnk]
        simp only [nuTag, hnk, htagAll i k, ite_true]
      · refine Finset.prod_congr rfl fun cn _ => ?_
        change nuTag s nu cn.1
          (if h : nonceKey63 cn.1 then nonces (i, cn.1.1) else oth i ⟨cn.1, h⟩) =
          nu cn.1 (oth i cn)
        rw [dif_neg cn.2]
        simp only [nuTag, cn.2, ite_false]
    simp_rw [hstep, Finset.prod_mul_distrib]
    unfold otherWeight
    have hcard : ((tagTupleSet n s).card : ℚ) = ((2 ^ 253 : ℚ) ^ 8) ^ n := by
      rw [tagTupleSet_card, pow_mul]
      push_cast
      rfl
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [one_div_pow, one_div_pow, hcard, one_div_mul_eq_div]
  rw [hprod]
  ring

section Campaign
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : ℕ}
variable (P : Fin m → PublicProtocol pivot F E)

/-- Canonical draw determined by `table` and the `n` real wallet coin vectors `rc`. -/
def canonDraw (D : Finset Bytes) (n : ℕ) (rest : MultiCampaign.Rest P)
    (table : ↥D → State) (rc : Fin n → PC50) :
    HonestCall.Draw Unit Bytes State (MultiRpl.Seed P) :=
  MultiRpl.drawOfInd P D n rest table
    (fun i => ⟨rc i, rest.tailSeed.simCoins, rest.tailSeed.tapes⟩)
    (fun _ => rest.tailSeed)

/-- Collapsing `tapeLaw (tableSeedLaw P wallet) n` when the test depends only on `realCoins`. -/
theorem expectation_tapeLaw_tableSeedLaw_realCoins (wallet : HonestCall.Law PC50) :
    ∀ (n : ℕ) (f : (Fin n → PC50) → ℚ),
      expectation (tapeLaw (Multi.tableSeedLaw P wallet) n)
        (fun real => f (fun i => (real i).realCoins)) =
      expectation (tapeLaw wallet n) f := by
  intro n
  induction n with
  | zero =>
    intro f
    simp only [tapeLaw, expectation_point]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro f
    simp only [tapeLaw, Multi.tableSeedLaw, expectation_bind, expectation_push]
    refine congrArg (expectation wallet) ?_
    funext head
    have hcons : ∀ (sim : PC50) (tapes : ∀ i, TapeFor P i) (tail : Fin n → Multi.TableSeed P),
        (fun i : Fin (n + 1) =>
          (Fin.cons (α := fun _ => Multi.TableSeed P) ⟨head, sim, tapes⟩ tail i).realCoins) =
        Fin.cons head (fun i : Fin n => (tail i).realCoins) := by
      intro sim tapes tail
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    simp_rw [hcons, expectation_const]
    exact ih (fun tail => f (Fin.cons head tail))

/-- Reduction of `(MultiRpl.lawInd P D n rest wallet).mass Ev` to `table` and `realCoins`. -/
theorem lawInd_mass_eq_table_realCoins
    (D : Finset Bytes) (n : ℕ) (rest : MultiCampaign.Rest P) (wallet : HonestCall.Law PC50)
    (Ev : HonestCall.Draw Unit Bytes State (MultiRpl.Seed P) → Prop)
    (hEv : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiRpl.Seed P),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ i : Fin n, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
      (∀ i : Fin n, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
      (Ev d1 ↔ Ev d2)) :
    (MultiRpl.lawInd P D n rest wallet).mass Ev =
      expectation (FiniteLaw.uniformLaw (↥D → State)) (fun table =>
        expectation (tapeLaw wallet n) (fun rc =>
          indicator (Ev (canonDraw P D n rest table rc)))) := by
  rw [mass_expectation, MultiRpl.lawInd_expectation]
  refine congrArg (expectation (FiniteLaw.uniformLaw (↥D → State))) ?_
  funext table
  have heq : ∀ (real sim : Fin n → MultiRpl.Seed P),
      indicator (Ev (MultiRpl.drawOfInd P D n rest table real sim)) =
        indicator (Ev (canonDraw P D n rest table (fun i => (real i).realCoins))) := by
    intro real sim
    have hiff : Ev (MultiRpl.drawOfInd P D n rest table real sim) ↔
        Ev (canonDraw P D n rest table (fun i => (real i).realCoins)) := by
      apply hEv
      · rfl
      · rfl
      · intro i
        simp only [MultiRpl.drawOfInd, canonDraw, MultiCampaign.drawOf, MultiCampaign.seedAt,
          dif_pos i.isLt]
      · intro i
        simp only [MultiRpl.drawOfInd, canonDraw, MultiCampaign.drawOf, MultiCampaign.seedAt,
          dif_pos i.isLt]
    congr 1
    exact propext hiff
  simp_rw [heq, expectation_const]
  exact expectation_tapeLaw_tableSeedLaw_realCoins P wallet n
    (fun rc => indicator (Ev (canonDraw P D n rest table rc)))

/-- Main campaign theorem: for a fixed domain `D` (independent of `s`) and an event `Ev`
depending only on the oracle, `ownCoins`, and the real wallet coins of the `n` calls,
the mass under uniform nonces is bounded above by the permutation average of the mass
under the tagged laws `(muTag s nu, nuTag s nu)` plus `errIdx n`. -/
theorem lawInd_mass_le_permMean_tag
    (D : Finset Bytes) (n : ℕ) (rest : MultiCampaign.Rest P)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (hUnifNonce : ∀ (k : Fin 8) (b : State), nu (k, .nonce) b = 1 / (Fintype.card State : ℚ))
    (Ev : HonestCall.Draw Unit Bytes State (MultiRpl.Seed P) → Prop)
    (hEv : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiRpl.Seed P),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ i : Fin n, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
      (∀ i : Fin n, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
      (Ev d1 ↔ Ev d2)) :
    (MultiRpl.lawInd P D n rest (PublicCampaign.walletLaw mu nu keys)).mass Ev ≤
      permMean (fun s : Equiv.Perm State =>
        (MultiRpl.lawInd P D n rest
          (PublicCampaign.walletLaw (muTag s nu) (nuTag s nu) (keysTag s keys))).mass Ev) +
      errIdx n := by
  rw [lawInd_mass_eq_table_realCoins P D n rest _ Ev hEv]
  have htagEq : ∀ s : Equiv.Perm State,
      (MultiRpl.lawInd P D n rest
        (PublicCampaign.walletLaw (muTag s nu) (nuTag s nu) (keysTag s keys))).mass Ev =
      expectation (FiniteLaw.uniformLaw (↥D → State)) (fun table =>
        ∑ oth : OtherTuple n, otherWeight nu n oth *
          tagNonceExpect n s (fun nonces =>
            indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth)))))) := by
    intro s
    rw [lawInd_mass_eq_table_realCoins P D n rest _ Ev hEv]
    refine congrArg (expectation (FiniteLaw.uniformLaw (↥D → State))) ?_
    funext table
    exact expectation_tapeLaw_wallet_tag s keys n _
  simp_rw [htagEq]
  -- Pointwise bound for each fixed oracle table `table : ↥D → State`.
  have htable : ∀ table : ↥D → State,
      expectation (tapeLaw (PublicCampaign.walletLaw mu nu keys) n) (fun rc =>
        indicator (Ev (canonDraw P D n rest table rc))) ≤
      permMean (fun s : Equiv.Perm State =>
        ∑ oth : OtherTuple n, otherWeight nu n oth *
          tagNonceExpect n s (fun nonces =>
            indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth)))))) +
      errIdx n := by
    intro table
    rw [expectation_tapeLaw_wallet_unif keys hUnifNonce n]
    have hoth : ∀ oth : OtherTuple n,
        otherWeight nu n oth *
          unifNonceExpect n (fun nonces =>
            indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth))))) ≤
        otherWeight nu n oth *
          (permMean (fun s : Equiv.Perm State =>
            tagNonceExpect n s (fun nonces =>
              indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth)))))) +
           errIdx n) := by
      intro oth
      refine mul_le_mul_of_nonneg_left ?_ (otherWeight_nonneg nu keys.nonneg n oth)
      refine unifNonceExpect_le_permMean_tagNonceExpect n _ (fun _ => ?_) (fun _ => ?_)
      · unfold indicator; split_ifs <;> norm_num
      · unfold indicator; split_ifs <;> norm_num
    calc
      ∑ oth : OtherTuple n, otherWeight nu n oth *
          unifNonceExpect n (fun nonces =>
            indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth)))))
          ≤ ∑ oth : OtherTuple n, otherWeight nu n oth *
              (permMean (fun s : Equiv.Perm State =>
                tagNonceExpect n s (fun nonces =>
                  indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth)))))) +
               errIdx n) := Finset.sum_le_sum fun oth _ => hoth oth
      _ = (∑ oth : OtherTuple n, otherWeight nu n oth *
            permMean (fun s : Equiv.Perm State =>
              tagNonceExpect n s (fun nonces =>
                indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth))))))) +
          (∑ oth : OtherTuple n, otherWeight nu n oth * errIdx n) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
      _ = permMean (fun s : Equiv.Perm State =>
            ∑ oth : OtherTuple n, otherWeight nu n oth *
              tagNonceExpect n s (fun nonces =>
                indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth)))))) +
          errIdx n := by
            congr 1
            · unfold permMean
              simp_rw [mul_div_assoc', Finset.mul_sum]
              rw [← Finset.sum_div, Finset.sum_comm]
            · rw [← Finset.sum_mul, otherWeight_sum nu keys.total n, one_mul]
  -- Average `htable` over `table : ↥D → State`.
  have hDpos : (0 : ℚ) < (Fintype.card (↥D → State) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := ↥D → State)
  have hunif : ∀ f : (↥D → State) → ℚ,
      expectation (FiniteLaw.uniformLaw (↥D → State)) f =
        (∑ table : ↥D → State, f table) / (Fintype.card (↥D → State) : ℚ) := by
    intro f
    rw [FiniteLaw.uniformLaw, expectation_ofWeights]
    simp only [uniform, one_div_mul_eq_div, Finset.sum_div]
  simp_rw [hunif]
  calc
    (∑ table : ↥D → State,
        expectation (tapeLaw (PublicCampaign.walletLaw mu nu keys) n) (fun rc =>
          indicator (Ev (canonDraw P D n rest table rc)))) / (Fintype.card (↥D → State) : ℚ)
        ≤ (∑ table : ↥D → State,
            (permMean (fun s : Equiv.Perm State =>
              ∑ oth : OtherTuple n, otherWeight nu n oth *
                tagNonceExpect n s (fun nonces =>
                  indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth)))))) +
             errIdx n)) / (Fintype.card (↥D → State) : ℚ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun table _ => htable table) hDpos.le
    _ = (∑ table : ↥D → State,
          permMean (fun s : Equiv.Perm State =>
            ∑ oth : OtherTuple n, otherWeight nu n oth *
              tagNonceExpect n s (fun nonces =>
                indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth))))))) /
          (Fintype.card (↥D → State) : ℚ) +
        (∑ _table : ↥D → State, errIdx n) / (Fintype.card (↥D → State) : ℚ) := by
          rw [Finset.sum_add_distrib, add_div]
    _ = permMean (fun s : Equiv.Perm State =>
          (∑ table : ↥D → State,
            ∑ oth : OtherTuple n, otherWeight nu n oth *
              tagNonceExpect n s (fun nonces =>
                indicator (Ev (canonDraw P D n rest table ((splitCoinsEquiv n).symm (nonces, oth)))))) /
            (Fintype.card (↥D → State) : ℚ)) +
        errIdx n := by
          congr 1
          · unfold permMean
            rw [← Finset.sum_div, Finset.sum_comm]
            simp_rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun table _ =>
                Finset.sum_congr rfl fun oth _ => div_right_comm _ _ _
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hDpos.ne']

/-- Specialization of `lawInd_mass_le_permMean_tag` to the uniform wallet law
`(PTOP.Satisfier.walletMu, PTOP.Satisfier.walletNu)`. -/
theorem lawInd_mass_wallet_le_permMean_tag
    (D : Finset Bytes) (n : ℕ) (rest : MultiCampaign.Rest P)
    (Ev : HonestCall.Draw Unit Bytes State (MultiRpl.Seed P) → Prop)
    (hEv : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiRpl.Seed P),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ i : Fin n, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
      (∀ i : Fin n, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
      (Ev d1 ↔ Ev d2)) :
    (MultiRpl.lawInd P D n rest
        (PublicCampaign.walletLaw walletMu walletNu wallet_product)).mass Ev ≤
      permMean (fun s : Equiv.Perm State =>
        (MultiRpl.lawInd P D n rest
          (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu)
            (wallet_keysTag s))).mass Ev) +
      errIdx n :=
  lawInd_mass_le_permMean_tag P D n rest wallet_product (fun _ _ => rfl) Ev hEv

end Campaign

#check @lawInd_mass_le_permMean_tag
#check @lawInd_mass_wallet_le_permMean_tag
#print axioms lawInd_mass_le_permMean_tag
#print axioms lawInd_mass_wallet_le_permMean_tag

end AspisRRIdxLaw
end
