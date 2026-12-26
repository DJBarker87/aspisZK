import Sound.Registered
import Sound.Guarantee
import Sound.FreshCampaign
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
Concrete `Geometry M F G` satisfying `Codes` over the actual V2 field tower
`M = ZMod (2^31 - 1)`, `F = AdjoinRoot (X^5 - X - 6)`, `G = AdjoinRoot (X^2 + 1)`.
-/

open Polynomial Finset
open scoped Classical
noncomputable section

namespace V2.Referee.Sound

open V2.Sound V2.Sound.IOP

local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩

theorem finite_of_order {U : Type} {n : ℕ} (h : Nat.card U = p^n) :
    Finite U := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ prime_p.ne_zero)

local instance : Fintype F := @Fintype.ofFinite _ (finite_of_order card_f)
local instance : Fintype G := @Fintype.ofFinite _ (finite_of_order field_tower.2)

/-! ### Part 1: Norm-1 circle points in `M` of order `2^31` and `φ(X) = 8X^4 - 8X^2 + 1` -/

private theorem quadM_irred : Irreducible (quadratic M) := by
  have quad_irred_of_card {K : Type} [Field K] (h : Nat.card K = p) :
      Irreducible (quadratic K) := by
    have hp : p % 4 = 3 := by decide
    have hm : Nat.card K % 4 = 3 := by rw [h]; exact hp
    haveI : Finite K := Nat.finite_of_card_ne_zero (by rw [h]; exact prime_p.ne_zero)
    letI := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card] at hm
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro y hy
    exact FiniteField.isSquare_neg_one_iff.mp ⟨y, by rw [← sq, hy]⟩ hm
  have cardM (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n :=
    Nat.card_eq_fintype_card.trans (ZMod.card n)
  exact quad_irred_of_card (cardM p)

local instance : Fact (Irreducible (quadratic M)) := ⟨quadM_irred⟩

private abbrev C2 := AdjoinRoot (quadratic M)

private theorem card_C2 : Nat.card C2 = p^2 := by
  have cardM (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n :=
    Nat.card_eq_fintype_card.trans (ZMod.card n)
  rw [quotient_card quadM_irred.ne_zero, cardM p,
    quadratic, natDegree_sub_C, natDegree_X_pow]

local instance : Fintype C2 := @Fintype.ofFinite _ (finite_of_order card_C2)

private theorem card_C2_fintype : Fintype.card C2 = p^2 := by
  rw [← Nat.card_eq_fintype_card, card_C2]

private instance : CharP C2 p :=
  charP_of_injective_algebraMap (algebraMap M C2).injective p

private theorem exists_circle_gen : ∃ ζ : C2ˣ, orderOf ζ = p + 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C2ˣ)
  have hord_g : orderOf g = p^2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, card_C2_fintype]
  have hfac : p^2 - 1 = (p - 1) * (p + 1) := by
    have : 1 ≤ p := prime_p.one_le
    zify [this, show 1 ≤ p^2 from Nat.one_le_pow _ _ prime_p.pos]
    ring
  refine ⟨g ^ (p - 1), ?_⟩
  rw [orderOf_pow' g (by unfold p; omega), hord_g, hfac]
  have hpos : 0 < p - 1 := by unfold p; omega
  rw [Nat.gcd_eq_right (Nat.dvd_mul_right (p - 1) (p + 1)), Nat.mul_div_cancel_left _ hpos]

private def ζ : C2ˣ := exists_circle_gen.choose
private theorem order_ζ : orderOf ζ = p + 1 := exists_circle_gen.choose_spec
private theorem order_ζ_pow2 : orderOf ζ = 2^31 := by
  rw [order_ζ]; unfold p; omega

private theorem two_ne_zero_M : (2 : M) ≠ 0 := by
  intro h
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  unfold p at this; omega

private theorem two_ne_zero_C2 : (2 : C2) ≠ 0 := by
  intro h
  apply two_ne_zero_M
  apply (algebraMap M C2).injective
  rw [map_ofNat, map_zero]
  exact h

private theorem frob_root_C2 : (AdjoinRoot.root (quadratic M)) ^ p = -AdjoinRoot.root (quadratic M) := by
  let u := AdjoinRoot.root (quadratic M)
  have hu2 : u ^ 2 = -1 := by
    have hr : eval₂ (AdjoinRoot.of (quadratic M)) u (X ^ 2 - C (-1)) = 0 :=
      AdjoinRoot.eval₂_root (quadratic M)
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_neg, map_one, sub_neg_eq_add] at hr
    exact eq_neg_of_add_eq_zero_left hr
  have hp_eq : p = 2 * (2^30 - 1) + 1 := by unfold p; omega
  have hodd : Odd (2^30 - 1 : ℕ) := ⟨2^29 - 1, by norm_num⟩
  calc u ^ p = u ^ (2 * (2^30 - 1) + 1) := congrArg (u ^ ·) hp_eq
    _ = (u ^ 2) ^ (2^30 - 1) * u := by rw [pow_succ, pow_mul]
    _ = (-1) ^ (2^30 - 1) * u := by rw [hu2]
    _ = -1 * u := by rw [hodd.neg_one_pow]
    _ = -u := by ring

private theorem in_M_of_frob_fix (y : C2) (hy : y ^ p = y) :
    ∃ a : M, algebraMap M C2 a = y := by
  have hdeg : (quadratic M).natDegree = 2 := by
    rw [quadratic, natDegree_sub_C, natDegree_X_pow]
  let pb := AdjoinRoot.powerBasis quadM_irred.ne_zero
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, hdeg]
  let c := pb.basis.repr y
  let i0 : Fin pb.dim := (finCongr hdim).symm 0
  let i1 : Fin pb.dim := (finCongr hdim).symm 1
  let a : M := c i0
  let b : M := c i1
  have hy_eq : y = algebraMap M C2 a + algebraMap M C2 b * AdjoinRoot.root (quadratic M) := by
    have hsum := (pb.basis.sum_repr y).symm
    rw [← (finCongr hdim).symm.sum_comp, Fin.sum_univ_two] at hsum
    have h0 : pb.basis i0 = 1 := by
      rw [pb.basis_eq_pow]; simp [i0]
    have h1 : pb.basis i1 = AdjoinRoot.root (quadratic M) := by
      rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]; simp [i1]
    change y = a • pb.basis i0 + b • pb.basis i1 at hsum
    rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
    exact hsum
  have pow_card_zmod {n : ℕ} [Fact n.Prime] (x : ZMod n) : x ^ n = x := by
    have h := FiniteField.pow_card x
    rwa [ZMod.card] at h
  have hap : a ^ p = a := pow_card_zmod a
  have hbp : b ^ p = b := pow_card_zmod b
  have hfrob : y ^ p = algebraMap M C2 a - algebraMap M C2 b * AdjoinRoot.root (quadratic M) := by
    rw [hy_eq, add_pow_char, mul_pow, ← map_pow (algebraMap M C2) a p,
      ← map_pow (algebraMap M C2) b p, hap, hbp, frob_root_C2]
    ring
  have hdiff : 2 * algebraMap M C2 b * AdjoinRoot.root (quadratic M) = 0 := by
    have h := hy.symm.trans hfrob
    rw [hy_eq] at h
    linear_combination h
  have hu_ne : AdjoinRoot.root (quadratic M) ≠ 0 := by
    intro h0
    have hsq : (AdjoinRoot.root (quadratic M)) ^ 2 = -1 := by
      have h' : eval₂ (AdjoinRoot.of (quadratic M)) (AdjoinRoot.root (quadratic M)) (X ^ 2 - C (-1)) = 0 :=
        AdjoinRoot.eval₂_root (quadratic M)
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_neg, map_one, sub_neg_eq_add] at h'
      exact eq_neg_of_add_eq_zero_left h'
    rw [h0, zero_pow (by decide)] at hsq
    exact one_ne_zero (neg_eq_zero.mp hsq.symm)
  have hb0 : algebraMap M C2 b = 0 := by
    have h1 := (mul_eq_zero.mp hdiff).resolve_right hu_ne
    exact (mul_eq_zero.mp h1).resolve_left two_ne_zero_C2
  refine ⟨a, ?_⟩
  rw [hy_eq, hb0, zero_mul, add_zero]

private theorem exists_cos (k : ℕ) :
    ∃ a : M, algebraMap M C2 a = ((ζ ^ k : C2ˣ) + ((ζ ^ k : C2ˣ)⁻¹ : C2ˣ) : C2) / 2 := by
  apply in_M_of_frob_fix
  have hζp : (ζ : C2) ^ p = ((ζ⁻¹ : C2ˣ) : C2) := by
    have h1 : (ζ : C2) ^ (p + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← order_ζ, pow_orderOf_eq_one, Units.val_one]
    apply mul_right_cancel₀ (Units.ne_zero ζ)
    rw [← pow_succ, h1]
    exact (Units.inv_mul ζ).symm
  have hζkp : ((ζ ^ k : C2ˣ) : C2) ^ p = (((ζ ^ k : C2ˣ)⁻¹ : C2ˣ) : C2) := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k p, pow_mul, hζp,
      ← Units.val_pow_eq_pow_val, inv_pow]
  have hζkip : (((ζ ^ k : C2ˣ)⁻¹ : C2ˣ) : C2) ^ p = ((ζ ^ k : C2ˣ) : C2) := by
    have hinv : ((ζ⁻¹ : C2ˣ) : C2) ^ p = (ζ : C2) := by
      apply mul_right_cancel₀ (Units.ne_zero ζ⁻¹)
      rw [← pow_succ]
      have h1 : ((ζ⁻¹ : C2ˣ) : C2) ^ (p + 1) = 1 := by
        rw [← Units.val_pow_eq_pow_val, inv_pow, ← order_ζ, pow_orderOf_eq_one, inv_one,
          Units.val_one]
      rw [h1]
      exact (Units.mul_inv ζ).symm
    rw [← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k p, pow_mul, hinv,
      ← Units.val_pow_eq_pow_val]
  have h2M : (2 : M) ^ p = 2 := by
    have pow_card_zmod {n : ℕ} [Fact n.Prime] (x : ZMod n) : x ^ n = x := by
      have h := FiniteField.pow_card x
      rwa [ZMod.card] at h
    exact pow_card_zmod (2 : M)
  have h2p : (2 : C2) ^ p = 2 := by
    rw [← map_ofNat (algebraMap M C2) 2, ← map_pow, h2M]
  rw [div_pow, add_pow_char, hζkp, hζkip, h2p, add_comm]

private def cosM (k : ℕ) : M := (exists_cos k).choose

private theorem cosM_spec (k : ℕ) :
    algebraMap M C2 (cosM k) = ((ζ ^ k : C2ˣ) + ((ζ ^ k : C2ˣ)⁻¹ : C2ˣ) : C2) / 2 :=
  (exists_cos k).choose_spec

private theorem cosM_double (k : ℕ) : 2 * (cosM k) ^ 2 - 1 = cosM (2 * k) := by
  apply (algebraMap M C2).injective
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, cosM_spec]
  have h2 : (2 : C2) ≠ 0 := two_ne_zero_C2
  have hu : ((ζ ^ k : C2ˣ) : C2) * (((ζ ^ k : C2ˣ)⁻¹ : C2ˣ) : C2) = 1 :=
    Units.mul_inv (ζ ^ k)
  have hpow : ((ζ ^ (2 * k) : C2ˣ) : C2) = ((ζ ^ k : C2ˣ) : C2) ^ 2 := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_comm, pow_mul]
  have hpow_inv : (((ζ ^ (2 * k) : C2ˣ)⁻¹ : C2ˣ) : C2) =
      (((ζ ^ k : C2ˣ)⁻¹ : C2ˣ) : C2) ^ 2 := by
    rw [← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_comm, pow_mul]
  rw [hpow, hpow_inv]
  field_simp [h2]
  linear_combination 2 * hu

private theorem cosM_quad (k : ℕ) :
    8 * (cosM k) ^ 4 - 8 * (cosM k) ^ 2 + 1 = cosM (4 * k) := by
  have h1 := cosM_double k
  have h2 := cosM_double (2 * k)
  rw [← h1] at h2
  have h4 : 4 * k = 2 * (2 * k) := by ring
  rw [h4, ← h2]
  ring

private theorem cosM_eq_iff {k l : ℕ} (h : cosM k = cosM l) :
    k ≡ l [MOD 2^31] ∨ 2^31 ∣ k + l := by
  have hc := congrArg (algebraMap M C2) h
  rw [cosM_spec, cosM_spec] at hc
  have h2 : (2 : C2) ≠ 0 := two_ne_zero_C2
  have hsum : ((ζ ^ k : C2ˣ) : C2) + (((ζ ^ k : C2ˣ)⁻¹ : C2ˣ) : C2) =
      ((ζ ^ l : C2ˣ) : C2) + (((ζ ^ l : C2ˣ)⁻¹ : C2ˣ) : C2) :=
    (div_left_inj' h2).mp hc
  have hmul : (((ζ ^ k : C2ˣ) : C2) - ((ζ ^ l : C2ˣ) : C2)) *
      (((ζ ^ k : C2ˣ) : C2) * ((ζ ^ l : C2ˣ) : C2) - 1) = 0 := by
    have hk := Units.mul_inv (ζ ^ k)
    have hl := Units.mul_inv (ζ ^ l)
    have h' := congrArg (fun t => t * ((ζ ^ k : C2ˣ) : C2) * ((ζ ^ l : C2ˣ) : C2)) hsum
    linear_combination h' - (((ζ ^ l : C2ˣ) : C2)) * hk + (((ζ ^ k : C2ˣ) : C2)) * hl
  rcases mul_eq_zero.mp hmul with h1 | h2
  · left
    have heq : (ζ ^ k : C2ˣ) = ζ ^ l := Units.ext (sub_eq_zero.mp h1)
    rw [pow_eq_pow_iff_modEq, order_ζ_pow2] at heq
    exact heq
  · right
    have heq : ζ ^ (k + l) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, pow_add, ← Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val, Units.val_one]
      exact sub_eq_zero.mp h2
    rw [← order_ζ_pow2]
    exact orderOf_dvd_of_pow_eq_one heq

private def expIdx (v : Line₂) (a b : Lane) : ℕ :=
  (2 * v.val + 1) + 2^27 * a.val + 2^29 * b.val

def tNode (i : Circle) : M := cosM (expIdx i.1.1 i.1.2 i.2)
private def yNodeM (i : Line₁) : M := cosM (4 * expIdx i.1 i.2 0)
def zNodeM (i : Line₂) : M := cosM (16 * expIdx i 0 0)

private theorem tNode_inj : Function.Injective tNode := by
  rintro ⟨⟨v₁, a₁⟩, b₁⟩ ⟨⟨v₂, a₂⟩, b₂⟩ h
  have hv1 := v₁.isLt; have hv2 := v₂.isLt
  have ha1 := a₁.isLt; have ha2 := a₂.isLt
  have hb1 := b₁.isLt; have hb2 := b₂.isLt
  rcases cosM_eq_iff h with hmod | hdvd
  · have he1 : expIdx v₁ a₁ b₁ < 2^31 := by unfold expIdx; omega
    have he2 : expIdx v₂ a₂ b₂ < 2^31 := by unfold expIdx; omega
    have heq : expIdx v₁ a₁ b₁ = expIdx v₂ a₂ b₂ := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt he1, Nat.mod_eq_of_lt he2] at hmod
    unfold expIdx at heq
    have : v₁.val = v₂.val ∧ a₁.val = a₂.val ∧ b₁.val = b₂.val := by omega
    exact Prod.ext (Prod.ext (Fin.ext this.1) (Fin.ext this.2.1)) (Fin.ext this.2.2)
  · exfalso
    obtain ⟨m, hm⟩ := hdvd
    unfold expIdx at hm
    omega

private theorem yNodeM_inj : Function.Injective yNodeM := by
  rintro ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ h
  have hv1 := v₁.isLt; have hv2 := v₂.isLt
  have ha1 := a₁.isLt; have ha2 := a₂.isLt
  rcases cosM_eq_iff h with hmod | hdvd
  · have he1 : 4 * expIdx v₁ a₁ 0 < 2^31 := by unfold expIdx; omega
    have he2 : 4 * expIdx v₂ a₂ 0 < 2^31 := by unfold expIdx; omega
    have heq : 4 * expIdx v₁ a₁ 0 = 4 * expIdx v₂ a₂ 0 := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt he1, Nat.mod_eq_of_lt he2] at hmod
    unfold expIdx at heq
    have : v₁.val = v₂.val ∧ a₁.val = a₂.val := by omega
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  · exfalso
    obtain ⟨m, hm⟩ := hdvd
    unfold expIdx at hm
    omega

private theorem zNodeM_inj : Function.Injective zNodeM := by
  intro v₁ v₂ h
  have hv1 := v₁.isLt; have hv2 := v₂.isLt
  rcases cosM_eq_iff h with hmod | hdvd
  · have he1 : 16 * expIdx v₁ 0 0 < 2^31 := by unfold expIdx; omega
    have he2 : 16 * expIdx v₂ 0 0 < 2^31 := by unfold expIdx; omega
    have heq : 16 * expIdx v₁ 0 0 = 16 * expIdx v₂ 0 0 := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt he1, Nat.mod_eq_of_lt he2] at hmod
    unfold expIdx at heq
    exact Fin.ext (by omega)
  · exfalso
    obtain ⟨m, hm⟩ := hdvd
    unfold expIdx at hm
    omega

private def phi (K : Type) [Field K] : K[X] := C 8 * X ^ 4 - C 8 * X ^ 2 + 1

private theorem ζ_pow_period (a k : ℕ) : ζ ^ (a + k * 2^31) = ζ ^ a := by
  have hζ : ζ ^ (2^31 : ℕ) = 1 := by
    rw [← order_ζ_pow2]; exact pow_orderOf_eq_one ζ
  rw [pow_add, mul_comm k (2^31), pow_mul, hζ, one_pow, mul_one]

private theorem phi_eval_t (i : Line₁) (k : Lane) :
    (phi M).eval (tNode (i, k)) = yNodeM i := by
  simp only [phi, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one,
    tNode, yNodeM, cosM_quad]
  have hmod : 4 * expIdx i.1 i.2 k = 4 * expIdx i.1 i.2 0 + k.val * 2^31 := by
    unfold expIdx; simp; ring
  apply (algebraMap M C2).injective
  rw [cosM_spec, cosM_spec, hmod, ζ_pow_period]

private theorem phi_eval_y (i : Line₂) (k : Lane) :
    (phi M).eval (yNodeM (i, k)) = zNodeM i := by
  simp only [phi, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one,
    yNodeM, zNodeM, cosM_quad]
  have hmod : 4 * (4 * expIdx i k 0) = 16 * expIdx i 0 0 + k.val * 2^31 := by
    unfold expIdx; simp; ring
  apply (algebraMap M C2).injective
  rw [cosM_spec, cosM_spec, hmod, ζ_pow_period]

/-! ### Part 2: Base-`φ` polynomial bases and 4-point Vandermonde transforms -/

private theorem ofFn_deg {K : Type} [Field K] {n : ℕ} (v : Fin n → K) :
    (ofFn n v).natDegree ≤ n - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  apply ofFn_coeff_eq_zero_of_ge
  omega

private theorem eight_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) : (8 : K) ≠ 0 := by
  have : (8 : K) = 2 ^ 3 := by norm_num
  rw [this]; exact pow_ne_zero 3 h2

private def phiMonic (K : Type) [Field K] : K[X] := X ^ 4 - X ^ 2 + C ((8 : K)⁻¹)

private theorem phiMonic_monic {K : Type} [Field K] : (phiMonic K).Monic := by
  unfold phiMonic
  have h1 : (X ^ 4 - X ^ 2 : K[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide))
  have hdeg : (X ^ 4 - X ^ 2 : K[X]).natDegree = 4 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_X_pow]; decide
  have hlt : (C ((8 : K)⁻¹) : K[X]).degree < (X ^ 4 - X ^ 2 : K[X]).degree := by
    rw [degree_eq_natDegree h1.ne_zero, hdeg]
    exact degree_C_le.trans_lt (by decide)
  exact h1.add_of_left hlt

private theorem phiMonic_natDegree {K : Type} [Field K] : (phiMonic K).natDegree = 4 := by
  unfold phiMonic
  have hsub : (X ^ 4 - X ^ 2 : K[X]).natDegree = 4 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_X_pow]; decide
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hsub
  · rw [hsub]; exact (natDegree_C _).trans_lt (by decide)

private theorem phi_eq_eight_mul {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    phi K = C 8 * phiMonic K := by
  unfold phi phiMonic
  have h8 : (8 : K) ≠ 0 := eight_ne_zero h2
  rw [mul_add, mul_sub, ← C_mul, mul_inv_cancel₀ h8, C_1]

private theorem phi_natDegree {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (phi K).natDegree = 4 := by
  rw [phi_eq_eight_mul h2, natDegree_C_mul (eight_ne_zero h2), phiMonic_natDegree]

private theorem phi_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    phi K ≠ 0 := by
  intro h
  have := phi_natDegree h2
  rw [h, natDegree_zero] at this
  omega

private theorem map_phi {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) :
    (phi K₁).map f = phi K₂ := by
  simp [phi, map_ofNat]

private theorem eval_ofFn_4 {K : Type} [Field K] (a : Lane → K) (x : K) :
    (ofFn 4 a).eval x = ∑ j : Lane, a j * x ^ j.val := by
  rw [ofFn_eq_sum_monomial, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial]

private theorem natDegree_comp_phi {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (q : K[X]) :
    (q.comp (phi K)).natDegree ≤ 4 * q.natDegree := by
  rw [natDegree_comp, phi_natDegree h2, mul_comm]

private theorem sum_lane_const {K : Type} [Field K] (P : K[X]) (hP : P.natDegree ≤ 3) :
    ∑ j : Lane, X ^ j.val * C (P.coeff j.val) = P := by
  ext m
  rw [finsetSum_coeff]
  simp only [coeff_X_pow_mul']
  by_cases hm : m < 4
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro j _ hj
      split
      · rename_i hle
        have hne : m - j.val ≠ 0 := by
          intro h0
          apply hj
          exact Fin.ext (by change j.val = m; omega)
        rw [coeff_C, if_neg hne]
      · rfl
    · intro h; exact (h (mem_univ _)).elim
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    apply Finset.sum_eq_zero
    intro j _
    split
    · rw [coeff_C, if_neg (by omega)]
    · rfl

private theorem base4_unique {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ n : ℕ, ∀ p : Lane → K[X], (∀ j, (p j).natDegree ≤ n) →
      (∑ j : Lane, X ^ j.val * (p j).comp (phi K)) = 0 → ∀ j, p j = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hd hsum
    have hconst (j : Lane) : p j = C ((p j).coeff 0) := eq_C_of_natDegree_le_zero (hd j)
    have hlin : ofFn 4 (fun j => (p j).coeff 0) = 0 := by
      rw [ofFn_eq_sum_monomial]
      convert hsum using 1
      refine sum_congr rfl fun j _ => ?_
      rw [hconst j, C_comp, coeff_C_zero, ← C_mul_X_pow_eq_monomial, mul_comm]
    intro j
    rw [hconst j, unpack hlin j, map_zero]
  | succ n ih =>
    intro p hd hsum
    let r : K[X] := ofFn 4 (fun j => (p j).coeff 0)
    let q : Lane → K[X] := fun j => (p j).divX
    have hsplit (j : Lane) : (p j).comp (phi K) = C ((p j).coeff 0) + phi K * (q j).comp (phi K) := by
      have hp : p j = C ((p j).coeff 0) + X * q j := (Polynomial.X_mul_divX_add (p j)).symm.trans (add_comm _ _)
      conv_lhs => rw [hp]
      rw [add_comp, C_comp, mul_comp, X_comp]
    have hsum' : r + phi K * (∑ j : Lane, X ^ j.val * (q j).comp (phi K)) = 0 := by
      rw [← hsum, mul_sum]
      change ofFn 4 (fun j => (p j).coeff 0) + _ = _
      rw [ofFn_eq_sum_monomial, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [hsplit j, mul_add, ← C_mul_X_pow_eq_monomial, mul_comm (C _), mul_left_comm]
    have hdvd : phiMonic K ∣ r := by
      refine ⟨-(C 8 * (∑ j : Lane, X ^ j.val * (q j).comp (phi K))), ?_⟩
      have hphi := phi_eq_eight_mul h2
      have hsub : r = -(phi K * (∑ j : Lane, X ^ j.val * (q j).comp (phi K))) :=
        eq_neg_of_add_eq_zero_left hsum'
      rw [hsub, hphi]
      ring
    have hr_deg : r.degree < (phiMonic K).degree := by
      rw [degree_eq_natDegree phiMonic_monic.ne_zero, phiMonic_natDegree]
      exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (ofFn_deg _))).trans_lt
        (by decide : (3 : WithBot ℕ) < 4)
    have hr0 : r = 0 := by
      have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd phiMonic_monic).mpr hdvd
      rwa [(modByMonic_eq_self_iff phiMonic_monic).mpr hr_deg] at hrem
    have hq0 : ∑ j : Lane, X ^ j.val * (q j).comp (phi K) = 0 := by
      rw [hr0, zero_add] at hsum'
      exact (mul_eq_zero.mp hsum').resolve_left (phi_ne_zero h2)
    have hqdeg (j : Lane) : (q j).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      change (p j).divX.coeff m = 0
      rw [coeff_divX]
      exact coeff_eq_zero_of_natDegree_lt (by have := hd j; omega)
    have hq_all := ih q hqdeg hq0
    intro j
    have hp := (Polynomial.X_mul_divX_add (p j)).symm
    rw [show (p j).divX = q j from rfl, hq_all j, mul_zero, zero_add, unpack hr0 j, map_zero] at hp
    exact hp

private theorem base4_spans {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ d : ℕ, ∀ P : K[X], P.natDegree ≤ 4 * d + 3 →
      ∃ p : Lane → K[X], (∀ j, (p j).natDegree ≤ d) ∧
        ∑ j : Lane, X ^ j.val * (p j).comp (phi K) = P := by
  intro d
  induction d with
  | zero =>
    intro P hP
    refine ⟨fun j => C (P.coeff j.val), fun j => by simp, ?_⟩
    simpa only [C_comp] using sum_lane_const P (by omega)
  | succ d ih =>
    intro P hP
    let R := P %ₘ phiMonic K
    let Q := C ((8 : K)⁻¹) * (P /ₘ phiMonic K)
    have hPR : P = R + phi K * Q := by
      have hdiv := (modByMonic_add_div P (phiMonic K)).symm
      rw [phi_eq_eight_mul h2]
      have h8 : (8 : K) ≠ 0 := eight_ne_zero h2
      have hmul : C 8 * phiMonic K * (C (8 : K)⁻¹ * (P /ₘ phiMonic K)) =
          phiMonic K * (P /ₘ phiMonic K) := by
        calc C 8 * phiMonic K * (C (8 : K)⁻¹ * (P /ₘ phiMonic K))
            = (C 8 * C (8 : K)⁻¹) * (phiMonic K * (P /ₘ phiMonic K)) := by ring
          _ = C (8 * (8 : K)⁻¹) * (phiMonic K * (P /ₘ phiMonic K)) := by rw [← C_mul]
          _ = phiMonic K * (P /ₘ phiMonic K) := by rw [mul_inv_cancel₀ h8, C_1, one_mul]
      rw [hmul]
      exact hdiv
    have hRdeg : R.natDegree ≤ 3 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hlt := degree_modByMonic_lt P phiMonic_monic
        rw [degree_eq_natDegree hR0, degree_eq_natDegree phiMonic_monic.ne_zero,
          phiMonic_natDegree] at hlt
        exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hlt)
    have hQdeg : Q.natDegree ≤ 4 * d + 3 := by
      have h1 : Q.natDegree ≤ (P /ₘ phiMonic K).natDegree := natDegree_C_mul_le _ _
      have h2' : (P /ₘ phiMonic K).natDegree = P.natDegree - (phiMonic K).natDegree :=
        natDegree_divByMonic P phiMonic_monic
      rw [phiMonic_natDegree] at h2'
      omega
    obtain ⟨q, hqd, hqe⟩ := ih Q hQdeg
    refine ⟨fun j => C (R.coeff j.val) + X * q j, ?_, ?_⟩
    · intro j
      apply (natDegree_add_le _ _).trans (max_le (by simp) _)
      by_cases hqj : q j = 0
      · simp [hqj]
      · rw [natDegree_X_mul hqj]; have := hqd j; omega
    · have hterm (j : Lane) :
          X ^ j.val * (C (R.coeff j.val) + X * q j).comp (phi K) =
          X ^ j.val * C (R.coeff j.val) + phi K * (X ^ j.val * (q j).comp (phi K)) := by
        rw [add_comp, C_comp, mul_comp, X_comp, mul_add, mul_left_comm]
      rw [sum_congr rfl (fun j _ => hterm j), sum_add_distrib, ← mul_sum,
        sum_lane_const R hRdeg, hqe, ← hPR]

private def vander {K : Type} [Field K] (pts : Lane → K) : (Lane → K) →ₗ[K] (Lane → K) where
  toFun a k := ∑ j : Lane, a j * (pts k) ^ j.val
  map_add' x y := by ext k; simp [add_mul, sum_add_distrib]
  map_smul' c x := by ext k; simp [mul_assoc, ← mul_sum]

private theorem vander_bijective {K : Type} [Field K] {pts : Lane → K}
    (inj : Function.Injective pts) : Function.Bijective (vander pts) := by
  have hinj : Function.Injective (vander pts) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hpoly : ofFn 4 a = 0 := by
      by_contra hne
      have hrc := root_count hne (ofFn_deg a) (univ.image pts) (by
        intro y hy
        obtain ⟨k, _, rfl⟩ := mem_image.mp hy
        rw [eval_ofFn_4]
        exact congrFun ha k)
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at hrc
      omega
    exact funext (unpack hpoly)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private def invVander {K : Type} [Field K] (pts : Lane → K)
    (inj : Function.Injective pts) : (Lane → K) ≃ (Lane → K) :=
  (LinearEquiv.ofBijective (vander pts) (vander_bijective inj)).symm.toEquiv

def lastBasis (K : Type) [Field K] : Basis Tail K :=
  ⟨{ toFun := ofFn 64
     map_add' := fun x y => map_add (ofFn 64) x y
     map_smul' := fun c x => map_smul (ofFn 64) c x }⟩

private def liftBasis {J K : Type} [Field K] (low : Basis J K) : Basis (J × Lane) K :=
  ⟨{ toFun := fun c => ∑ j : Lane, X ^ j.val * (low.poly (fun t => c (t, j))).comp (phi K)
     map_add' := fun x y => by
       simp only [Pi.add_apply, ← sum_add_distrib]
       refine sum_congr rfl fun j _ => ?_
       have : (fun t => x (t, j) + y (t, j)) = (fun t => x (t, j)) + (fun t => y (t, j)) := rfl
       rw [this, map_add, add_comp, mul_add]
     map_smul' := fun r x => by
       rw [smul_sum]
       refine sum_congr rfl fun j _ => ?_
       have : (fun t => (r • x) (t, j)) = r • (fun t => x (t, j)) := rfl
       rw [this, map_smul, smul_eq_C_mul, mul_comp, C_comp, mul_left_comm, ← smul_eq_C_mul]
       rfl }⟩

private def lineBasis (K : Type) [Field K] : Basis Mid K := liftBasis (lastBasis K)
def circleBasis (K : Type) [Field K] : Basis Row K := liftBasis (lineBasis K)

private theorem lastBasis_degree (K : Type) [Field K] (c : Tail → K) :
    ((lastBasis K).poly c).natDegree ≤ 63 := ofFn_deg c

private theorem lastBasis_inj (K : Type) [Field K] : Function.Injective (lastBasis K).poly :=
  injective_ofFn 64

private theorem lastBasis_spans (K : Type) [Field K] (P : K[X]) (hP : P.natDegree ≤ 63) :
    ∃ c, (lastBasis K).poly c = P := by
  refine ⟨fun i => P.coeff i.val, ?_⟩
  ext m
  change (ofFn 64 (fun i : Tail => P.coeff i.val)).coeff m = P.coeff m
  by_cases hm : m < 64
  · exact ofFn_coeff_eq_val_of_lt _ hm
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem liftBasis_degree {J K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (low : Basis J K) {d : ℕ} (hd : ∀ c, (low.poly c).natDegree ≤ d) (c : J × Lane → K) :
    ((liftBasis low).poly c).natDegree ≤ 4 * d + 3 := by
  change (∑ j : Lane, X ^ j.val * (low.poly (fun t => c (t, j))).comp (phi K)).natDegree ≤ 4 * d + 3
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have h1 : (X ^ j.val : K[X]).natDegree ≤ 3 := by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ j.isLt
  have h2' : ((low.poly (fun t => c (t, j))).comp (phi K)).natDegree ≤ 4 * d :=
    (natDegree_comp_phi h2 _).trans (Nat.mul_le_mul_left 4 (hd _))
  exact natDegree_mul_le.trans ((Nat.add_le_add h1 h2').trans (by rw [add_comm]))

private theorem liftBasis_inj {J K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (low : Basis J K) {d : ℕ} (hd : ∀ c, (low.poly c).natDegree ≤ d)
    (hinj : Function.Injective low.poly) :
    Function.Injective (liftBasis low).poly := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  change (∑ j : Lane, X ^ j.val * (low.poly (fun t => c (t, j))).comp (phi K)) = 0 at hc
  have hall := base4_unique h2 d (fun j => low.poly (fun t => c (t, j))) (fun j => hd _) hc
  ext ⟨t, j⟩
  have h0 := hall j
  have : (fun t => c (t, j)) = 0 := hinj (h0.trans (map_zero low.poly).symm)
  exact congrFun this t

private theorem liftBasis_spans {J K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (low : Basis J K) {d : ℕ} (hsp : ∀ P : K[X], P.natDegree ≤ d → ∃ c, low.poly c = P)
    (P : K[X]) (hP : P.natDegree ≤ 4 * d + 3) :
    ∃ c, (liftBasis low).poly c = P := by
  obtain ⟨p, hpd, hpe⟩ := base4_spans h2 d P hP
  choose f hf using fun j => hsp (p j) (hpd j)
  refine ⟨fun x => f x.2 x.1, ?_⟩
  change ∑ j : Lane, X ^ j.val * (low.poly (f j)).comp (phi K) = P
  simpa only [hf] using hpe

private theorem liftBasis_localEval {I J K : Type} [Field K]
    (low : Basis J K) (x : I → K) (y : I × Lane → K)
    (hphi : ∀ i k, (phi K).eval (y (i, k)) = x i)
    (hy_inj : ∀ i, Function.Injective (fun k => y (i, k)))
    (c : J × Lane → K) (i : I) (j : Lane) :
    invVander (fun k => y (i, k)) (hy_inj i) (fun k => ((liftBasis low).poly c).eval (y (i, k))) j =
      (low.poly (fun t => c (t, j))).eval (x i) := by
  have heval : (fun k => ((liftBasis low).poly c).eval (y (i, k))) =
      vander (fun k => y (i, k)) (fun t => (low.poly (fun s => c (s, t))).eval (x i)) := by
    ext k
    simp only [liftBasis, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_mul,
      eval_pow, eval_X, eval_comp, hphi i k, vander]
    exact sum_congr rfl fun t _ => mul_comm _ _
  rw [heval]
  exact congrFun ((LinearEquiv.ofBijective (vander (fun k => y (i, k)))
    (vander_bijective (hy_inj i))).symm_apply_apply _) j

private theorem map_lastBasis {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) (c : Tail → K₁) :
    ((lastBasis K₁).poly c).map f = (lastBasis K₂).poly (fun i => f (c i)) := by
  ext m
  rw [coeff_map]
  change f ((ofFn 64 c).coeff m) = (ofFn 64 (fun i => f (c i))).coeff m
  by_cases hm : m < 64
  · rw [ofFn_coeff_eq_val_of_lt _ hm, ofFn_coeff_eq_val_of_lt _ hm]
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), ofFn_coeff_eq_zero_of_ge _ (by omega), map_zero]

private theorem map_liftBasis {J K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂)
    (low₁ : Basis J K₁) (low₂ : Basis J K₂)
    (hmap : ∀ c, (low₁.poly c).map f = low₂.poly (fun i => f (c i))) (c : J × Lane → K₁) :
    ((liftBasis low₁).poly c).map f = (liftBasis low₂).poly (fun i => f (c i)) := by
  simp only [liftBasis, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_comp, map_phi, hmap]

private theorem map_circleBasis {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) (c : Row → K₁) :
    ((circleBasis K₁).poly c).map f = (circleBasis K₂).poly (fun i => f (c i)) :=
  map_liftBasis f (lineBasis K₁) (lineBasis K₂)
    (map_liftBasis f (lastBasis K₁) (lastBasis K₂) (map_lastBasis f)) c

/-! ### Part 3: Concrete `Geometry M F G` satisfying `Codes` -/

private theorem two_ne_zero_F : (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero_M
  apply (algebraMap M F).injective
  rw [map_ofNat, map_zero]
  exact h

private theorem two_ne_zero_G : (2 : G) ≠ 0 := by
  intro h
  apply two_ne_zero_F
  apply (algebraMap F G).injective
  rw [map_ofNat, map_zero]
  exact h

def bHom : M →+* F := algebraMap M F
def eHom : F →+* G := algebraMap F G

def readCoeff (K : Type) [Field K] (P : K[X]) : Row → K :=
  if h : ∃ c, (circleBasis K).poly c = P then h.choose else 0

private def parityMap : G[X] →ₗ[G] G where
  toFun P := P.coeff 1024
  map_add' P Q := coeff_add P Q 1024
  map_smul' c P := by simp

private theorem xG_inj : Function.Injective (fun i => eHom (bHom (tNode i))) :=
  eHom.injective.comp (bHom.injective.comp tNode_inj)

private theorem yG_inj : Function.Injective (fun i => eHom (bHom (yNodeM i))) :=
  eHom.injective.comp (bHom.injective.comp yNodeM_inj)

private theorem zG_inj : Function.Injective (fun i => eHom (bHom (zNodeM i))) :=
  eHom.injective.comp (bHom.injective.comp zNodeM_inj)

private theorem xG_fibre_inj (i : Line₁) :
    Function.Injective (fun k : Lane => eHom (bHom (tNode (i, k)))) :=
  fun _ _ h => (Prod.mk.inj (xG_inj h)).2

private theorem yG_fibre_inj (i : Line₂) :
    Function.Injective (fun k : Lane => eHom (bHom (yNodeM (i, k)))) :=
  fun _ _ h => (Prod.mk.inj (yG_inj h)).2

def probeGeometry : Geometry M F G where
  b := bHom
  e := eHom
  t := tNode
  nodes := ⟨fun i => eHom (bHom (tNode i)), fun i => eHom (bHom (yNodeM i)),
    fun i => eHom (bHom (zNodeM i)), xG_inj, yG_inj, zG_inj⟩
  circle := circleBasis G
  line := lineBasis G
  last := lastBasis G
  inv₀ := fun i => invVander (fun k => eHom (bHom (tNode (i, k)))) (xG_fibre_inj i)
  inv₁ := fun i => invVander (fun k => eHom (bHom (yNodeM (i, k)))) (yG_fibre_inj i)
  read := readCoeff F
  baseRead := readCoeff M
  parity := parityMap

private theorem readCoeff_eq {K : Type} [Field K]
    (hinj : Function.Injective (circleBasis K).poly) (c : Row → K) :
    readCoeff K ((circleBasis K).poly c) = c := by
  unfold readCoeff
  have h : ∃ c', (circleBasis K).poly c' = (circleBasis K).poly c := ⟨c, rfl⟩
  rw [dif_pos h]
  exact hinj h.choose_spec

private theorem readCoeff_of_not_mem {K : Type} [Field K] (P : K[X])
    (h : ¬ ∃ c, (circleBasis K).poly c = P) :
    readCoeff K P = 0 := by
  unfold readCoeff
  exact dif_neg h

theorem probeCodes : Codes probeGeometry := by
  have hline_deg := liftBasis_degree two_ne_zero_G (lastBasis G) (lastBasis_degree G)
  have hline_inj := liftBasis_inj two_ne_zero_G (lastBasis G) (lastBasis_degree G) (lastBasis_inj G)
  have hline_sp := liftBasis_spans two_ne_zero_G (lastBasis G) (lastBasis_spans G)
  have hcirc_deg : ∀ c, ((circleBasis G).poly c).natDegree ≤ 1023 :=
    liftBasis_degree two_ne_zero_G (lineBasis G) hline_deg
  have hphi_tG (i : Line₁) (k : Lane) :
      (phi G).eval (eHom (bHom (tNode (i, k)))) = eHom (bHom (yNodeM i)) := by
    have hcomp : (phi G).eval ((eHom.comp bHom) (tNode (i, k))) =
        (eHom.comp bHom) ((phi M).eval (tNode (i, k))) := by
      rw [← map_phi (eHom.comp bHom), eval_map_apply]
    exact hcomp.trans (congrArg (eHom.comp bHom) (phi_eval_t i k))
  have hphi_yG (i : Line₂) (k : Lane) :
      (phi G).eval (eHom (bHom (yNodeM (i, k)))) = eHom (bHom (zNodeM i)) := by
    have hcomp : (phi G).eval ((eHom.comp bHom) (yNodeM (i, k))) =
        (eHom.comp bHom) ((phi M).eval (yNodeM (i, k))) := by
      rw [← map_phi (eHom.comp bHom), eval_map_apply]
    exact hcomp.trans (congrArg (eHom.comp bHom) (phi_eval_y i k))
  have hline_degF := liftBasis_degree two_ne_zero_F (lastBasis F) (lastBasis_degree F)
  have hline_injF := liftBasis_inj two_ne_zero_F (lastBasis F) (lastBasis_degree F) (lastBasis_inj F)
  have hline_spF := liftBasis_spans two_ne_zero_F (lastBasis F) (lastBasis_spans F)
  have hcirc_degF : ∀ c, ((circleBasis F).poly c).natDegree ≤ 1023 :=
    liftBasis_degree two_ne_zero_F (lineBasis F) hline_degF
  have hcirc_injF : Function.Injective (circleBasis F).poly :=
    liftBasis_inj two_ne_zero_F (lineBasis F) hline_degF hline_injF
  have hcirc_spF : ∀ P : F[X], P.natDegree ≤ 1023 → ∃ c, (circleBasis F).poly c = P :=
    liftBasis_spans two_ne_zero_F (lineBasis F) hline_spF
  have hline_degM := liftBasis_degree two_ne_zero_M (lastBasis M) (lastBasis_degree M)
  have hline_injM := liftBasis_inj two_ne_zero_M (lastBasis M) (lastBasis_degree M) (lastBasis_inj M)
  have hline_spM := liftBasis_spans two_ne_zero_M (lastBasis M) (lastBasis_spans M)
  have hcirc_injM : Function.Injective (circleBasis M).poly :=
    liftBasis_inj two_ne_zero_M (lineBasis M) hline_degM hline_injM
  have hcirc_spM : ∀ P : M[X], P.natDegree ≤ 1023 → ∃ c, (circleBasis M).poly c = P :=
    liftBasis_spans two_ne_zero_M (lineBasis M) hline_spM
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hline_deg, hline_inj, hline_sp, fun c => (hcirc_deg c).trans (by omega), ?_⟩
    intro c i j
    exact liftBasis_localEval (lineBasis G) (fun i => eHom (bHom (yNodeM i)))
      (fun i => eHom (bHom (tNode i))) hphi_tG xG_fibre_inj c i j
  · refine ⟨lastBasis_degree G, lastBasis_inj G, lastBasis_spans G, hline_deg, ?_⟩
    intro c i j
    exact liftBasis_localEval (lastBasis G) (fun i => eHom (bHom (zNodeM i)))
      (fun i => eHom (bHom (yNodeM i))) hphi_yG yG_fibre_inj c i j
  · intro P i
    change readCoeff F (P.map bHom) i = bHom (readCoeff M P i)
    by_cases hdeg : P.natDegree ≤ 1023
    · obtain ⟨c, rfl⟩ := hcirc_spM P hdeg
      rw [map_circleBasis bHom c, readCoeff_eq hcirc_injF, readCoeff_eq hcirc_injM]
    · have hM : ¬ ∃ c, (circleBasis M).poly c = P := by
        rintro ⟨c, rfl⟩
        exact hdeg (liftBasis_degree two_ne_zero_M (lineBasis M) hline_degM c)
      have hF : ¬ ∃ c, (circleBasis F).poly c = P.map bHom := by
        rintro ⟨c, hc⟩
        have h1 : (P.map bHom).natDegree ≤ 1023 := hc ▸ hcirc_degF c
        rw [natDegree_map_eq_of_injective bHom.injective] at h1
        exact hdeg h1
      rw [readCoeff_of_not_mem _ hF, readCoeff_of_not_mem _ hM, Pi.zero_apply, Pi.zero_apply, map_zero]
  · intro c
    change ((circleBasis G).poly c).coeff 1024 = 0
    exact coeff_eq_zero_of_natDegree_lt ((hcirc_deg c).trans_lt (by omega))
  · intro P hdeg hpar
    have hcoeff0 : P.coeff 1024 = 0 := by
      apply eHom.injective
      rw [← coeff_map, map_zero]
      exact hpar
    have h1023 : P.natDegree ≤ 1023 := by
      by_contra hgt
      have heq : P.natDegree = 1024 := by omega
      have hne : P ≠ 0 := fun h => by rw [h, natDegree_zero] at heq; omega
      have hlc : P.coeff 1024 ≠ 0 := heq ▸ leadingCoeff_ne_zero.mpr hne
      exact hlc hcoeff0
    obtain ⟨c, rfl⟩ := hcirc_spF P h1023
    change (circleBasis G).poly (fun i => eHom (readCoeff F ((circleBasis F).poly c) i)) =
      ((circleBasis F).poly c).map eHom
    rw [readCoeff_eq hcirc_injF, map_circleBasis eHom c]
  · have : (4 : G) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 two_ne_zero_G

#print axioms probeCodes
end V2.Referee.Sound
