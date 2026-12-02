import AdaptiveWeightedChain
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62.AdaptiveWeighted
open PrivacyGame PrivacyGame.Chain PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate48P
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {A B Pi R C Cn Stmt : Type} [Fintype A] [Fintype B] [Nonempty B]
  [Fintype Pi] [Fintype C] [Nonempty C] [Fintype Cn]
theorem preany_cellsA {N Q1 : Nat} (E : Space A B C N → Prop) (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop)
    (mu : C → ℚ) (h : Nat) (ke : KeysEntropy51 ec isKey mu h)
    (NK NR : Finset Cn) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (tgt : (A → B) → Fin Q1 → B)
    (cover : ∀ x : Space A B C N, E x →
      ∃ q : Fin Q1, (∃ i : Fin N, x.2.2 i = tgt x.1 q) ∨
        (∃ cn ∈ NK, ec x.2.1 cn = tgt x.1 q) ∨ (∃ cn ∈ NR, ec x.2.1 cn = tgt x.1 q)) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (E) ≤
      (Q1 : ℚ) * ((N : ℚ) + NK.card) / Fintype.card B + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ) := by
  let cell : Fin Q1 × (Fin N ⊕ (↥NK ⊕ ↥NR)) → Space A B C N → Prop := fun z x =>
    match z.2 with
    | .inl i => x.2.2 i = tgt x.1 z.1
    | .inr (.inl cn) => ec x.2.1 cn.1 = tgt x.1 z.1
    | .inr (.inr cn) => ec x.2.1 cn.1 = tgt x.1 z.1
  have hc : ∀ x, E x → ∃ z, cell z x := by
    intro x hx
    obtain ⟨q, hq⟩ := cover x hx
    rcases hq with hq | ⟨cn, hcn, hq⟩ | ⟨cn, hcn, hq⟩
    · obtain ⟨i, hi⟩ := hq
      exact ⟨(q, .inl i), hi⟩
    · exact ⟨(q, .inr (.inl ⟨cn, hcn⟩)), hq⟩
    · exact ⟨(q, .inr (.inr ⟨cn, hcn⟩)), hq⟩
  let bnd : Fin Q1 × (Fin N ⊕ (↥NK ⊕ ↥NR)) → ℚ := fun z =>
    match z.2 with
    | .inl _ => 1 / Fintype.card B
    | .inr (.inl _) => 1 / Fintype.card B
    | .inr (.inr _) => 1 / (2 ^ h : ℚ)
  have cellMass : ∀ z, mass (weightK51 (A := A) (B := B) (N := N) mu) (cell z) ≤ bnd z := by
    rintro ⟨q, j | cn | cn⟩
    · simp only [cell, bnd]
      exact (cellTape51 mu ke.total j (fun h' => tgt h' q)).le
    · simp only [cell, bnd]
      exact cellCoin51 ec mu ke.nonneg cn.1 _ (ke.coinUniform cn.1 (hNK cn.1 cn.2)) (fun h' => tgt h' q)
    · simp only [cell, bnd]
      exact cellCoin51 ec mu ke.nonneg cn.1 _ (ke.keyBound cn.1 (hNR cn.1 cn.2)) (fun h' => tgt h' q)
  have wnn : ∀ x : Space A B C N, 0 ≤ weightK51 (A := A) (B := B) (N := N) mu x := by
    rintro ⟨hh, c, u⟩
    simp only [weightK51, productWeight]
    exact mul_nonneg (uniform_nonneg51 _) (mul_nonneg (ke.nonneg c) (uniform_nonneg51 _))
  calc mass (weightK51 (A := A) (B := B) (N := N) mu) (E)
      ≤ mass (weightK51 (A := A) (B := B) (N := N) mu) (fun x => ∃ z, cell z x) :=
        mass_mono _ wnn hc
    _ ≤ ∑ z, mass (weightK51 (A := A) (B := B) (N := N) mu) (cell z) := mass_exists_le _ wnn cell
    _ ≤ ∑ z, bnd z := Finset.sum_le_sum (fun z _ => cellMass z)
    _ = (Q1 : ℚ) * ((N : ℚ) + NK.card) / Fintype.card B + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ) := by
      simp only [bnd, Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
      ring

theorem preany_readsA {N Q1 Q2 : Nat} (S : Stmt → Finset A) (p : Stmt → C → Tree A B Pi N)
    (sel : R → Stmt)
    (d : TwoPhase A B Pi R Q1 Q2) (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop)
    (mu : C → ℚ) (h : Nat) (ke : KeysEntropy51 ec isKey mu h)
    (NK NR : Finset Cn) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (win : Stmt → A → List B) (winLen : ∀ s a, (win s a).length ≤ 1)
    (cover : ∀ x : Space A B C N, ∀ a ∈ (freshRun (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) x).reads, ∃ w ∈ win (stmtOf sel d x.1) a,
      (∃ i : Fin N, x.2.2 i = w) ∨ (∃ cn ∈ NK, ec x.2.1 cn = w) ∨ (∃ cn ∈ NR, ec x.2.1 cn = w)) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (PreAnyA S sel p d) ≤
      (Q1 : ℚ) * ((N : ℚ) + NK.card) / Fintype.card B + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ) := by
  let T : (A → B) → List B := fun h' => (firstSet d.before h').toList.flatMap (win (stmtOf sel d h'))
  have Tlen : ∀ h', (T h').length ≤ Q1 := by
    intro h'
    have h1 : (T h').length ≤ (firstSet d.before h').toList.length * 1 :=
      flatMap_le_length48 (firstSet d.before h').toList (win (stmtOf sel d h')) 1 (winLen _)
    rw [Finset.length_toList] at h1
    have h2 := firstSet_card d.before h'
    omega
  let tgt : (A → B) → Fin Q1 → B := fun h' q => (T h').getD q.val (Classical.arbitrary B)
  apply preany_cellsA (PreAnyA S sel p d) ec isKey mu h ke NK NR hNK hNR tgt
  rintro x ⟨a, ha, hq⟩
  obtain ⟨w, hw, hc⟩ := cover x a ha
  have hmem : w ∈ T x.1 := by
    simp only [T, List.mem_flatMap, Finset.mem_toList]
    exact ⟨a, hq, hw⟩
  obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hmem
  have kq : k < Q1 := lt_of_lt_of_le hk (Tlen x.1)
  refine ⟨⟨k, kq⟩, ?_⟩
  have e : tgt x.1 ⟨k, kq⟩ = w := by
    simp only [tgt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkw]
  rw [e]
  exact hc


#print axioms preany_cellsA
#print axioms preany_readsA
end PTOP.AspisPrivacyCertificate62.AdaptiveWeighted
