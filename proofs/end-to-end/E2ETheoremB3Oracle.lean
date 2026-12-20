import E2ECampaignConservation
import AspisRRPageCore
import E2EHKDFKeyIndependence
import RrFinalM2Avg

/-!
# E2ETheoremB3Oracle — Single-Experiment Probability Measure and Exact F1-to-F2 Oracle Bridge (F-3)

Defines `unifiedMass` over `(i ~ Phi, d ~ lawPage i, coins ~ RawCoins)` and proves (with zero new
assumptions and zero error term) that whenever F1's carrier satisfies `S ⊆ D`, any uniform F1
bound `∀ g, campaignMass S g Ev ≤ B` transfers directly to `uploadLawInd P D n rest base program`
on the exact same SHA-256 random oracle `H := d.oracle` used by F2 (`uploadLawInd_campaignMass_le`,
`unifiedMass_f1_le`), while F2 events retain their exact `tableLawExp` mass (`unifiedMass_f2_eq`)
and combine via one union bound (`unifiedMass_union_le`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AspisE2E.TheoremB3

open Classical
open scoped BigOperators
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1
open AspisE2E.CampaignConservation (campaignMass extendWith)
open PTOP.R2L.FixKeys (Seed32 cwsSet uploadOracleLaw uploadRealLaw extendTable)
open ManySpend ManySpend.Multi ManySpend.MultiRpl ManySpend.FiniteLaw ManySpend.PublicSampler
open ManySpend.RrFinalM2 (tableLawExp)
open HonestCall
open AspisRRPage (uploadLawInd drawWithUploadKeys)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Finset.univ Fintype.card
attribute [local irreducible] AspisE2E.HKDFKeyIndep.uniformKeys
  AspisE2E.HKDFKeyIndep.idealKeyProduct AspisE2E.HKDFKeyIndep.pushLaw

/-- Unified probability measure for a single composed F1+F2 experiment:
samples scenario `i ~ Phi`, draw `d ~ lawPage i` (yielding the single SHA-256 random oracle
`H := d.oracle` and honest wallet randomness `d.seed`), and extractor coins `coins ~ RawCoins`. -/
def unifiedMass {I : Type} {Seed : I → Type}
    (Phi : Law I)
    (lawPage : ∀ i : I, Law (Draw Unit Bytes State (Seed i)))
    (E : ∀ i : I, Draw Unit Bytes State (Seed i) → GSConcreteByteDecoderBank.RawCoins → Prop) : ℚ :=
  tableLawExp Phi (fun i =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      (lawPage i).mass (fun d => E i d coins)))

private theorem average_eq_mean {α : Type} [Fintype α] (f : α → ℚ) :
    PTOP.PrivacyGame.average f = mean f := rfl

private theorem mean_le_const {α : Type} [Fintype α] [Nonempty α] (f : α → ℚ) (B : ℚ)
    (h : ∀ x, f x ≤ B) : mean f ≤ B := by
  unfold mean
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  rw [div_le_iff₀ hpos]
  calc
    ∑ x : α, f x ≤ ∑ _x : α, B := Finset.sum_le_sum (fun x _ => h x)
    _ = (Fintype.card α : ℚ) * B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = B * (Fintype.card α : ℚ) := mul_comm _ _

private theorem mean_mono_local {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem mean_add_local {α : Type} [Fintype α] (f g : α → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

private theorem mean_const_local {α : Type} [Fintype α] [Nonempty α] (c : ℚ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  have hne : (Fintype.card α : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ c hne]

private theorem mean_congr_fintype {α : Type} (F1 F2 : Fintype α) (f : α → ℚ) :
    @mean α F1 f = @mean α F2 f := by
  cases Subsingleton.elim F1 F2
  rfl

private theorem mean_comm_local {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    mean (fun a => mean (fun b => f a b)) = mean (fun b => mean (fun a => f a b)) := by
  unfold mean
  simp_rw [← Finset.sum_div, div_div, mul_comm (Fintype.card α : ℚ) (Fintype.card β : ℚ)]
  rw [Finset.sum_comm]

private theorem law_expectation_const {T : Type} (L : Law T) (c : ℚ) :
    expectation L (fun _ => c) = c := by
  have hsum : ∀ ws : List (T × ℚ),
      (ws.map fun p => p.2 * c).sum = (ws.map Prod.snd).sum * c := by
    intro ws
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  unfold expectation listExpect
  rw [hsum L.weights, L.normalized, one_mul]

private theorem law_mass_eq_expectation {T : Type} (L : Law T) (P : T → Prop) :
    L.mass P = expectation L (fun x => indicator (P x)) := by
  have hsum : ∀ ws : List (T × ℚ),
      (ws.map fun p => if P p.1 then p.2 else 0).sum =
      (ws.map fun p => p.2 * indicator (P p.1)).sum := by
    intro ws
    induction ws with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases hP : P p.1 <;> simp [indicator, hP]
  unfold Law.mass expectation listExpect
  exact hsum L.weights

private theorem tableLawExp_le_const_local {T : Type} (law : Law T) (f : T → ℚ) (C : ℚ)
    (h : ∀ x ∈ law.weights.map Prod.fst, f x ≤ C) :
    tableLawExp law f ≤ C := by
  have hsum : ∀ l : List (T × ℚ),
      (∀ p ∈ l, 0 ≤ p.2) →
      (∀ p ∈ l, f p.1 ≤ C) →
      (l.map fun p => p.2 * f p.1).sum ≤ (l.map Prod.snd).sum * C := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons p rest ih =>
      intro hnn hf
      simp only [List.map_cons, List.sum_cons]
      have hp : p.2 * f p.1 ≤ p.2 * C :=
        mul_le_mul_of_nonneg_left (hf p List.mem_cons_self) (hnn p List.mem_cons_self)
      have hrest := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
        (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      linarith
  unfold tableLawExp
  have h1 := hsum law.weights (fun p hp => law.nonnegative p hp)
    (fun p hp => h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
  rw [law.normalized, one_mul] at h1
  exact h1

/-- Decompose a uniform table on `D'` into `(↥S → State) × (↥(D' \ S) → State)` whenever `S ⊆ D'`,
showing that `∀ g, campaignMass S g E ≤ B` implies the exact same bound `B` when averaging over
`↥D' → State` extended by `outside` and `RawCoins`. Zero error term, zero new assumptions. -/
theorem uniform_superset_campaignMass_le
    (S D' : Finset Bytes) (hSub : S ⊆ D') (outside : Bytes → State)
    (E : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop) (B : ℚ)
    (hBound : ∀ g : Bytes → State, campaignMass S g E ≤ B)
    (FT : Fintype (↥D' → State)) :
    @mean (↥D' → State) FT (fun table =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (E (extendTable D' outside table) coins))) ≤ B := by
  cases Subsingleton.elim FT (inferInstance : Fintype (↥D' → State))
  let Rest := D' \ S
  let e : _root_.Equiv (↥D' → State) ((↥S → State) × (↥Rest → State)) :=
    { toFun := fun t =>
        (fun q => t ⟨q.1, hSub q.2⟩, fun q => t ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
      invFun := fun p q =>
        if hq : q.1 ∈ S then p.1 ⟨q.1, hq⟩
        else p.2 ⟨q.1, Finset.mem_sdiff.mpr ⟨q.2, hq⟩⟩
      left_inv := fun t => by
        funext ⟨q, hqD⟩
        by_cases hqS : q ∈ S <;> simp [hqS]
      right_inv := fun ⟨hS, hR⟩ => by
        apply Prod.ext
        · funext ⟨q, hqS⟩
          simp [hqS]
        · funext ⟨q, hqR⟩
          have hnotS : q ∉ S := (Finset.mem_sdiff.mp hqR).2
          simp [hnotS] }
  have hExt : ∀ (hS : ↥S → State) (hR : ↥Rest → State),
      extendTable D' outside (e.symm (hS, hR)) =
      extendWith S hS (extendTable Rest outside hR) := by
    intro hS hR
    funext q
    by_cases hqS : q ∈ S
    · have hqD : q ∈ D' := hSub hqS
      simp [extendTable, extendWith, e, hqS, hqD]
    · by_cases hqD : q ∈ D'
      · have hqR : q ∈ Rest := Finset.mem_sdiff.mpr ⟨hqD, hqS⟩
        simp [extendTable, extendWith, e, hqS, hqD, hqR]
      · have hqR : q ∉ Rest := fun h => hqD (Finset.mem_sdiff.mp h).1
        simp [extendTable, extendWith, hqS, hqD, hqR]
  rw [← average_eq_mean, ← PTOP.PrivacyGame.average_equiv e.symm]
  rw [PTOP.PrivacyGame.average_prod, PTOP.PrivacyGame.average_comm]
  rw [average_eq_mean]
  apply mean_le_const
  intro hR
  rw [average_eq_mean]
  have hEq : mean (fun hS : ↥S → State =>
        mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
          indicator (E (extendTable D' outside (e.symm (hS, hR))) coins))) =
      campaignMass S (extendTable Rest outside hR) E := by
    unfold campaignMass
    refine congrArg mean (funext fun hS => ?_)
    rw [hExt hS hR]
  rw [hEq]
  exact hBound (extendTable Rest outside hR)

private theorem uploadRealLaw_oracle_mass {n : Nat} {Aux : Type}
    (D : Finset Bytes) (outside : Bytes → State)
    (base program : Fin n → State) (auxLaw : Law Aux)
    (P : (Bytes → State) → Prop) :
    (uploadRealLaw D outside base program auxLaw).mass (fun x => P x.1) =
      mean (fun seeds : Fin n → Fin 8 → Seed32 =>
        mean (fun table : ↥(D ∪ cwsSet base program seeds) → State =>
          indicator (P (extendTable (D ∪ cwsSet base program seeds) outside table)))) := by
  rw [law_mass_eq_expectation]
  unfold uploadRealLaw
  rw [expectation_bind, expectation_uniform, average_eq_mean]
  refine congrArg mean (funext fun seeds => ?_)
  rw [expectation_bind]
  have hAux : ∀ H : Bytes → State,
      expectation (push auxLaw fun aux => (H, PTOP.R2L.FixKeys.uploadKeys H base program seeds, aux))
        (fun x => indicator (P x.1)) = indicator (P H) := by
    intro H
    rw [expectation_push]
    exact law_expectation_const auxLaw (indicator (P H))
  simp_rw [hAux]
  unfold uploadOracleLaw
  rw [expectation_push, expectation_uniform, average_eq_mean]

private theorem law_mass_push {α β : Type} (L : Law α) (f : α → β) (P : β → Prop) :
    (push L f).mass P = L.mass (fun x => P (f x)) := by
  rw [law_mass_eq_expectation, law_mass_eq_expectation, expectation_push]

private lemma drawWithUploadKeys_oracle
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → V1Close.PublicProtocol pivot F E_f)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (H : Bytes → State) (K : Fin n → Fin 8 → State)
    (rc : Fin n → PTOP.AspisPrivacyCertificate50P.PC50) :
    (drawWithUploadKeys P D n rest H K rc).oracle = H := rfl

attribute [local irreducible] drawWithUploadKeys

/-- **Exact zero-assumption single-oracle bridge**: for any F1 event `Ev` depending on the SHA-256
oracle `d.oracle` and extractor coins `coins`, if `S ⊆ D` and `∀ g, campaignMass S g Ev ≤ B`, then
averaging `(uploadLawInd P D n rest base program).mass (fun d => Ev d.oracle coins)` over `coins`
is bounded by `B` with ZERO extra error term. -/
theorem uploadLawInd_campaignMass_le
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → V1Close.PublicProtocol pivot F E_f)
    (S D : Finset Bytes) (hSub : S ⊆ D)
    (n : Nat) (rest : MultiCampaign.Rest P)
    (base program : Fin n → State)
    (Ev : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop) (B : ℚ)
    (hBound : ∀ g : Bytes → State, campaignMass S g Ev ≤ B) :
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      (uploadLawInd P D n rest base program).mass (fun d => Ev d.oracle coins)) ≤ B := by
  have hStep : ∀ coins : GSConcreteByteDecoderBank.RawCoins,
      (uploadLawInd P D n rest base program).mass (fun d => Ev d.oracle coins) =
      mean (fun seeds : Fin n → Fin 8 → Seed32 =>
        mean (fun table : ↥(D ∪ cwsSet base program seeds) → State =>
          indicator (Ev (extendTable (D ∪ cwsSet base program seeds) rest.outside table) coins))) := by
    intro coins
    unfold uploadLawInd
    rw [law_mass_push]
    simp_rw [drawWithUploadKeys_oracle]
    exact uploadRealLaw_oracle_mass D rest.outside base program _ (fun H => Ev H coins)
  simp_rw [hStep]
  rw [mean_comm_local]
  apply mean_le_const
  intro seeds
  rw [mean_comm_local]
  exact uniform_superset_campaignMass_le S (D ∪ cwsSet base program seeds)
    (Finset.Subset.trans hSub Finset.subset_union_left) rest.outside Ev B hBound _

private theorem law_mass_mono_local {T : Type} (L : Law T) (P Q : T → Prop)
    (h : ∀ x, P x → Q x) : L.mass P ≤ L.mass Q := by
  have hsum : ∀ ws : List (T × ℚ), (∀ p ∈ ws, 0 ≤ p.2) →
      (ws.map fun p => if P p.1 then p.2 else 0).sum ≤
      (ws.map fun p => if Q p.1 then p.2 else 0).sum := by
    intro ws
    induction ws with
    | nil => intro _; exact le_rfl
    | cons p rest ih =>
      intro hnn
      simp only [List.map_cons, List.sum_cons]
      have hp : (if P p.1 then p.2 else 0) ≤ (if Q p.1 then p.2 else 0) := by
        by_cases hP : P p.1
        · simp [hP, h p.1 hP]
        · by_cases hQ : Q p.1
          · simp [hP, hQ, hnn p List.mem_cons_self]
          · simp [hP, hQ]
      exact add_le_add hp (ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq)))
  exact hsum L.weights (fun p hp => L.nonnegative p hp)

private theorem law_mass_or_le_local {T : Type} (L : Law T) (P Q : T → Prop) :
    L.mass (fun x => P x ∨ Q x) ≤ L.mass P + L.mass Q := by
  rw [law_mass_eq_expectation, law_mass_eq_expectation, law_mass_eq_expectation]
  have hsum : ∀ ws : List (T × ℚ), (∀ p ∈ ws, 0 ≤ p.2) →
      (ws.map fun p => p.2 * indicator (P p.1 ∨ Q p.1)).sum ≤
      (ws.map fun p => p.2 * indicator (P p.1)).sum +
      (ws.map fun p => p.2 * indicator (Q p.1)).sum := by
    intro ws
    induction ws with
    | nil => intro _; simp
    | cons p rest ih =>
      intro hnn
      simp only [List.map_cons, List.sum_cons]
      have hp : p.2 * indicator (P p.1 ∨ Q p.1) ≤
          p.2 * indicator (P p.1) + p.2 * indicator (Q p.1) := by
        by_cases hP : P p.1 <;> by_cases hQ : Q p.1 <;> simp [indicator, hP, hQ, hnn p List.mem_cons_self]
      have hr := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
      calc
        _ ≤ (p.2 * indicator (P p.1) + p.2 * indicator (Q p.1)) +
            ((rest.map fun p => p.2 * indicator (P p.1)).sum +
             (rest.map fun p => p.2 * indicator (Q p.1)).sum) := add_le_add hp hr
        _ = _ := add_add_add_comm _ _ _ _
  exact hsum L.weights (fun p hp => L.nonnegative p hp)

private theorem tableLawExp_mono_local {T : Type} (law : Law T) (f g : T → ℚ)
    (h : ∀ x ∈ law.weights.map Prod.fst, f x ≤ g x) :
    tableLawExp law f ≤ tableLawExp law g := by
  have hsum : ∀ ws : List (T × ℚ), (∀ p ∈ ws, 0 ≤ p.2) → (∀ p ∈ ws, f p.1 ≤ g p.1) →
      (ws.map fun p => p.2 * f p.1).sum ≤ (ws.map fun p => p.2 * g p.1).sum := by
    intro ws
    induction ws with
    | nil => intro _ _; exact le_rfl
    | cons p rest ih =>
      intro hnn hfg
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hfg p List.mem_cons_self) (hnn p List.mem_cons_self))
        (ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
            (fun q hq => hfg q (List.mem_cons_of_mem _ hq)))
  exact hsum law.weights (fun p hp => law.nonnegative p hp)
    (fun p hp => h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))

private theorem tableLawExp_add_local {T : Type} (law : Law T) (f g : T → ℚ) :
    tableLawExp law (fun x => f x + g x) = tableLawExp law f + tableLawExp law g := by
  have hsum : ∀ ws : List (T × ℚ),
      (ws.map fun p => p.2 * (f p.1 + g p.1)).sum =
      (ws.map fun p => p.2 * f p.1).sum + (ws.map fun p => p.2 * g p.1).sum := by
    intro ws
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  exact hsum law.weights

/-- Monotonicity of `unifiedMass`. -/
theorem unifiedMass_mono {I : Type} {Seed : I → Type}
    (Phi : Law I)
    (lawPage : ∀ i : I, Law (Draw Unit Bytes State (Seed i)))
    (P Q : ∀ i : I, Draw Unit Bytes State (Seed i) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (h : ∀ i ∈ Phi.weights.map Prod.fst, ∀ d coins, P i d coins → Q i d coins) :
    unifiedMass Phi lawPage P ≤ unifiedMass Phi lawPage Q := by
  unfold unifiedMass
  refine tableLawExp_mono_local Phi _ _ (fun i hi => ?_)
  exact mean_mono_local fun c => law_mass_mono_local (lawPage i) _ _ (fun d hd => h i hi d c hd)

/-- Union bound on `unifiedMass` over a single sample `(i, d, coins)`. -/
theorem unifiedMass_union_le {I : Type} {Seed : I → Type}
    (Phi : Law I)
    (lawPage : ∀ i : I, Law (Draw Unit Bytes State (Seed i)))
    (P Q : ∀ i : I, Draw Unit Bytes State (Seed i) → GSConcreteByteDecoderBank.RawCoins → Prop) :
    unifiedMass Phi lawPage (fun i d c => P i d c ∨ Q i d c) ≤
      unifiedMass Phi lawPage P + unifiedMass Phi lawPage Q := by
  unfold unifiedMass
  rw [← tableLawExp_add_local]
  refine tableLawExp_mono_local Phi _ _ (fun i _ => ?_)
  rw [← mean_add_local]
  exact mean_mono_local fun c => law_mass_or_le_local (lawPage i) _ _

/-- Any event independent of `RawCoins` has `unifiedMass` equal to `tableLawExp Phi (fun i => (lawPage i).mass (E i))`. -/
theorem unifiedMass_f2_eq {I : Type} {Seed : I → Type}
    (Phi : Law I)
    (lawPage : ∀ i : I, Law (Draw Unit Bytes State (Seed i)))
    (E : ∀ i : I, Draw Unit Bytes State (Seed i) → Prop) :
    unifiedMass Phi lawPage (fun i d _ => E i d) =
      tableLawExp Phi (fun i => (lawPage i).mass (E i)) := by
  unfold unifiedMass
  congr 1
  funext i
  exact mean_const_local _

/-- Lifting any F1 `campaignMass` bound on `S i ⊆ dom` onto `unifiedMass` over `uploadLawInd`. -/
theorem unifiedMass_f1_le {I : Type}
    (Phi : Law I)
    (sched : I → List CompiledPayment)
    (dom : Finset Bytes) (nCalls : Nat)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (base program : I → Fin nCalls → State)
    (S : I → Finset Bytes)
    (Ev : I → (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (B : ℚ)
    (hSub : ∀ i ∈ Phi.weights.map Prod.fst, S i ⊆ dom)
    (hBound : ∀ i ∈ Phi.weights.map Prod.fst, ∀ g : Bytes → State, campaignMass (S i) g (Ev i) ≤ B) :
    unifiedMass Phi
      (fun i => uploadLawInd (MultiTable.protocols (compiledRows (sched i)))
        dom nCalls (rest i) (base i) (program i))
      (fun i d coins => Ev i d.oracle coins) ≤ B := by
  unfold unifiedMass
  exact tableLawExp_le_const_local Phi _ B (fun i hi =>
    uploadLawInd_campaignMass_le (MultiTable.protocols (compiledRows (sched i)))
      (S i) dom (hSub i hi) nCalls (rest i) (base i) (program i) (Ev i) B (hBound i hi))

#print axioms uniform_superset_campaignMass_le
#print axioms uploadLawInd_campaignMass_le
#print axioms unifiedMass_mono
#print axioms unifiedMass_union_le
#print axioms unifiedMass_f2_eq
#print axioms unifiedMass_f1_le

end AspisE2E.TheoremB3
