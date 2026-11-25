import AspisPrivacyCertificate55fP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate55g.lean (sha256 ccb5697e88f5c035): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 8, part g (suffix 55): the wallet's abort on a repeated key, accounted.

The wallet draws eight keys and aborts when two coincide, so the executed key law is the product law
CONDITIONED on pairwise-distinct keys (pass 7: "negligible but unaccounted").  Here:
  * `two_marginal55`, `pair_collision55`: for a product law, two independent coordinates with atoms at
    most `p` coincide with probability at most `p`;
  * `distinct_mass55`: the mass of pairwise-distinct keys among a key set `Kc` is at least
    `1 - |Kc| (|Kc| - 1) p` (union bound over ORDERED pairs: 56 p for eight keys; pass 7 wrote 28 p, the
    unordered count; the proved constant is 56 and the difference is immaterial: 2^-184);
  * `cond_space55`: conditioning the coin law on an event of mass at least `delta` multiplies any mass
    over the weighted Space by at most `1/delta`;
  * `privacy_final55_distinct`: `privacy_final55` for the conditioned law, with the PreAny and Hit terms
    divided by `delta`. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate55gP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55dP
open PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Pi
variable {T : Type} [Fintype T] [DecidableEq T] {B : T → Type} [∀ t, Fintype (B t)]

theorem prod_update55 (ν : ∀ t, B t → ℚ) (j : T) (F : B j → ℚ) (z : ∀ t, B t) :
    ∏ t, (Function.update ν j (fun b => ν j b * F b)) t (z t) = (∏ t, ν t (z t)) * F (z j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun t => (Function.update ν j (fun b => ν j b * F b)) t (z t))
      (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun t => ν t (z t)) (Finset.mem_univ j)]
  have e1 : (Function.update ν j (fun b => ν j b * F b)) j (z j) = ν j (z j) * F (z j) := by simp
  have e2 : ∏ t ∈ Finset.univ.erase j, (Function.update ν j (fun b => ν j b * F b)) t (z t) =
      ∏ t ∈ Finset.univ.erase j, ν t (z t) := by
    apply Finset.prod_congr rfl
    intro t ht
    have : t ≠ j := (Finset.mem_erase.mp ht).1
    simp [Function.update_of_ne this]
  rw [e1, e2]; ring

theorem sum_update55 (ν : ∀ t, B t → ℚ) (j : T) (F : B j → ℚ) (t : T) :
    ∑ b, (Function.update ν j (fun b => ν j b * F b)) t b =
      if t = j then ∑ b, ν j b * F b else ∑ b, ν t b := by
  by_cases h : t = j
  · subst h; simp
  · simp [Function.update_of_ne h, h]

/-- The marginal lemma without a normalisation hypothesis. -/
theorem pi_marginal_gen55 (ν : ∀ t, B t → ℚ) (j : T) (F : B j → ℚ) :
    ∑ z : (∀ t, B t), (∏ t, ν t (z t)) * F (z j) =
      (∏ t ∈ Finset.univ.erase j, ∑ b, ν t b) * ∑ b, ν j b * F b := by
  calc ∑ z : (∀ t, B t), (∏ t, ν t (z t)) * F (z j)
      = ∑ z : (∀ t, B t), ∏ t, (Function.update ν j (fun b => ν j b * F b)) t (z t) := by
        apply Finset.sum_congr rfl; intro z _; rw [prod_update55]
    _ = ∏ t, ∑ b, (Function.update ν j (fun b => ν j b * F b)) t b := sum_pi_prod _
    _ = (∑ b, (Function.update ν j (fun b => ν j b * F b)) j b) *
        ∏ t ∈ Finset.univ.erase j, ∑ b, (Function.update ν j (fun b => ν j b * F b)) t b := by
        rw [Finset.mul_prod_erase Finset.univ
          (fun t => ∑ b, (Function.update ν j (fun b => ν j b * F b)) t b) (Finset.mem_univ j)]
    _ = (∏ t ∈ Finset.univ.erase j, ∑ b, ν t b) * ∑ b, ν j b * F b := by
        rw [sum_update55 ν j F j, if_pos rfl, mul_comm]
        congr 1
        apply Finset.prod_congr rfl
        intro t ht
        rw [sum_update55 ν j F t, if_neg (Finset.mem_erase.mp ht).1]

/-- Two distinct coordinates of a normalised product law are independent. -/
theorem two_marginal55 (ν : ∀ t, B t → ℚ) (hν : ∀ t, ∑ b, ν t b = 1) (i j : T) (hij : i ≠ j)
    (Fi : B i → ℚ) (Fj : B j → ℚ) :
    ∑ z : (∀ t, B t), (∏ t, ν t (z t)) * (Fi (z i) * Fj (z j)) =
      (∑ b, ν i b * Fi b) * ∑ b, ν j b * Fj b := by
  let ν1 : ∀ t, B t → ℚ := Function.update ν i (fun b => ν i b * Fi b)
  have step : ∀ z : (∀ t, B t), (∏ t, ν t (z t)) * (Fi (z i) * Fj (z j)) =
      (∏ t, ν1 t (z t)) * Fj (z j) := by
    intro z
    rw [prod_update55 ν i Fi z]; ring
  rw [Finset.sum_congr rfl (fun z _ => step z), pi_marginal_gen55 ν1 j Fj]
  have hj : ν1 j = ν j := by simp [ν1, Function.update_of_ne hij.symm]
  have hprod : ∏ t ∈ Finset.univ.erase j, ∑ b, ν1 t b = ∑ b, ν i b * Fi b := by
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.mul_prod_erase _ _ hi]
    have h1 : ∑ b, ν1 i b = ∑ b, ν i b * Fi b := by rw [sum_update55 ν i Fi i, if_pos rfl]
    have h2 : ∏ t ∈ (Finset.univ.erase j).erase i, ∑ b, ν1 t b = 1 := by
      apply Finset.prod_eq_one
      intro t ht
      have ht' : t ≠ i := (Finset.mem_erase.mp ht).1
      rw [sum_update55 ν i Fi t, if_neg ht']
      exact hν t
    rw [h1, h2, mul_one]
  rw [hprod, hj]

theorem pair_collision55 {Bt : Type} [Fintype Bt] (ν : T → Bt → ℚ) (hν0 : ∀ t b, 0 ≤ ν t b)
    (hν : ∀ t, ∑ b, ν t b = 1) (i j : T) (hij : i ≠ j) (p : ℚ) (hp : ∀ b, ν j b ≤ p) :
    ∑ z : T → Bt, (∏ t, ν t (z t)) * (if z i = z j then (1 : ℚ) else 0) ≤ p := by
  have e : ∀ z : T → Bt, (if z i = z j then (1 : ℚ) else 0) =
      ∑ a : Bt, ((if z i = a then (1 : ℚ) else 0) * (if z j = a then (1 : ℚ) else 0)) := by
    intro z
    by_cases h : z i = z j
    · rw [if_pos h]
      rw [Finset.sum_eq_single (z i)]
      · simp [h]
      · intro a _ ha; simp [Ne.symm ha]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro a _
      by_cases h1 : z i = a
      · have : z j ≠ a := fun h2 => h (h1.trans h2.symm)
        simp [this]
      · simp [h1]
  have s1 : ∑ z : T → Bt, (∏ t, ν t (z t)) * (if z i = z j then (1 : ℚ) else 0) =
      ∑ a : Bt, ∑ z : T → Bt, (∏ t, ν t (z t)) *
        ((if z i = a then (1 : ℚ) else 0) * (if z j = a then (1 : ℚ) else 0)) := by
    simp only [e, Finset.mul_sum]
    exact Finset.sum_comm
  rw [s1]
  have s2 : ∀ a : Bt, ∑ z : T → Bt, (∏ t, ν t (z t)) *
        ((if z i = a then (1 : ℚ) else 0) * (if z j = a then (1 : ℚ) else 0)) = ν i a * ν j a := by
    intro a
    rw [two_marginal55 (B := fun _ => Bt) (fun t b => ν t b) hν i j hij
      (fun b => if b = a then (1 : ℚ) else 0) (fun b => if b = a then (1 : ℚ) else 0)]
    simp
  simp only [s2]
  calc ∑ a, ν i a * ν j a ≤ ∑ a, ν i a * p :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hp a) (hν0 i a))
    _ = p := by rw [← Finset.sum_mul, hν i, one_mul]

end Pi

section Coins
variable {A B Pi R C Cn : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype Pi] [Fintype C]
  [Fintype Cn]

/-- The keys of `Kc` are pairwise distinct. -/
def Distinct55 (ec : _root_.Equiv C (Cn → B)) (Kc : Finset Cn) (c : C) : Prop :=
  ∀ i ∈ Kc, ∀ j ∈ Kc, i ≠ j → ec c i ≠ ec c j

theorem distinct_mass55 (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (nu : Cn → B → ℚ) (kp : KeysProduct55 ec isKey mu h nu) (Kc : Finset Cn)
    (hKc : ∀ i ∈ Kc, isKey i) :
    1 - ((Kc.card : ℚ) * (Kc.card : ℚ) - (Kc.card : ℚ)) / (2 ^ h : ℚ) ≤
      ∑ c, (if Distinct55 ec Kc c then mu c else 0) := by
  have hnn : ∀ c, 0 ≤ mu c := fun c => by rw [kp.prod c]; exact Finset.prod_nonneg (fun t _ => kp.nonneg t _)
  have pairmass : ∀ i j, i ≠ j → isKey j →
      ∑ c, mu c * (if ec c i = ec c j then (1 : ℚ) else 0) ≤ 1 / (2 ^ h : ℚ) := by
    intro i j hij hj
    have e : ∑ c, mu c * (if ec c i = ec c j then (1 : ℚ) else 0) =
        ∑ z : Cn → B, (∏ t, nu t (z t)) * (if z i = z j then (1 : ℚ) else 0) := by
      refine Fintype.sum_equiv ec _ _ (fun c => ?_)
      rw [kp.prod c]
    rw [e]
    exact pair_collision55 nu kp.nonneg kp.total i j hij _ (kp.keyBound j hj)
  have notD : ∑ c, (if Distinct55 ec Kc c then (0 : ℚ) else mu c) ≤
      ((Kc.card : ℚ) * (Kc.card : ℚ) - (Kc.card : ℚ)) / (2 ^ h : ℚ) := by
    calc ∑ c, (if Distinct55 ec Kc c then (0 : ℚ) else mu c)
        ≤ ∑ c, ∑ q ∈ Kc.offDiag, mu c * (if ec c q.1 = ec c q.2 then (1 : ℚ) else 0) := by
          apply Finset.sum_le_sum; intro c _
          by_cases hD : Distinct55 ec Kc c
          · rw [if_pos hD]
            exact Finset.sum_nonneg (fun q _ => mul_nonneg (hnn c) (by split_ifs <;> norm_num))
          · rw [if_neg hD]
            unfold Distinct55 at hD
            push_neg at hD
            obtain ⟨i, hi, j, hj, hij, heq⟩ := hD
            have mem : (i, j) ∈ Kc.offDiag := Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩
            have nn : ∀ q ∈ Kc.offDiag, 0 ≤ mu c * (if ec c q.1 = ec c q.2 then (1 : ℚ) else 0) :=
              fun q _ => mul_nonneg (hnn c) (by split_ifs <;> norm_num)
            have := Finset.single_le_sum nn mem
            simpa [heq] using this
      _ = ∑ q ∈ Kc.offDiag, ∑ c, mu c * (if ec c q.1 = ec c q.2 then (1 : ℚ) else 0) := Finset.sum_comm
      _ ≤ ∑ _q ∈ Kc.offDiag, 1 / (2 ^ h : ℚ) := by
          apply Finset.sum_le_sum; intro q hq
          obtain ⟨_, hj, hij⟩ := Finset.mem_offDiag.mp hq
          exact pairmass q.1 q.2 hij (hKc q.2 hj)
      _ = ((Kc.card : ℚ) * (Kc.card : ℚ) - (Kc.card : ℚ)) / (2 ^ h : ℚ) := by
          rw [Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul]
          have : ((Kc.card * Kc.card - Kc.card : Nat) : ℚ) = (Kc.card : ℚ) * (Kc.card : ℚ) - (Kc.card : ℚ) := by
            have hle : Kc.card ≤ Kc.card * Kc.card := Nat.le_mul_self _
            push_cast [Nat.cast_sub hle]
            ring
          rw [this]; ring
  have tot := keysProduct_total55 ec isKey mu h nu kp
  have split : ∑ c, (if Distinct55 ec Kc c then mu c else 0) =
      ∑ c, mu c - ∑ c, (if Distinct55 ec Kc c then (0 : ℚ) else mu c) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro c _
    by_cases hD : Distinct55 ec Kc c <;> simp [hD]
  rw [split, tot]
  linarith

/-- The coin law conditioned on `Dc`. -/
def condLaw55 (mu : C → ℚ) (Dc : C → Prop) : C → ℚ :=
  fun c => if Dc c then mu c / (∑ c', if Dc c' then mu c' else 0) else 0

theorem condLaw_nonneg55 (mu : C → ℚ) (hmu0 : ∀ c, 0 ≤ mu c) (Dc : C → Prop) (c : C) :
    0 ≤ condLaw55 mu Dc c := by
  unfold condLaw55
  split_ifs
  · exact div_nonneg (hmu0 c) (Finset.sum_nonneg (fun c' _ => by split_ifs <;> simp [hmu0 c']))
  · exact le_rfl

theorem condLaw_total55 (mu : C → ℚ) (Dc : C → Prop)
    (hpos : 0 < ∑ c', if Dc c' then mu c' else 0) : ∑ c, condLaw55 mu Dc c = 1 := by
  unfold condLaw55
  have : ∀ c, (if Dc c then mu c / (∑ c', if Dc c' then mu c' else 0) else 0) =
      (if Dc c then mu c else 0) / (∑ c', if Dc c' then mu c' else 0) := by
    intro c; split_ifs <;> simp
  simp only [this, ← Finset.sum_div]
  exact div_self (ne_of_gt hpos)

theorem cond_space55 {N : Nat} [Nonempty C] (mu : C → ℚ) (hmu0 : ∀ c, 0 ≤ mu c)
    (Dc : C → Prop) (delta : ℚ) (hdelta : 0 < delta)
    (hD : delta ≤ ∑ c, (if Dc c then mu c else 0)) (E : Space A B C N → Prop) :
    mass (weightK51 (A := A) (B := B) (N := N) (condLaw55 mu Dc)) E ≤
      mass (weightK51 (A := A) (B := B) (N := N) mu) E / delta := by
  unfold mass
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  by_cases hE : E x
  · rw [if_pos hE, if_pos hE]
    obtain ⟨h0, c, u⟩ := x
    simp only [weightK51, productWeight]
    have hu1 : 0 ≤ (uniform : (A → B) → ℚ) h0 := uniform_nonneg51 _
    have hu2 : 0 ≤ (uniform : (Fin N → B) → ℚ) u := uniform_nonneg51 _
    have key : condLaw55 mu Dc c ≤ mu c / delta := by
      unfold condLaw55
      split_ifs
      · exact div_le_div_of_nonneg_left (hmu0 c) hdelta hD
      · exact div_nonneg (hmu0 c) hdelta.le
    calc (uniform : (A → B) → ℚ) h0 * (condLaw55 mu Dc c * (uniform : (Fin N → B) → ℚ) u)
        ≤ (uniform : (A → B) → ℚ) h0 * ((mu c / delta) * (uniform : (Fin N → B) → ℚ) u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key hu2) hu1
      _ = ((uniform : (A → B) → ℚ) h0 * (mu c * (uniform : (Fin N → B) → ℚ) u)) / delta := by ring
  · rw [if_neg hE, if_neg hE]; simp

/-- `privacy_final55` for the EXECUTED key law: the product law conditioned on pairwise-distinct keys.
PreAny and Hit are bounded under the product law (`preE`, `hitE`) and charged `1/delta` for the
conditioning, where `delta <= mu(Distinct)` (`distinct_mass55`: `delta = 1 - 56 * 2^-h` for eight keys). -/
theorem privacy_final55_distinct {Y : Type} [Fintype Y] [Nonempty C] {n Q1 Q2 : Nat}
    (S : Finset A) (p : C → Tree A B Pi n)
    (mark : Pi → A → Prop) (det : Pi → A → Option B) (b1 : ∀ c, B1 S (p c) mark det)
    (d : TwoPhase A B Pi R Q1 Q2)
    (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (ke : KeysEntropy51 ec isKey mu h) (Dc : C → Prop) (delta : ℚ) (hdelta : 0 < delta)
    (hD : delta ≤ ∑ c, (if Dc c then mu c else 0))
    (NK NR : Finset Cn) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (win : A → List B) (winLen : ∀ a, (win a).length ≤ 1)
    (preCover : ∀ x : Space A B C n, ∀ a ∈ (freshRun S p x).reads, ∃ w ∈ win a,
      (∃ i : Fin n, x.2.2 i = w) ∨ (∃ cn ∈ NK, ec x.2.1 cn = w) ∨ (∃ cn ∈ NR, ec x.2.1 cn = w))
    (v : ((A → B) × C) → Y → ℚ) (hv : ∀ pc y, 0 ≤ v pc y)
    (gm : ((A → B) × C) → Y → Pi) (badI : ((A → B) × C) → Y → Prop)
    (collision : ((A → B) × C) → (Fin n → B) → Prop)
    (law : ∀ pc : (A → B) × C, SameLaw (uniform : (Fin n → B) → ℚ)
      (kill30 (fun u => Alias S p (pc.1, pc.2, u) ∨ collision pc u)
        (fun u => (fresh S (p pc.2) (fun _ => none) u (sharedContext S pc.1)).output))
      (v pc) (fun y => if badI pc y then none else some (gm pc y)))
    (P M : Nat) (eps : ℚ) (baseline : ((A → B) × C) → ℚ) (hitE : ℚ)
    (aliasBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ)
      (fun u => Alias S p (pc.1, pc.2, u)) ≤ (P:ℚ)/M)
    (collisionBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ) (collision pc) ≤ Coll30)
    (hitBound : mass (weightK51 (A := A) (B := B) (N := n) mu) (Hit S p det d) ≤ hitE)
    (approxUp : ∀ pc : (A → B) × C, mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧ ¬badI pc y) ≤
      baseline pc + K*eps)
    (approxLo : ∀ pc : (A → B) × C, baseline pc ≤ mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧
      ¬badI pc y) + mass (v pc) (badI pc) + K*eps) :
    |mass (weightK51 (A := A) (B := B) (N := n) (condLaw55 mu Dc)) (fun x => G0 p d x = true) -
        ∑ pc : (A → B) × C, ((uniform : (A → B) → ℚ) pc.1 * condLaw55 mu Dc pc.2) * baseline pc| ≤
      (P:ℚ)/M +
      ((Q1 : ℚ) * ((n : ℚ) + NK.card) / Fintype.card B + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ)) / delta +
      hitE / delta + K*eps + Coll30 := by
  have hpos : 0 < ∑ c', if Dc c' then mu c' else 0 := lt_of_lt_of_le hdelta hD
  have pre0 := preany_reads51 S p d ec isKey mu h ke NK NR hNK hNR win winLen preCover
  refine game_final55 S p mark det b1 d (condLaw55 mu Dc) (condLaw_nonneg55 mu ke.nonneg Dc)
    (condLaw_total55 mu Dc hpos) v hv gm badI collision law P M eps baseline _ _ aliasBound collisionBound
    ((cond_space55 mu ke.nonneg Dc delta hdelta hD (PreAny S p d)).trans
      (div_le_div_of_nonneg_right pre0 hdelta.le))
    ((cond_space55 mu ke.nonneg Dc delta hdelta hD (Hit S p det d)).trans
      (div_le_div_of_nonneg_right hitBound hdelta.le))
    approxUp approxLo

end Coins

end PTOP.AspisPrivacyCertificate55gP

#print axioms PTOP.AspisPrivacyCertificate55gP.pi_marginal_gen55
#print axioms PTOP.AspisPrivacyCertificate55gP.two_marginal55
#print axioms PTOP.AspisPrivacyCertificate55gP.pair_collision55
#print axioms PTOP.AspisPrivacyCertificate55gP.distinct_mass55
#print axioms PTOP.AspisPrivacyCertificate55gP.cond_space55
#print axioms PTOP.AspisPrivacyCertificate55gP.privacy_final55_distinct
