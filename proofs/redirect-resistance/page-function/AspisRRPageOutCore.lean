import Fix32ObjCoreVerify
import WrapDCore
import Fix31LiveStore
import Fix32LivePerCall
import Fix32RowDerivations
import Fix31BoundArith
import AspisRRPageFinal

/-!
# AspisRRPageOutCore — Generic Post-Retry & Live-Store Utilities (WrapD / ProverAspis-only)

`WrapAspis`-free foundation for the `AspisRRPageOut` / `AspisRRPageOut2` / `AspisRRPageOut3` chain:
1. `i2_tryReserveContents_of_c`: definitional bridge from the owner-adopted row
   `PTOP.R2L.C.StdVecTryReserveExactContents` (row A7-2) to `PTOP.R2L.I2.StdVecTryReserveExactContents`.
2. `bytesToU8List`, `bytesToSlice`, `bytesToU8List_vecToBytes`, `bytesToSlice_vecToBytes`:
   conversion between model `Bytes` and `Slice Std.U8`.
3. `ownCampBounded_mono_work`, `inlineProgFuel`, `inlineProgFuel_bounded`, `pageOutBudget`:
   generic campaign work-monotonicity and program-inlining helpers.
4. `AllBatchNonZeroTape0`, `not_allBatchNonZeroTape0_uploadIdealLaw_le` (`≤ 24 * n / 2^256`),
   `logsMatch_cons_read_right`, `fnGame_inlineProgFuel_logsMatch_right`:
   slot-0 non-zero conditioning and generic `LogsMatch` preservation under `inlineProgFuel`.
5. `realNtotPageOut`, `realNtot_pageOutBudget`, `KpolePageOut`, `KpolePageOut_eq`,
   `pageKeyHopBoundPageOut`, `pageKeyHopBoundPageOut_eq`, `pageNonZeroExtra`, `budget001`:
   read accounting at `28,424,742 = 28,423,216 + 1,526` oracle reads per call.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut

open Classical
open scoped BigOperators
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Prelude PVSim.Causal
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign
open HonestCall HonestCall.Rev2
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRREmit AspisRRPage AspisRRRustMass
open PTOP.PrivacyGame
open AspisRefine.Stage2 (EntryContext)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

/-! ## 1. Adopted Reserve Row Bridge -/

/-- Definitional bridge from the owner-adopted `PTOP.R2L.C.StdVecTryReserveExactContents`
(row A7-2) to `I2.StdVecTryReserveExactContents`. -/
theorem i2_tryReserveContents_of_c (h : PTOP.R2L.C.StdVecTryReserveExactContents) :
    I2.StdVecTryReserveExactContents := h

/-! ## 2. `Bytes` ↔ `Slice Std.U8` Helpers -/

/-- Convert model `Bytes` (`List (Fin 256)`) to `List Std.U8`. -/
def bytesToU8List (bs : Bytes) : List Std.U8 :=
  bs.map (fun b => U8.ofNatCore b.val b.isLt)

/-- Reconstruct an optional `Slice U8` from model `Bytes`. -/
def bytesToSlice (bs : Bytes) : Option (Slice Std.U8) :=
  if h : (bytesToU8List bs).length ≤ Usize.max then
    some (Slice.from (bytesToU8List bs) h)
  else
    none

private theorem u8_ofNatCore_sourceByte (b : Std.U8) :
    U8.ofNatCore (Asm.sourceByte b).val (Asm.sourceByte b).isLt = b := by
  have hb : b.val < 256 := b.hBounds
  have hmod : b.val % 256 = b.val := Nat.mod_eq_of_lt hb
  apply UScalar.eq_of_val_eq
  change b.val % 256 = b.val
  exact hmod

theorem bytesToU8List_vecToBytes (v : alloc.vec.Vec Std.U8) :
    bytesToU8List (vecToBytes v) = v.val := by
  unfold bytesToU8List vecToBytes
  rw [List.map_map]
  have hfn : (fun x : Std.U8 => U8.ofNatCore (Asm.sourceByte x).val (Asm.sourceByte x).isLt) = id := by
    funext x; exact u8_ofNatCore_sourceByte x
  change List.map (fun x : Std.U8 => U8.ofNatCore (Asm.sourceByte x).val (Asm.sourceByte x).isLt) v.val = v.val
  rw [hfn, List.map_id]

theorem bytesToSlice_vecToBytes (v : alloc.vec.Vec Std.U8) :
    bytesToSlice (vecToBytes v) = some (alloc.vec.Vec.deref v) := by
  unfold bytesToSlice
  have hval : bytesToU8List (vecToBytes v) = v.val := bytesToU8List_vecToBytes v
  have hlen : (bytesToU8List (vecToBytes v)).length ≤ Usize.max := by
    rw [hval]; exact v.property
  rw [dif_pos hlen]
  congr 1
  simp only [alloc.vec.Vec.deref, hval]

/-! ## 3. Generic Campaign Work Monotonicity & Program Inlining -/

/-- Monotonicity of `OwnCampBounded` in the work budget `q`. -/
theorem ownCampBounded_mono_work {Public W Request Publication Sub Q A Ctx : Type}
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication))
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx) :
    ∀ {q1 q2 k n : Nat},
      q1 ≤ q2 → OwnCampBounded own q1 k n C → OwnCampBounded own q2 k n C := by
  induction C with
  | stop _ => intros; trivial
  | ask _ next ih =>
    intro q1 q2 k n hle h
    cases q1 with
    | zero => exact False.elim h
    | succ q1' =>
      cases q2 with
      | zero => omega
      | succ q2' => exact fun a => ih a (by omega) (h a)
  | call _ _ next ih =>
    intro q1 q2 k n hle h
    cases n with
    | zero => exact False.elim h
    | succ n' => exact fun y => ih y hle (h y)
  | prove _ _ next ih =>
    intro q1 q2 k n hle ⟨qa, qb, hsum, hprog, hnext⟩
    exact ⟨qa, qb, le_trans hsum hle, hprog, hnext⟩
  | submit _ next ih =>
    intro q1 q2 k n hle h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨qa, qb, hsum, hprog, hnext⟩
      exact ⟨qa, qb, le_trans hsum hle, hprog, hnext⟩
  | advance _ next ih =>
    intro q1 q2 k n hle h
    exact ih hle h

/-- Inline a `HonestCall.Program Q A R` into an `OwnCampaign` as at most `fuel` `.ask` steps,
falling back to `fallbackVal` if `fuel` is exhausted on an unreachable syntactic branch. -/
def inlineProgFuel {Public W Request Publication Sub Q A Ctx R : Type}
    (fallbackVal : R) :
    Nat → HonestCall.Program Q A R →
    (R → OwnCampaign Public W Request Publication Sub Q A Ctx) →
    OwnCampaign Public W Request Publication Sub Q A Ctx
  | _, .done r, cont => cont r
  | 0, .ask _ _, cont => cont fallbackVal
  | fuel + 1, .ask q next, cont =>
      .ask q (fun a => inlineProgFuel fallbackVal fuel (next a) cont)

theorem inlineProgFuel_bounded {Public W Request Publication Sub Q A Ctx R : Type}
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication))
    (fallbackVal : R) :
    ∀ (fuel : Nat) (prog : HonestCall.Program Q A R)
      (cont : R → OwnCampaign Public W Request Publication Sub Q A Ctx)
      (q k n : Nat),
      (∀ r, OwnCampBounded own q k n (cont r)) →
      OwnCampBounded own (q + fuel) k n (inlineProgFuel fallbackVal fuel prog cont)
  | fuel, .done r, cont, q, k, n, hcont => by
      cases fuel <;> exact ownCampBounded_mono_work own (cont r) (Nat.le_add_right q _) (hcont r)
  | 0, .ask _ _, cont, q, k, n, hcont => hcont fallbackVal
  | fuel + 1, .ask _ next, cont, q, k, n, hcont =>
      fun a => inlineProgFuel_bounded own fallbackVal fuel (next a) cont q k n hcont

/-- Budget raised by `pubFinishQueriesCore = 1,526` requester oracle reads per honest call. -/
def pageOutBudget (b : HonestCall.Budget) : HonestCall.Budget where
  work := b.work + pubFinishQueriesCore * b.calls
  submissions := b.submissions
  calls := b.calls
  total := (b.work + pubFinishQueriesCore * b.calls) + b.submissions + b.calls
  total_eq := rfl

/-! ## 4. `AllBatchNonZeroTape0` and Ideal-Law Bound (`≤ 24 * n / 2^256`) -/

/-- All `n` calls have nonzero upload nonces `K i k` and nonzero draw-slot-0 private tape
coins in `rc i`. -/
def AllBatchNonZeroTape0 {n : Nat} (K : Fin n → Fin 8 → State) (rc : Fin n → PC50) : Prop :=
  ∀ i : Fin n, BatchNonZeroTape0 (setNonces (rc i) (K i))

private theorem card_state_eq_pow256 : (Fintype.card State : ℚ) = (2 : ℚ) ^ 256 := by
  have h : Fintype.card State = 256 ^ 32 := by
    change Fintype.card (Fin 32 → Fin 256) = 256 ^ 32
    simp [Fintype.card_fun, Fintype.card_fin]
  rw [h]; norm_num

private theorem average_indicator_coord_eq_local {ι β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype β] [Nonempty β] (p : ι) (b : β) :
    average (fun f : ι → β => PTOP.T1AssemblyPivot.indicator (f p = b)) =
      (1 : ℚ) / (Fintype.card β : ℚ) := by
  unfold average
  have hsum :
      (∑ f : ι → β, PTOP.T1AssemblyPivot.indicator (f p = b)) =
      ((Finset.univ.filter (fun f : ι → β => f p = b)).card : ℚ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold PTOP.T1AssemblyPivot.indicator
    split_ifs <;> rfl
  rw [hsum]
  let rest := {q : ι // q ≠ p}
  let e : _root_.Equiv (rest → β) {f : ι → β // f p = b} :=
    { toFun := fun g => ⟨fun q => if h : q = p then b else g ⟨q, h⟩, by simp⟩
      invFun := fun f r => f.1 r.1
      left_inv := fun g => by funext r; simp [r.2]
      right_inv := fun f => by
        apply Subtype.ext; funext q
        by_cases h : q = p
        · subst h; simp [f.2]
        · simp [h] }
  have hcard : (Finset.univ.filter (fun f : ι → β => f p = b)).card = Fintype.card (rest → β) := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr e).symm
  have htot : Fintype.card (ι → β) = Fintype.card β * Fintype.card (rest → β) := by
    let e2 : _root_.Equiv (ι → β) (β × (rest → β)) :=
      { toFun := fun f => (f p, fun r => f r.1)
        invFun := fun ⟨v, g⟩ q => if h : q = p then v else g ⟨q, h⟩
        left_inv := fun f => by funext q; by_cases h : q = p <;> simp [h]
        right_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun r => by simp [r.2]) }
    rw [Fintype.card_congr e2, Fintype.card_prod]
  rw [hcard, htot]
  have hpos1 : (Fintype.card β : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpos2 : (Fintype.card (rest → β) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp

private theorem average_indicator_exists_le_local {α ι : Type} [Fintype α] [Nonempty α]
    (S : Finset ι) (P : ι → α → Prop) :
    average (fun x : α => PTOP.T1AssemblyPivot.indicator (∃ i ∈ S, P i x)) ≤
      ∑ i ∈ S, average (fun x : α => PTOP.T1AssemblyPivot.indicator (P i x)) := by
  unfold average
  rw [← Finset.sum_div, Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun x _ => ?_
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases h : ∃ i ∈ S, P i x
  · rcases h with ⟨i0, hi0, hP0⟩
    rw [if_pos ⟨i0, hi0, hP0⟩]
    have hle : (if P i0 x then (1 : ℚ) else 0) ≤
        ∑ i ∈ S, if P i x then (1 : ℚ) else 0 :=
      Finset.single_le_sum (f := fun i => if P i x then (1 : ℚ) else 0)
        (fun i _ => by split_ifs <;> norm_num) hi0
    simpa [hP0] using hle
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun i _ => by show (0 : ℚ) ≤ if P i x then 1 else 0; split_ifs <;> norm_num)

private theorem poly_prod_uniform_local {Cn B : Type} [Fintype Cn] [DecidableEq Cn] [Fintype B]
    [Nonempty B] (x : Cn → B) :
    (∏ _c : Cn, (1 : ℚ) / (Fintype.card B : ℚ)) = (1 : ℚ) / (Fintype.card (Cn → B) : ℚ) := by
  rw [Finset.prod_const, Finset.card_univ, one_div_pow, Fintype.card_fun]
  push_cast; rfl

private theorem wallet_expectation_eq_average_local (f : PC50 → ℚ) :
    expectation (PublicCampaign.walletLaw walletMu walletNu wallet_product) f = average f := by
  have hmu : ∀ pc : PC50, walletMu pc = PTOP.PrivacyGame.uniform pc := fun pc => by
    unfold walletMu walletNu PTOP.PrivacyGame.uniform
    exact poly_prod_uniform_local pc
  unfold PublicCampaign.walletLaw ofWeights expectation listExpect
  simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
  have hsum : (∑ pc : PC50, walletMu pc * f pc) =
      ∑ pc : PC50, PTOP.PrivacyGame.uniform pc * f pc :=
    Finset.sum_congr rfl (fun pc _ => by rw [hmu pc])
  rw [hsum]
  unfold PTOP.PrivacyGame.uniform PTOP.PrivacyGame.average
  rw [← Finset.mul_sum, one_div, div_eq_inv_mul]

private theorem exp_mono_local {α : Type} (L : HonestCall.Law α) {f g : α → ℚ}
    (h : ∀ x, f x ≤ g x) : expectation L f ≤ expectation L g :=
  expectation_mono L f g h

private theorem tapeLaw_exists_le_local {S : Type} (draw : HonestCall.Law S) (bad : S → Prop) :
    ∀ n : Nat,
      (tapeLaw draw n).mass (fun f : Fin n → S => ∃ i : Fin n, bad (f i)) ≤
        (n : ℚ) * draw.mass bad
  | 0 => by
    rw [mass_expectation, tapeLaw, expectation_point]
    simp only [IsEmpty.exists_iff, Nat.cast_zero, zero_mul]
    unfold PTOP.T1AssemblyPivot.indicator
    simp
  | n + 1 => by
    rw [mass_expectation, tapeLaw, expectation_bind]
    have hsplit : ∀ (hd : S) (tl : Fin n → S),
        PTOP.T1AssemblyPivot.indicator (∃ i : Fin (n + 1), bad (@Fin.cons n (fun _ => S) hd tl i)) ≤
        PTOP.T1AssemblyPivot.indicator (bad hd) +
          PTOP.T1AssemblyPivot.indicator (∃ j : Fin n, bad (tl j)) := by
      intro hd tl
      by_cases h1 : bad hd
      · by_cases h2 : ∃ j : Fin n, bad (tl j)
        · simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, ↓reduceIte]; split_ifs <;> norm_num
      · by_cases h2 : ∃ j : Fin n, bad (tl j)
        · simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, ↓reduceIte]; split_ifs <;> norm_num
        · have hnot : ¬ ∃ i : Fin (n + 1), bad (@Fin.cons n (fun _ => S) hd tl i) := by
            rintro ⟨i, hi⟩
            exact Fin.cases (fun h0 => h1 h0) (fun j hj => h2 ⟨j, hj⟩) i hi
          simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, hnot, ↓reduceIte]; norm_num
    have hstep : ∀ hd : S,
        expectation (ManySpend.FiniteLaw.push (tapeLaw draw n) (fun tl => @Fin.cons n (fun _ => S) hd tl))
          (fun f => PTOP.T1AssemblyPivot.indicator (∃ i : Fin (n + 1), bad (f i))) ≤
        PTOP.T1AssemblyPivot.indicator (bad hd) +
          (tapeLaw draw n).mass (fun tl => ∃ j : Fin n, bad (tl j)) := by
      intro hd
      rw [expectation_push]
      refine (exp_mono_local (tapeLaw draw n) (hsplit hd)).trans ?_
      rw [expectation_add, expectation_const, ← mass_expectation]
    calc expectation draw _
        ≤ expectation draw (fun hd => PTOP.T1AssemblyPivot.indicator (bad hd) +
            (tapeLaw draw n).mass (fun tl => ∃ j : Fin n, bad (tl j))) :=
          exp_mono_local draw hstep
      _ = draw.mass bad + (tapeLaw draw n).mass (fun tl => ∃ j : Fin n, bad (tl j)) := by
          rw [expectation_add, ← mass_expectation, expectation_const]
      _ ≤ draw.mass bad + (n : ℚ) * draw.mass bad := by
          linarith [tapeLaw_exists_le_local draw bad n]
      _ = ((n + 1 : Nat) : ℚ) * draw.mass bad := by push_cast; ring

/-- Under `FixKeys.uploadIdealLaw` with `tapeLaw wallet n`, the probability that
`AllBatchNonZeroTape0 K rc` fails is at most `24 * n / 2^256`. -/
theorem not_allBatchNonZeroTape0_uploadIdealLaw_le {n : Nat}
    (D : Finset Bytes) (outside : Bytes → State) :
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    (FixKeys.uploadIdealLaw (n := n) D outside (tapeLaw wallet n)).mass
      (fun x => ¬ AllBatchNonZeroTape0 x.2.1 x.2.2) ≤
      24 * (n : ℚ) / (2 : ℚ) ^ 256 := by
  intro wallet
  let badK : (Fin n → Fin 8 → State) → Prop :=
    fun K => ∃ (i : Fin n) (k : Fin 8), K i k = zeroState
  let badOnePC : PC50 → Prop :=
    fun pc => ∃ k : Fin 8, ((coinsOf50 pc k).2 0).1 = zeroState ∨ ((coinsOf50 pc k).2 0).2 = zeroState
  let badRC : (Fin n → PC50) → Prop :=
    fun rc => ∃ i : Fin n, badOnePC (rc i)
  have hcov : ∀ (K : Fin n → Fin 8 → State) (rc : Fin n → PC50),
      ¬ AllBatchNonZeroTape0 K rc → badK K ∨ badRC rc := by
    intro K rc hnot
    by_contra hneither
    apply hnot
    intro i k
    have hK : K i k ≠ zeroState := fun h => hneither (Or.inl ⟨i, k, h⟩)
    have hR1 : ((coinsOf50 (rc i) k).2 0).1 ≠ zeroState := fun h => hneither (Or.inr ⟨i, k, Or.inl h⟩)
    have hR2 : ((coinsOf50 (rc i) k).2 0).2 ≠ zeroState := fun h => hneither (Or.inr ⟨i, k, Or.inr h⟩)
    have hpub : (publicCoins (setNonces (rc i) (K i)) k.val).1 = K i k := by
      simp [publicCoins, coinsOf50, Nat.mod_eq_of_lt k.isLt, setNonces]
    have hc1 : ((coinsOf50 (setNonces (rc i) (K i)) k).2 0).1 = ((coinsOf50 (rc i) k).2 0).1 := by
      simp [coinsOf50, setNonces]
    have hc2 : ((coinsOf50 (setNonces (rc i) (K i)) k).2 0).2 = ((coinsOf50 (rc i) k).2 0).2 := by
      simp [coinsOf50, setNonces]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpub, nonzero_iff_ne_zeroState]; exact hK
    · rw [hc1, nonzero_iff_ne_zeroState]; exact hR1
    · rw [hc2, nonzero_iff_ne_zeroState]; exact hR2
  have hK_le : average (fun K : Fin n → Fin 8 → State => PTOP.T1AssemblyPivot.indicator (badK K)) ≤
      8 * (n : ℚ) / (2 : ℚ) ^ 256 := by
    let e : _root_.Equiv ((Fin n × Fin 8) → State) (Fin n → Fin 8 → State) :=
      Equiv.curry (Fin n) (Fin 8) State
    rw [← PTOP.PrivacyGame.average_equiv e]
    have h1 : average (fun f : (Fin n × Fin 8) → State => PTOP.T1AssemblyPivot.indicator (badK (e f))) ≤
        average (fun f : (Fin n × Fin 8) → State =>
          PTOP.T1AssemblyPivot.indicator (∃ p ∈ (Finset.univ : Finset (Fin n × Fin 8)), f p = zeroState)) := by
      unfold average
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine Finset.sum_le_sum fun f _ => ?_
      unfold PTOP.T1AssemblyPivot.indicator
      by_cases h : badK (e f)
      · rcases h with ⟨i, k, hik⟩
        rw [if_pos ⟨i, k, hik⟩, if_pos ⟨(i, k), Finset.mem_univ _, hik⟩]
      · rw [if_neg h]; split_ifs <;> norm_num
    have h2 := average_indicator_exists_le_local (Finset.univ : Finset (Fin n × Fin 8))
      (fun p (f : (Fin n × Fin 8) → State) => f p = zeroState)
    have h3 : (∑ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
        average (fun f : (Fin n × Fin 8) → State => PTOP.T1AssemblyPivot.indicator (f p = zeroState))) =
        8 * (n : ℚ) / (2 : ℚ) ^ 256 := by
      have hterm : ∀ p : Fin n × Fin 8,
          average (fun f : (Fin n × Fin 8) → State => PTOP.T1AssemblyPivot.indicator (f p = zeroState)) =
            (1 : ℚ) / (2 : ℚ) ^ 256 := fun p => by
        rw [average_indicator_coord_eq_local p zeroState, card_state_eq_pow256]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      simp only [nsmul_eq_mul]; push_cast; ring
    linarith
  have hOnePC_le : wallet.mass badOnePC ≤ 16 / (2 : ℚ) ^ 256 := by
    rw [mass_expectation, wallet_expectation_eq_average_local]
    let S1 : Finset (Fin 8) := Finset.univ
    have h1 : average (fun pc : PC50 => PTOP.T1AssemblyPivot.indicator (badOnePC pc)) ≤
        average (fun pc : PC50 =>
          PTOP.T1AssemblyPivot.indicator (∃ k ∈ S1, ((coinsOf50 pc k).2 0).1 = zeroState)) +
        average (fun pc : PC50 =>
          PTOP.T1AssemblyPivot.indicator (∃ k ∈ S1, ((coinsOf50 pc k).2 0).2 = zeroState)) := by
      unfold average
      rw [← add_div, ← Finset.sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine Finset.sum_le_sum fun pc _ => ?_
      by_cases h1 : ∃ k ∈ S1, ((coinsOf50 pc k).2 0).1 = zeroState
      · by_cases h2 : ∃ k ∈ S1, ((coinsOf50 pc k).2 0).2 = zeroState
        · simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, ↓reduceIte]; split_ifs <;> norm_num
      · by_cases h2 : ∃ k ∈ S1, ((coinsOf50 pc k).2 0).2 = zeroState
        · simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, ↓reduceIte]; split_ifs <;> norm_num
        · have hnot : ¬ badOnePC pc := by
            rintro ⟨k, hk | hk⟩
            · exact h1 ⟨k, Finset.mem_univ _, hk⟩
            · exact h2 ⟨k, Finset.mem_univ _, hk⟩
          simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, hnot, ↓reduceIte]; norm_num
    have h2a := average_indicator_exists_le_local S1 (fun k (pc : PC50) => ((coinsOf50 pc k).2 0).1 = zeroState)
    have h2b := average_indicator_exists_le_local S1 (fun k (pc : PC50) => ((coinsOf50 pc k).2 0).2 = zeroState)
    have hta : ∀ k : Fin 8,
        average (fun pc : PC50 => PTOP.T1AssemblyPivot.indicator (((coinsOf50 pc k).2 0).1 = zeroState)) =
          (1 : ℚ) / (2 : ℚ) ^ 256 := fun k => by
      change average (fun pc : CoinCoord50 → State =>
        PTOP.T1AssemblyPivot.indicator (pc (k, .root 0) = zeroState)) = (1 : ℚ) / (2 : ℚ) ^ 256
      have h := average_indicator_coord_eq_local (ι := CoinCoord50) (β := State) (k, .root 0) zeroState
      rw [card_state_eq_pow256] at h
      exact h
    have htb : ∀ k : Fin 8,
        average (fun pc : PC50 => PTOP.T1AssemblyPivot.indicator (((coinsOf50 pc k).2 0).2 = zeroState)) =
          (1 : ℚ) / (2 : ℚ) ^ 256 := fun k => by
      change average (fun pc : CoinCoord50 → State =>
        PTOP.T1AssemblyPivot.indicator (pc (k, .saltSeed 0) = zeroState)) = (1 : ℚ) / (2 : ℚ) ^ 256
      have h := average_indicator_coord_eq_local (ι := CoinCoord50) (β := State) (k, .saltSeed 0) zeroState
      rw [card_state_eq_pow256] at h
      exact h
    simp_rw [hta, htb] at h2a h2b
    simp only [S1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2a h2b
    linarith
  have hRC_le : (tapeLaw wallet n).mass badRC ≤ 16 * (n : ℚ) / (2 : ℚ) ^ 256 := by
    have h1 := tapeLaw_exists_le_local wallet badOnePC n
    have h2 : (n : ℚ) * wallet.mass badOnePC ≤ (n : ℚ) * (16 / (2 : ℚ) ^ 256) :=
      mul_le_mul_of_nonneg_left hOnePC_le (Nat.cast_nonneg _)
    linarith
  rw [mass_expectation, uploadIdealLaw, expectation_bind]
  have hinner : ∀ table : ↥D → State,
      expectation (ManySpend.FiniteLaw.bind (uniformLaw (Fin n → Fin 8 → State)) fun K =>
        ManySpend.FiniteLaw.push (tapeLaw wallet n) fun rc => (extendTable D outside table, K, rc))
        (fun x => PTOP.T1AssemblyPivot.indicator (¬ AllBatchNonZeroTape0 x.2.1 x.2.2)) ≤
      24 * (n : ℚ) / (2 : ℚ) ^ 256 := by
    intro table
    rw [expectation_bind]
    have hK_step : ∀ K : Fin n → Fin 8 → State,
        expectation (ManySpend.FiniteLaw.push (tapeLaw wallet n) fun rc => (extendTable D outside table, K, rc))
          (fun x => PTOP.T1AssemblyPivot.indicator (¬ AllBatchNonZeroTape0 x.2.1 x.2.2)) ≤
        PTOP.T1AssemblyPivot.indicator (badK K) + (tapeLaw wallet n).mass badRC := by
      intro K
      rw [expectation_push]
      refine (exp_mono_local (tapeLaw wallet n)
        (g := fun rc => PTOP.T1AssemblyPivot.indicator (badK K) + PTOP.T1AssemblyPivot.indicator (badRC rc))
        fun rc => ?_).trans ?_
      · by_cases h1 : badK K
        · by_cases h2 : badRC rc
          · simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, ↓reduceIte]; split_ifs <;> norm_num
        · by_cases h2 : badRC rc
          · simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, ↓reduceIte]; split_ifs <;> norm_num
          · have hnot : AllBatchNonZeroTape0 K rc := by
              by_contra hbad
              rcases hcov K rc hbad with hk | hr
              · exact h1 hk
              · exact h2 hr
            simp only [PTOP.T1AssemblyPivot.indicator, h1, h2, hnot, not_true_eq_false, ↓reduceIte]; norm_num
      · rw [expectation_add, expectation_const, ← mass_expectation]
    calc expectation (uniformLaw (Fin n → Fin 8 → State)) _
        ≤ expectation (uniformLaw (Fin n → Fin 8 → State))
            (fun K => PTOP.T1AssemblyPivot.indicator (badK K) + (tapeLaw wallet n).mass badRC) :=
          exp_mono_local _ hK_step
      _ = average (fun K : Fin n → Fin 8 → State => PTOP.T1AssemblyPivot.indicator (badK K)) +
            (tapeLaw wallet n).mass badRC := by
          rw [expectation_add, expectation_uniform, expectation_const]
      _ ≤ 24 * (n : ℚ) / (2 : ℚ) ^ 256 := by linarith
  calc expectation (uniformLaw (↥D → State)) _
      ≤ expectation (uniformLaw (↥D → State)) (fun _ => 24 * (n : ℚ) / (2 : ℚ) ^ 256) :=
        exp_mono_local _ hinner
    _ = 24 * (n : ℚ) / (2 : ℚ) ^ 256 := expectation_const _ _

/-! ## 5. `LogsMatch` for `inlineProgFuel` -/

theorem logsMatch_cons_read_right {Public Request Publication Q A Ctx : Type}
    (q : Q) (a : A)
    {L1 L2 : List (Entry Public Request Publication Q A Ctx)}
    (h : LogsMatch L1 L2) :
    LogsMatch L1 (.read .requester q a :: L2) := by
  refine ⟨?_, ?_⟩
  · exact h.1
  · intro pub
    have h2 := h.2 pub
    unfold visible at h2 ⊢
    simp only [List.filterMap_cons, visibleEntry]
    simp [h2]

theorem fnGame_inlineProgFuel_logsMatch_right
    {Secrets Public W Request Publication Sub Q A Ctx Store Seed Coins R : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : Request → (Q → A) → Coins → Store → Reply Publication × Store)
    (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication))
    (d : Draw Secrets Q A Seed)
    (fallbackVal : R) :
    ∀ (fuel : Nat) (prog : HonestCall.Program Q A R)
      (cont : R → OwnCampaign Public W Request Publication Sub Q A Ctx)
      (c : Ctx) (st : Store) (i j o : Nat)
      (L1 : List (Entry Public Request Publication Q A Ctx)),
      ManySpend.FiniteTree.queries d.oracle prog ≤ fuel →
      LogsMatch L1
        ((fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d
          (cont (ManySpend.TraceFold.evalProgram d.oracle prog)) c st i j o).run d.oracle).2 →
      LogsMatch L1
        ((fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d
          (inlineProgFuel fallbackVal fuel prog cont) c st i j o).run d.oracle).2
  | fuel, .done r, cont, c, st, i, j, o, L1, _, hmatch => by
      cases fuel <;> exact hmatch
  | 0, .ask _ _, _, _, _, _, _, _, _, hq, _ => by
      simp [ManySpend.FiniteTree.queries] at hq
  | fuel + 1, .ask q next, cont, c, st, i, j, o, L1, hq, hmatch => by
      simp only [inlineProgFuel, fnGame, Trace.run]
      apply logsMatch_cons_read_right q (d.oracle q)
      apply fnGame_inlineProgFuel_logsMatch_right publicOf allowed allowedDec realCoins F
        contextStep pubOf verdict own d fallbackVal fuel (next (d.oracle q)) cont c st i j o L1
      · simp only [ManySpend.FiniteTree.queries] at hq; omega
      · exact hmatch

/-! ## 6. Updated Read Accounting (`28,424,742`), `KpolePageOut`, `pageKeyHopBoundPageOut`,
`pageNonZeroExtra`, and `budget001` -/

/-- Total oracle reads for the full page output (`28,424,742 = 28,423,216 + 1,526` per call). -/
def realNtotPageOut (b : HonestCall.Budget) : Nat :=
  b.work + b.calls * 28424742 + b.submissions * 1111

theorem realNtot_pageOutBudget (b : HonestCall.Budget) :
    realNtot (pageOutBudget b) = realNtotPageOut b := by
  unfold realNtot pageOutBudget realNtotPageOut
  dsimp only [pubFinishQueriesCore]
  rw [ManySpend.Capacity.providerReadCap_eq]
  omega

/-- Updated per-call adaptive all-slots pole bound at `28,424,742` reads per call. -/
def KpolePageOut (b : HonestCall.Budget) : ℚ :=
  Kpole (pageOutBudget b)

theorem KpolePageOut_eq (b : HonestCall.Budget) :
    KpolePageOut b =
      ((b.work : ℚ) + 1111 * (b.submissions : ℚ) + 28424742 * (b.calls : ℚ)) / (2 : ℚ) ^ 186 +
      1256 / (2 : ℚ) ^ 159 + 1 / (2 : ℚ) ^ 108 + 1 / (2 : ℚ) ^ 200 + 56 / (2 : ℚ) ^ 190 := by
  unfold KpolePageOut
  rw [Kpole_eq]
  dsimp only [pageOutBudget, pubFinishQueriesCore]
  push_cast
  ring

/-- Updated upload-key ROM game-hop bound at `realNtotPageOut b = work + 28,424,742 * calls + 1,111 * submissions`. -/
def pageKeyHopBoundPageOut (b : HonestCall.Budget) : ℚ :=
  pageKeyHopBound (pageOutBudget b)

theorem pageKeyHopBoundPageOut_eq (b : HonestCall.Budget) :
    pageKeyHopBoundPageOut b =
      (realNtotPageOut b : ℚ) * (8 * b.calls : ℚ) / (2 : ℚ) ^ 192 +
      (Nat.choose (8 * b.calls) 2 : ℚ) / (2 : ℚ) ^ 192 +
      (28 * b.calls : ℚ) / (2 : ℚ) ^ 256 := by
  unfold pageKeyHopBoundPageOut pageKeyHopBound
  rw [realNtot_pageOutBudget]
  rfl

/-- Non-zero draw-slot-0 conditioning term (`24 * calls / 2^256`: `8 * calls / 2^256` for nonces +
`16 * calls / 2^256` for private tape slot 0, needed because `havBelow` constrains slot 0 only). -/
def pageNonZeroExtra (calls : Nat) : ℚ :=
  24 * (calls : ℚ) / (2 : ℚ) ^ 256

/-- Budget `(work, submissions, calls) = (0, 0, 1)`. -/
def budget001 : HonestCall.Budget where
  work := 0
  submissions := 0
  calls := 1
  total := 1
  total_eq := rfl

end AspisRRPageOut
