import PlatformWord
import CpLinkPackSumcheck
import CpLinkVerifyBridge
import R2LS8BatchFold
import Pin3ConTranscriptTotal
import AspisCodecRoundtrip
import AspisCodecClaims

/-!
# Round 2 (C2) Functional Correctness of `one_tx::pack` — Emitted Stage-D Sumcheck (`CpLinkPackRounds`)

Connects the actual Aeneas-emitted `ProverAspis` Stage-D sumcheck certificate generator
(`verifier.candidate.one_tx.final_sumcheck_rounds`, `one_tx.rs:3076-3115`) directly to
`CpLinkPackSumcheck.oneTxSumcheckRounds` and G32's `AspisRefine.HonestFinalRowsW5.roundsFrom` /
`AspisRefine.HonestCertificate.certificate` — 100% 32-bit unconditional (zero `I1.PlatformWord64`,
zero `sorry`, zero `native_decide`):

1. **`pa_wide_to_le_bytes_eq_x1`** & **`pa_claims_bytes_eq_x1`**:
   Cross-emission exact equality of `WideExact.to_le_bytes` and `one_tx.claims_bytes` between
   `ProverAspis` and `AspisX1`, yielding unconditional 32-bit byte-encoding refinements
   `pa_wide_to_le_bytes_refines` (to `FoldedLeafCodec.encodeWide`) and `pa_claims_bytes_refines`
   (to `AspisR33.claimsPayload`).
2. **`emitted_final_sumcheck_rounds_loop0_eq`**:
   `final_sumcheck_rounds_loop0` computes `u[j] = relation[j] + eK (query[j] * lambda)` for `j < 64`.
3. **`emitted_final_sumcheck_rounds_loop1_loop0_eq`**:
   `final_sumcheck_rounds_loop1_loop0` computes `(s0, s1, s2)` equal to
   `(CpLink.oneTxS0, CpLink.oneTxS1, CpLink.oneTxS2)`.
4. **`emitted_final_sumcheck_rounds_fold_f_eq`** & **`emitted_final_sumcheck_rounds_fold_u_eq`**:
   `final_sumcheck_rounds_loop1_loop1` and `loop1_loop2` compute `CpLink.oneTxFold`.
5. **`emitted_final_sumcheck_rounds_eq_g32`**:
   For ANY total `Digest32 H` oracle and canonical 64-element inputs `(f, relation, query)` and
   `(claim, rhs2)`, emitted `verifier.candidate.one_tx.final_sumcheck_rounds` unconditionally
   returns `ok cert` with `cert.val.length = 384`, drawing `lambda` on row `33` (from
   `claimsPayload claim rhs2`) and `cs 0 .. cs 5` on rows `34..39` (from each emitted 64-byte
   round message), such that `cert.val.map codecByte` equals
   `AspisRefine.HonestCertificate.certificate` of `HonestFinalRowsW5.roundsFrom (List.ofFn csK) f0 u0`
   (which satisfies `CompleteV2.Arith.HonestRounds`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis
open PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.S8 PVQM31
open CpLink.VerifyBridge
open AspisAcceptance (EW KQ)
open AspisRefine.HonestFinalRowsW5 AspisRefine.HonestCertificate

/-! ## 0. Small 32-Bit Helpers -/

private theorem prod_let_r {α β γ : Type _} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

private theorem wp_to_ok_r {α : Type _} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
  | vis e k => exact ((Aeneas.Std.WP.spec_vis e k).mp h).elim

private theorem loop_step_1_r {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]
  cases h : f a with
  | ret cf =>
    simp only [bind_ok]
    cases cf <;> rfl
  | div => rfl
  | vis e k => rfl

private theorem slice_index_usize_r {α : Type} (s : Slice α) (k : Usize)
    (hk : k.val < s.val.length) :
    Slice.index_usize s k = ok (s.val[k.val]'hk) := by
  unfold Slice.index_usize; simp [hk]

private theorem vec_index_usize_r {α : Type} (v : alloc.vec.Vec α) (k : Usize)
    (hk : k.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v k = ok (v.val[k.val]'hk) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
  have hval : (v.slice).val = v.val := rfl
  simp [Slice.index_usize, hval, hk]

private theorem vec_push_ok_r {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hl : v.val.length + 1 < 2 ^ 32) :
    ∃ v' : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.val.length < Usize.max := by
    have hm := PlatformWord.usize_max_ge; omega
  exact wp_to_ok_r (alloc.vec.Vec.push_spec v x hlt)

private theorem list_clone_u8_r (l : List U8) :
    List.clone core.clone.CloneU8.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold List.clone at ih ⊢
    simp only [List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone,
      ih, bind_tc_eq, bind_ok]
    rfl

private theorem vec_extend_from_slice_u8_r (v : alloc.vec.Vec U8) (s : Slice U8)
    (hl : v.val.length + s.val.length < 2 ^ 32) :
    ∃ v' : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v' ∧
      v'.val = v.val ++ s.val := by
  have hle : v.length + s.length ≤ Usize.max :=
    PlatformWord.le_usize_max_of_lt_2_32 hl
  unfold alloc.vec.Vec.extend_from_slice
  simp only [hle, ↓reduceDIte]
  have hclone := list_clone_u8_r s.val
  have hlen' : (v.val ++ s.val).length ≤ Usize.max := by
    rw [List.length_append]; exact hle
  refine ⟨alloc.vec.Vec.from (v.val ++ s.val) hlen', ?_, alloc.vec.Vec.from_val _ hlen'⟩
  change (do let s' ← List.clone core.clone.CloneU8.clone s.val
             ok (alloc.vec.Vec.from (v.val ++ s'.val) _)) = _
  rw [hclone]; simp only [bind_tc_eq, bind_ok]

private theorem vec_slice_range_u8_r (v : alloc.vec.Vec U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    ∃ s : Slice U8,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v
        { start := a, «end» := b } = ok s ∧
      s.val = (v.val.drop a.val).take (b.val - a.val) := by
  have hwp := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := a, «end» := b } v.slice (by change a.val ≤ b.val; exact hab)
    (by change b.val ≤ v.val.length; exact hb)
  obtain ⟨s, hs, hsv, _⟩ := wp_to_ok_r hwp
  refine ⟨s, ?_, ?_⟩
  · unfold alloc.vec.Vec.index core.slice.index.SliceIndexRangeUsizeSlice
    exact hs
  · rw [hsv, List.slice]; rfl

private theorem usize_div_two_r (n : Usize) :
    ∃ q : Usize, n / 2#usize = ok q ∧ q.val = n.val / 2 := by
  have h2 : (2#usize : Usize).val = 2 := rfl
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := n) (y := 2#usize) (by omega)
  exact ⟨q, hq, by rw [hqv, h2]⟩

/-! ## 1. Cross-Emission `WideExact.to_le_bytes` & `claims_bytes` (32-Bit Unconditional) -/

/-- Uniform `EW`-typed abstraction of `ProverAspis.aspis_core.field.wide_exact.WideExact`
(definitionally equal to both `PTOP.R2L.C.absWide` and `AspisRefine.absE ∘ trWideExact`). -/
def absEW (w : ProverAspis.aspis_core.field.wide_exact.WideExact) : EW :=
  PTOP.R2L.C.absWide w

/-- Uniform `KQ`-typed abstraction of `ProverAspis.aspis_core.field.QM31`. -/
def absKQ (q : ProverAspis.aspis_core.field.QM31) : KQ :=
  PTOP.R2L.C.absQ q

theorem pa_wide_to_le_bytes_eq_x1 (w : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes w =
      AspisX1.aspis_core.field.wide_exact.WideExact.to_le_bytes (trWideExact w) := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes
    AspisX1.aspis_core.field.wide_exact.WideExact.to_le_bytes
    ProverAspis.aspis_core.field.wide_exact.WideExact.to_limbs
    AspisX1.aspis_core.field.wide_exact.WideExact.to_limbs
    trWideExact trQM31 trCM31
  simp only [bind_ok]
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop
    AspisX1.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop
  congr 1
  funext ⟨bytes, idx⟩
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body
    AspisX1.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body
    ProverAspis.aspis_core.field.wide_exact.WideExact.LIMB_COUNT
    AspisX1.aspis_core.field.wide_exact.WideExact.LIMB_COUNT
  rfl

theorem pa_claims_bytes_eq_x1 (x y : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    ProverAspis.verifier.candidate.one_tx.claims_bytes x y =
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes
        (trWideExact x) (trWideExact y) := by
  unfold ProverAspis.verifier.candidate.one_tx.claims_bytes
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes
  simp only [pa_wide_to_le_bytes_eq_x1]

theorem absE_trWideExact (w : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    AspisRefine.absE (trWideExact w) = absEW w := rfl

theorem canonE_trWideExact (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (hw : CanonWide w) :
    AspisRefine.CanonE (trWideExact w) := hw

/-- Unconditional 32-bit byte-encoding refinement for `ProverAspis...WideExact.to_le_bytes`. -/
theorem pa_wide_to_le_bytes_refines (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (hw : CanonWide w) :
    ∃ bytes : Array U8 32#usize,
      ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes w = ok bytes ∧
      bytes.val.map AspisRefine.codecByte =
        AspisR1.FoldedLeafCodec.encodeWide (absEW w) := by
  obtain ⟨bytes, hok, hmod⟩ :=
    AspisRefine.wide_to_le_bytes_refines (trWideExact w) (canonE_trWideExact w hw)
  refine ⟨bytes, ?_, ?_⟩
  · rw [pa_wide_to_le_bytes_eq_x1]; exact hok
  · simpa only [AspisRefine.codecModelBytes_as_map, Array.to_slice, Slice.from_val,
      absE_trWideExact] using hmod

/-- Unconditional 32-bit byte-encoding refinement for `ProverAspis...one_tx.claims_bytes`. -/
theorem pa_claims_bytes_refines (x y : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (hx : CanonWide x) (hy : CanonWide y) :
    ∃ bytes : Array U8 64#usize,
      ProverAspis.verifier.candidate.one_tx.claims_bytes x y = ok bytes ∧
      bytes.val.map AspisRefine.codecByte =
        AspisR33.claimsPayload (absEW x) (absEW y) := by
  obtain ⟨bytes, hok, hmod⟩ :=
    AspisRefine.claims_bytes_refines (trWideExact x) (trWideExact y)
      (canonE_trWideExact x hx) (canonE_trWideExact y hy)
  refine ⟨bytes, ?_, ?_⟩
  · rw [pa_claims_bytes_eq_x1]; exact hok
  · simpa only [AspisRefine.codecModelBytes_as_map, Array.to_slice, Slice.from_val,
      absE_trWideExact] using hmod

theorem claimsPayload_eq_append (a b : EW) :
    AspisR33.claimsPayload a b =
      AspisR1.FoldedLeafCodec.encodeWide a ++ AspisR1.FoldedLeafCodec.encodeWide b := by
  simp [AspisR33.claimsPayload, AspisR1.SelectedFieldSequenceCodec.encodeWide,
    AspisR1.FixedWidthDecoder.encode, List.ofFn_succ]

/-! ## 2. Vector Abstraction & `EW`-Typed Arithmetic Wrappers -/

/-- Mathematical `ℕ → EW` view of a `Vec WideExact` (zero-padded past its length). -/
def absWideVec (v : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (i : Nat) : EW :=
  if h : i < v.val.length then absEW (v.val[i]'h) else 0

/-- Mathematical `ℕ → EW` view of a `Slice WideExact` (zero-padded past its length). -/
def absWideSlice (s : Slice aspis_core.field.wide_exact.WideExact) (i : Nat) : EW :=
  if h : i < s.val.length then absEW (s.val[i]'h) else 0

/-- Mathematical `ℕ → KQ` view of a `Slice QM31` (zero-padded past its length). -/
def absQM31Slice (s : Slice aspis_core.field.QM31) (i : Nat) : KQ :=
  if h : i < s.val.length then absKQ (s.val[i]'h) else 0

/-- Canonicality of every element of a list of `WideExact`. -/
def AllCanonWide (l : List aspis_core.field.wide_exact.WideExact) : Prop :=
  ∀ i (hi : i < l.length), CanonWide (l[i]'hi)

/-- Canonicality of every element of a list of `QM31`. -/
def AllCanonQM31 (l : List aspis_core.field.QM31) : Prop :=
  ∀ i (hi : i < l.length), CanonQM31 (l[i]'hi)

private theorem absEW_zero : absEW aspis_core.field.wide_exact.WideExact.ZERO = 0 :=
  PTOP.R2L.S8.absWide_zero

private theorem ew_add_spec (a b : aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    ∃ c, aspis_core.field.wide_exact.WideExact.add a b = ok c ∧
      CanonWide c ∧ absEW c = absEW a + absEW b :=
  wide_add_spec a b ha hb

private theorem ew_sub_spec (a b : aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    ∃ c, aspis_core.field.wide_exact.WideExact.sub a b = ok c ∧
      CanonWide c ∧ absEW c = absEW a - absEW b :=
  wide_sub_spec a b ha hb

private theorem ew_mul_spec (a b : aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    ∃ c, aspis_core.field.wide_exact.WideExact.mul a b = ok c ∧
      CanonWide c ∧ absEW c = absEW a * absEW b :=
  wide_mul_spec a b ha hb

private theorem ew_from_qm31_spec (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    ∃ w, aspis_core.field.wide_exact.WideExact.from_qm31 q = ok w ∧
      CanonWide w ∧ absEW w = AspisR1.LiteralOpeningView.eK (absKQ q) :=
  wide_from_qm31_spec q hq

private theorem ew_mul_qm31_spec (a : aspis_core.field.wide_exact.WideExact)
    (q : aspis_core.field.QM31) (ha : CanonWide a) (hq : CanonQM31 q) :
    ∃ b, aspis_core.field.wide_exact.WideExact.mul_qm31 a q = ok b ∧
      CanonWide b ∧ absEW b = absEW a * AspisR1.LiteralOpeningView.eK (absKQ q) :=
  wide_mul_qm31_spec a q ha hq

private theorem ew_mul_half_spec (w : aspis_core.field.wide_exact.WideExact) (hw : CanonWide w) :
    ∃ c, aspis_core.field.wide_exact.WideExact.mul_m31 w (Std.U32.wrapping_shl 1#u32 30#u32) = ok c ∧
      CanonWide c ∧ absEW c = absEW w * CpLink.oneTxHalf := by
  have hshl : Std.U32.wrapping_shl 1#u32 30#u32 = 1073741824#u32 := by decide
  rw [hshl]
  have hc : PVQM31.CanonM31 1073741824#u32 := by
    change (1073741824#u32 : U32).val < 2147483647; decide
  obtain ⟨c, hcok, hcc, hce⟩ := PTOP.R2L.C.wide_mul_m31_refines w 1073741824#u32 hw hc
  refine ⟨c, hcok, hcc, ?_⟩
  change PTOP.R2L.C.absWide c = PTOP.R2L.C.absWide w * ((2 ^ 30 : Nat) : FieldInstance54.WideE)
  rw [hce, mul_comm]
  congr 1

/-! ## 3. Emitted `final_sumcheck_rounds_loop0` (`u[j] = relation[j] + query[j] * lambda`) -/

private theorem final_sumcheck_rounds_loop0_spec
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31)
    (lambda : aspis_core.field.QM31)
    (hrel_len : relation.val.length = 64)
    (hq_len : query.val.length = 64)
    (hrel_c : AllCanonWide relation.val)
    (hq_c : AllCanonQM31 query.val)
    (hlam_c : CanonQM31 lambda) :
    ∀ k (j : Usize) (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact),
      j.val + k = 64 →
      u.val.length = j.val →
      AllCanonWide u.val →
      (∀ i < u.val.length,
        absWideVec u i =
          absWideSlice relation i +
            AspisR1.LiteralOpeningView.eK (absQM31Slice query i * absKQ lambda)) →
      ∃ u', verifier.candidate.one_tx.final_sumcheck_rounds_loop0 relation query lambda u j = ok u' ∧
        u'.val.length = 64 ∧
        AllCanonWide u'.val ∧
        (∀ i < 64,
          absWideVec u' i =
            absWideSlice relation i +
              AspisR1.LiteralOpeningView.eK (absQM31Slice query i * absKQ lambda)) := by
  intro k
  induction k with
  | zero =>
    intro j u hjk hulen huc huval
    refine ⟨u, ?_, by omega, huc, fun i hi => huval i (by omega)⟩
    have hge : ¬ (j < 64#usize) := by
      change ¬ (j.val < (64#usize : Usize).val)
      have : (64#usize : Usize).val = 64 := rfl
      omega
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop0
    rw [loop_step_1_r]; dsimp only
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop0.body
    simp [hge]
  | succ k ih =>
    intro j u hjk hulen huc huval
    have hjlt : j.val < 64 := by omega
    have hjlt_us : j < 64#usize := by
      change j.val < (64#usize : Usize).val
      have : (64#usize : Usize).val = 64 := rfl
      omega
    have hrel_idx := slice_index_usize_r relation j (by omega)
    have hq_idx := slice_index_usize_r query j (by omega)
    obtain ⟨q1, hq1, hq1c, hq1e⟩ :=
      qm31_mul_refines (query.val[j.val]'(by omega)) lambda (hq_c j.val (by omega)) hlam_c
    obtain ⟨we1, hwe1, hwe1c, hwe1e⟩ := ew_from_qm31_spec q1 hq1c
    obtain ⟨we2, hwe2, hwe2c, hwe2e⟩ :=
      ew_add_spec (relation.val[j.val]'(by omega)) we1 (hrel_c j.val (by omega)) hwe1c
    obtain ⟨u1, hu1, hu1v⟩ := vec_push_ok_r u we2 (by omega)
    let j1 : Usize := Std.Usize.wrapping_add j 1#usize
    have hj1 : j1.val = j.val + 1 := PlatformWord.usize_wrapping_add_one j (by omega)
    have hu1_len : u1.val.length = j1.val := by rw [hu1v, List.length_append]; simp [hulen, hj1]
    have hu1_c : AllCanonWide u1.val := by
      intro i hi
      have hget : u1.val[i]'hi = (u.val ++ [we2])[i]'(by rw [← hu1v]; exact hi) := by
        simp only [hu1v]
      rw [hget]
      by_cases hilt : i < u.val.length
      · rw [List.getElem_append_left hilt]; exact huc i hilt
      · have hieq : i = u.val.length := by rw [hu1v, List.length_append] at hi; simp at hi; omega
        subst hieq; simp [hwe2c]
    have hu1_val : ∀ i < u1.val.length,
        absWideVec u1 i =
          absWideSlice relation i +
            AspisR1.LiteralOpeningView.eK (absQM31Slice query i * absKQ lambda) := by
      intro i hi
      simp only [absWideVec, hi, ↓reduceDIte]
      have hget : u1.val[i]'hi = (u.val ++ [we2])[i]'(by rw [← hu1v]; exact hi) := by
        simp only [hu1v]
      rw [hget]
      by_cases hilt : i < u.val.length
      · rw [List.getElem_append_left hilt]
        have := huval i hilt
        simpa only [absWideVec, hilt, ↓reduceDIte] using this
      · have hieq : i = u.val.length := by rw [hu1v, List.length_append] at hi; simp at hi; omega
        have hij : i = j.val := by omega
        subst hieq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        rw [hwe2e, hwe1e]
        have hq1e' : absKQ q1 = absKQ (query.val[j.val]'(by omega)) * absKQ lambda := hq1e
        rw [hq1e']
        simp only [absWideSlice, absQM31Slice, hulen, show j.val < relation.val.length by omega,
          show j.val < query.val.length by omega, ↓reduceDIte]
    obtain ⟨u', hu', hu'len, hu'c, hu'val⟩ :=
      ih j1 u1 (by omega) hu1_len hu1_c hu1_val
    refine ⟨u', ?_, hu'len, hu'c, hu'val⟩
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop0
    rw [loop_step_1_r]; dsimp only
    have hbody : verifier.candidate.one_tx.final_sumcheck_rounds_loop0.body relation query lambda u j =
        ok (.cont (u1, j1)) := by
      unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop0.body
      simp only [hjlt_us, ↓reduceIte, hrel_idx, hq_idx, hq1, hwe1, hwe2, hu1,
        Aeneas.Std.lift, bind_ok]
      rfl
    rw [hbody, bind_ok]
    exact hu'

theorem emitted_final_sumcheck_rounds_loop0_eq
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31)
    (lambda : aspis_core.field.QM31)
    (hrel_len : relation.val.length = 64)
    (hq_len : query.val.length = 64)
    (hrel_c : AllCanonWide relation.val)
    (hq_c : AllCanonQM31 query.val)
    (hlam_c : CanonQM31 lambda) :
    ∃ u1,
      verifier.candidate.one_tx.final_sumcheck_rounds_loop0 relation query lambda
        (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact 64#usize) 0#usize = ok u1 ∧
      u1.val.length = 64 ∧
      AllCanonWide u1.val ∧
      (∀ i < 64,
        absWideVec u1 i =
          absWideSlice relation i +
            AspisR1.LiteralOpeningView.eK (absQM31Slice query i * absKQ lambda)) :=
  final_sumcheck_rounds_loop0_spec relation query lambda hrel_len hq_len hrel_c hq_c hlam_c
    64 0#usize (alloc.vec.Vec.with_capacity _ 64#usize) (by rfl) (by rfl)
    (fun i hi => by simp [alloc.vec.Vec.with_capacity] at hi)
    (fun i hi => by simp [alloc.vec.Vec.with_capacity] at hi)

/-! ## 4. Emitted `final_sumcheck_rounds_loop1_loop0` (`s0, s1, s2` = `oneTxS0, oneTxS1, oneTxS2`) -/

private theorem final_sumcheck_rounds_loop1_loop0_spec
    (f u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (n : Usize)
    (hf_len : 2 * n.val ≤ f.val.length)
    (hu_len : 2 * n.val ≤ u.val.length)
    (hn_lt : 2 * n.val < 2 ^ 32)
    (hf_c : AllCanonWide f.val)
    (hu_c : AllCanonWide u.val) :
    ∀ k (m : Usize) (s0 s1 s2 : aspis_core.field.wide_exact.WideExact),
      m.val + k = n.val →
      CanonWide s0 → CanonWide s1 → CanonWide s2 →
      absEW s0 = CpLink.oneTxS0 m.val (absWideVec f) (absWideVec u) →
      absEW s1 = CpLink.oneTxS1 m.val (absWideVec f) (absWideVec u) →
      absEW s2 = CpLink.oneTxS2 m.val (absWideVec f) (absWideVec u) →
      ∃ r0 r1 r2,
        verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
          { start := m, «end» := n } f u s0 s1 s2 = ok (r0, r1, r2) ∧
        CanonWide r0 ∧ CanonWide r1 ∧ CanonWide r2 ∧
        absEW r0 = CpLink.oneTxS0 n.val (absWideVec f) (absWideVec u) ∧
        absEW r1 = CpLink.oneTxS1 n.val (absWideVec f) (absWideVec u) ∧
        absEW r2 = CpLink.oneTxS2 n.val (absWideVec f) (absWideVec u) := by
  intro k
  induction k with
  | zero =>
    intro m s0 s1 s2 hmk c0 c1 c2 e0 e1 e2
    have hmn : m.val = n.val := by omega
    have hnext := wp_to_ok_r (core.iter.range.IteratorRange.next_Usize_none_spec
      { start := m, «end» := n } (by change m.val ≥ n.val; omega))
    obtain ⟨⟨opt, r'⟩, hr, hopt, _⟩ := hnext
    subst hopt
    refine ⟨s0, s1, s2, ?_, c0, c1, c2, by rw [← hmn]; exact e0,
      by rw [← hmn]; exact e1, by rw [← hmn]; exact e2⟩
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
    rw [loop_step_1_r]; dsimp only
    have hbody : verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0.body f u
        { start := m, «end» := n } s0 s1 s2 = ok (.done (s0, s1, s2)) := by
      unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0.body
      rw [hr, bind_ok]; rfl
    rw [hbody, bind_ok]
  | succ k ih =>
    intro m s0 s1 s2 hmk c0 c1 c2 e0 e1 e2
    have hmlt : m.val < n.val := by omega
    have hnext := wp_to_ok_r (core.iter.range.IteratorRange.next_Usize_some_spec
      { start := m, «end» := n } (by change m.val < n.val; exact hmlt))
    obtain ⟨⟨opt, r'⟩, hr, hopt, hr's, hr'e⟩ := hnext
    subst hopt
    have hr'_eq : r' = { start := r'.start, «end» := n } := by
      cases r'; simp only [core.ops.range.Range.mk.injEq, true_and]; exact hr'e
    have h2m_val : (Std.Usize.wrapping_mul 2#usize m).val = 2 * m.val := by
      have h2 : (2#usize : Usize).val = 2 := rfl
      have h := PlatformWord.usize_wrapping_mul_val 2#usize m (by rw [h2]; omega)
      rw [h2] at h; exact h
    have h2m1_val : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize m) 1#usize).val =
        2 * m.val + 1 := by
      have h := PlatformWord.usize_wrapping_add_one (Std.Usize.wrapping_mul 2#usize m) (by omega)
      omega
    have hf2m_lt : 2 * m.val < f.val.length := by omega
    have hf2m1_lt : 2 * m.val + 1 < f.val.length := by omega
    have hu2m_lt : 2 * m.val < u.val.length := by omega
    have hu2m1_lt : 2 * m.val + 1 < u.val.length := by omega
    have hif0 := vec_index_usize_r f (Std.Usize.wrapping_mul 2#usize m) (by omega)
    have hiu0 := vec_index_usize_r u (Std.Usize.wrapping_mul 2#usize m) (by omega)
    have hif1 := vec_index_usize_r f (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize m) 1#usize) (by omega)
    have hiu1 := vec_index_usize_r u (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize m) 1#usize) (by omega)
    let f0 := f.val[2 * m.val]'hf2m_lt
    let f1 := f.val[2 * m.val + 1]'hf2m1_lt
    let u0 := u.val[2 * m.val]'hu2m_lt
    let u1 := u.val[2 * m.val + 1]'hu2m1_lt
    have hf0_eq : f.val[(Std.Usize.wrapping_mul 2#usize m).val]'(by omega) = f0 := by
      simp only [f0, h2m_val]
    have hu0_eq : u.val[(Std.Usize.wrapping_mul 2#usize m).val]'(by omega) = u0 := by
      simp only [u0, h2m_val]
    have hf1_eq : f.val[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize m) 1#usize).val]'(by omega) = f1 := by
      simp only [f1, h2m1_val]
    have hu1_eq : u.val[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize m) 1#usize).val]'(by omega) = u1 := by
      simp only [u1, h2m1_val]
    rw [hf0_eq] at hif0; rw [hu0_eq] at hiu0; rw [hf1_eq] at hif1; rw [hu1_eq] at hiu1
    have cf0 : CanonWide f0 := hf_c (2 * m.val) hf2m_lt
    have cf1 : CanonWide f1 := hf_c (2 * m.val + 1) hf2m1_lt
    have cu0 : CanonWide u0 := hu_c (2 * m.val) hu2m_lt
    have cu1 : CanonWide u1 := hu_c (2 * m.val + 1) hu2m1_lt
    obtain ⟨p0, hp0, cp0, ep0⟩ := ew_mul_spec f0 u0 cf0 cu0
    obtain ⟨s01, hs01, cs01, es01⟩ := ew_add_spec s0 p0 c0 cp0
    obtain ⟨p1, hp1, cp1, ep1⟩ := ew_mul_spec f1 u1 cf1 cu1
    obtain ⟨s11, hs11, cs11, es11⟩ := ew_add_spec s1 p1 c1 cp1
    obtain ⟨df1, hdf1, cdf1, edf1⟩ := ew_add_spec f1 f1 cf1 cf1
    obtain ⟨f2, hf2, cf2, ef2⟩ := ew_sub_spec df1 f0 cdf1 cf0
    obtain ⟨du1, hdu1, cdu1, edu1⟩ := ew_add_spec u1 u1 cu1 cu1
    obtain ⟨u2, hu2, cu2, eu2⟩ := ew_sub_spec du1 u0 cdu1 cu0
    obtain ⟨p2, hp2, cp2, ep2⟩ := ew_mul_spec f2 u2 cf2 cu2
    obtain ⟨s21, hs21, cs21, es21⟩ := ew_add_spec s2 p2 c2 cp2
    have habsf0 : absWideVec f (2 * m.val) = absEW f0 := by
      simp only [absWideVec, hf2m_lt, ↓reduceDIte, f0]
    have habsf1 : absWideVec f (2 * m.val + 1) = absEW f1 := by
      simp only [absWideVec, hf2m1_lt, ↓reduceDIte, f1]
    have habsu0 : absWideVec u (2 * m.val) = absEW u0 := by
      simp only [absWideVec, hu2m_lt, ↓reduceDIte, u0]
    have habsu1 : absWideVec u (2 * m.val + 1) = absEW u1 := by
      simp only [absWideVec, hu2m1_lt, ↓reduceDIte, u1]
    have hr's_nat : r'.start.val = m.val + 1 := by
      change r'.start.val = ({ start := m, «end» := n } : core.ops.range.Range Usize).start.val + 1 at hr's
      exact hr's
    have es01' : absEW s01 = CpLink.oneTxS0 r'.start.val (absWideVec f) (absWideVec u) := by
      rw [hr's_nat, CpLink.oneTxS0, Finset.sum_range_succ, ← CpLink.oneTxS0, es01, e0, ep0,
        habsf0, habsu0]
    have es11' : absEW s11 = CpLink.oneTxS1 r'.start.val (absWideVec f) (absWideVec u) := by
      rw [hr's_nat, CpLink.oneTxS1, Finset.sum_range_succ, ← CpLink.oneTxS1, es11, e1, ep1,
        habsf1, habsu1]
    have es21' : absEW s21 = CpLink.oneTxS2 r'.start.val (absWideVec f) (absWideVec u) := by
      rw [hr's_nat, CpLink.oneTxS2, Finset.sum_range_succ, ← CpLink.oneTxS2, es21, e2, ep2,
        ef2, edf1, eu2, edu1, habsf0, habsf1, habsu0, habsu1]
    obtain ⟨r0, r1, r2, hrec, cr0, cr1, cr2, er0, er1, er2⟩ :=
      ih r'.start s01 s11 s21 (by omega) cs01 cs11 cs21 es01' es11' es21'
    refine ⟨r0, r1, r2, ?_, cr0, cr1, cr2, er0, er1, er2⟩
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
    rw [loop_step_1_r]; dsimp only
    have hbody : verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0.body f u
        { start := m, «end» := n } s0 s1 s2 = ok (.cont (r', s01, s11, s21)) := by
      unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0.body
      rw [hr, bind_ok]
      change (do
        let i ← lift (Std.Usize.wrapping_mul 2#usize m)
        let we ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) f i
        let i1 ← lift (Std.Usize.wrapping_mul 2#usize m)
        let we1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) u i1
        let we2 ← aspis_core.field.wide_exact.WideExact.mul we we1
        let s01' ← aspis_core.field.wide_exact.WideExact.add s0 we2
        let i2 ← lift (Std.Usize.wrapping_mul 2#usize m)
        let i3 ← lift (Std.Usize.wrapping_add i2 1#usize)
        let we3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) f i3
        let i4 ← lift (Std.Usize.wrapping_mul 2#usize m)
        let i5 ← lift (Std.Usize.wrapping_add i4 1#usize)
        let we4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) u i5
        let we5 ← aspis_core.field.wide_exact.WideExact.mul we3 we4
        let s11' ← aspis_core.field.wide_exact.WideExact.add s1 we5
        let i6 ← lift (Std.Usize.wrapping_mul 2#usize m)
        let i7 ← lift (Std.Usize.wrapping_add i6 1#usize)
        let we6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) f i7
        let i8 ← lift (Std.Usize.wrapping_mul 2#usize m)
        let i9 ← lift (Std.Usize.wrapping_add i8 1#usize)
        let we7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) f i9
        let we8 ← aspis_core.field.wide_exact.WideExact.add we6 we7
        let i10 ← lift (Std.Usize.wrapping_mul 2#usize m)
        let we9 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) f i10
        let we10 ← aspis_core.field.wide_exact.WideExact.sub we8 we9
        let i11 ← lift (Std.Usize.wrapping_mul 2#usize m)
        let i12 ← lift (Std.Usize.wrapping_add i11 1#usize)
        let we11 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) u i12
        let i13 ← lift (Std.Usize.wrapping_mul 2#usize m)
        let i14 ← lift (Std.Usize.wrapping_add i13 1#usize)
        let we12 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) u i14
        let we13 ← aspis_core.field.wide_exact.WideExact.add we11 we12
        let i15 ← lift (Std.Usize.wrapping_mul 2#usize m)
        let we14 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.wide_exact.WideExact) u i15
        let we15 ← aspis_core.field.wide_exact.WideExact.sub we13 we14
        let we16 ← aspis_core.field.wide_exact.WideExact.mul we10 we15
        let s21' ← aspis_core.field.wide_exact.WideExact.add s2 we16
        ok (ControlFlow.cont (r', s01', s11', s21'))) = ok (.cont (r', s01, s11, s21))
      simp only [Aeneas.Std.lift, bind_ok,
        hif0, hiu0, hp0, hs01, hif1, hiu1, hp1, hs11, hdf1, hf2, hdu1, hu2, hp2, hs21]
    rw [hbody, bind_ok, hr'_eq]
    exact hrec

theorem emitted_final_sumcheck_rounds_loop1_loop0_eq
    (f u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (n : Usize)
    (hf_len : 2 * n.val ≤ f.val.length)
    (hu_len : 2 * n.val ≤ u.val.length)
    (hn_lt : 2 * n.val < 2 ^ 32)
    (hf_c : AllCanonWide f.val)
    (hu_c : AllCanonWide u.val) :
    ∃ s0 s1 s2,
      verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
        { start := 0#usize, «end» := n } f u
        aspis_core.field.wide_exact.WideExact.ZERO
        aspis_core.field.wide_exact.WideExact.ZERO
        aspis_core.field.wide_exact.WideExact.ZERO = ok (s0, s1, s2) ∧
      CanonWide s0 ∧ CanonWide s1 ∧ CanonWide s2 ∧
      absEW s0 = CpLink.oneTxS0 n.val (absWideVec f) (absWideVec u) ∧
      absEW s1 = CpLink.oneTxS1 n.val (absWideVec f) (absWideVec u) ∧
      absEW s2 = CpLink.oneTxS2 n.val (absWideVec f) (absWideVec u) :=
  final_sumcheck_rounds_loop1_loop0_spec f u n hf_len hu_len hn_lt hf_c hu_c
    n.val 0#usize _ _ _ (by simp) canonWide_zero canonWide_zero canonWide_zero
    (by simp [absEW_zero, CpLink.oneTxS0])
    (by simp [absEW_zero, CpLink.oneTxS1])
    (by simp [absEW_zero, CpLink.oneTxS2])

/-! ## 5. Emitted `final_sumcheck_rounds_loop1_loop1` & `loop1_loop2` (`oneTxFold`) -/

private theorem fold_loop1_spec
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (n : Usize) (r : aspis_core.field.QM31)
    (hf_len : 2 * n.val ≤ f.val.length)
    (hn_lt : 2 * n.val < 2 ^ 32)
    (hf_c : AllCanonWide f.val) (hr_c : CanonQM31 r) :
    ∀ k (m : Usize) (acc : alloc.vec.Vec aspis_core.field.wide_exact.WideExact),
      m.val + k = n.val →
      acc.val.length = m.val →
      AllCanonWide acc.val →
      (∀ i < acc.val.length,
        absWideVec acc i = CpLink.oneTxFold (absKQ r) (absWideVec f) i) →
      ∃ out, verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n r acc m = ok out ∧
        out.val.length = n.val ∧
        AllCanonWide out.val ∧
        (∀ i < n.val,
          absWideVec out i = CpLink.oneTxFold (absKQ r) (absWideVec f) i) := by
  intro k
  induction k with
  | zero =>
    intro m acc hmk halen hacc_c hacc_v
    have hge : ¬ (m < n) := by change ¬ (m.val < n.val); omega
    refine ⟨acc, ?_, by omega, hacc_c, fun i hi => hacc_v i (by omega)⟩
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1
    rw [loop_step_1_r]; dsimp only
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1.body
    simp [hge]
  | succ k ih =>
    intro m acc hmk halen hacc_c hacc_v
    have hmlt : m < n := by change m.val < n.val; omega
    have h2m_val : (Std.Usize.wrapping_mul 2#usize m).val = 2 * m.val := by
      have h2 : (2#usize : Usize).val = 2 := rfl
      have h := PlatformWord.usize_wrapping_mul_val 2#usize m (by rw [h2]; omega)
      rw [h2] at h; exact h
    have h2m1_val : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize m) 1#usize).val =
        2 * m.val + 1 := by
      have h := PlatformWord.usize_wrapping_add_one (Std.Usize.wrapping_mul 2#usize m) (by omega)
      omega
    have hf2m_lt : 2 * m.val < f.val.length := by omega
    have hf2m1_lt : 2 * m.val + 1 < f.val.length := by omega
    have hif0 := vec_index_usize_r f (Std.Usize.wrapping_mul 2#usize m) (by omega)
    have hif1 := vec_index_usize_r f (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize m) 1#usize) (by omega)
    let f0 := f.val[2 * m.val]'hf2m_lt
    let f1 := f.val[2 * m.val + 1]'hf2m1_lt
    have hf0_eq : f.val[(Std.Usize.wrapping_mul 2#usize m).val]'(by omega) = f0 := by
      simp only [f0, h2m_val]
    have hf1_eq : f.val[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize m) 1#usize).val]'(by omega) = f1 := by
      simp only [f1, h2m1_val]
    rw [hf0_eq] at hif0; rw [hf1_eq] at hif1
    have cf0 : CanonWide f0 := hf_c (2 * m.val) hf2m_lt
    have cf1 : CanonWide f1 := hf_c (2 * m.val + 1) hf2m1_lt
    obtain ⟨we3, hwe3, cwe3, ewe3⟩ := ew_sub_spec f1 f0 cf1 cf0
    obtain ⟨we4, hwe4, cwe4, ewe4⟩ := ew_mul_qm31_spec we3 r cwe3 hr_c
    obtain ⟨we5, hwe5, cwe5, ewe5⟩ := ew_add_spec f0 we4 cf0 cwe4
    obtain ⟨acc1, hacc1, hacc1v⟩ := vec_push_ok_r acc we5 (by omega)
    let m1 : Usize := Std.Usize.wrapping_add m 1#usize
    have hm1 : m1.val = m.val + 1 := PlatformWord.usize_wrapping_add_one m (by omega)
    have hacc1_len : acc1.val.length = m1.val := by
      rw [hacc1v, List.length_append]; simp [halen, hm1]
    have hacc1_c : AllCanonWide acc1.val := by
      intro i hi
      have hget : acc1.val[i]'hi = (acc.val ++ [we5])[i]'(by rw [← hacc1v]; exact hi) := by
        simp only [hacc1v]
      rw [hget]
      by_cases hilt : i < acc.val.length
      · rw [List.getElem_append_left hilt]; exact hacc_c i hilt
      · have hieq : i = acc.val.length := by rw [hacc1v, List.length_append] at hi; simp at hi; omega
        subst hieq; simp [cwe5]
    have hacc1_v : ∀ i < acc1.val.length,
        absWideVec acc1 i = CpLink.oneTxFold (absKQ r) (absWideVec f) i := by
      intro i hi
      simp only [absWideVec, hi, ↓reduceDIte]
      have hget : acc1.val[i]'hi = (acc.val ++ [we5])[i]'(by rw [← hacc1v]; exact hi) := by
        simp only [hacc1v]
      rw [hget]
      by_cases hilt : i < acc.val.length
      · rw [List.getElem_append_left hilt]
        have := hacc_v i hilt
        simpa only [absWideVec, hilt, ↓reduceDIte] using this
      · have hieq : i = acc.val.length := by rw [hacc1v, List.length_append] at hi; simp at hi; omega
        have him : i = m.val := by omega
        subst hieq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        rw [ewe5, ewe4, ewe3, CpLink.oneTxFold]
        simp only [absWideVec, him, hf2m_lt, hf2m1_lt, ↓reduceDIte, f0, f1]
    obtain ⟨out, hout, hout_len, hout_c, hout_v⟩ :=
      ih m1 acc1 (by omega) hacc1_len hacc1_c hacc1_v
    refine ⟨out, ?_, hout_len, hout_c, hout_v⟩
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1
    rw [loop_step_1_r]; dsimp only
    have hbody : verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1.body f n r acc m =
        ok (.cont (acc1, m1)) := by
      unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1.body
      simp only [hmlt, ↓reduceIte, Aeneas.Std.lift, bind_ok,
        hif0, hif1, hwe3, hwe4, hwe5, hacc1]
      rfl
    rw [hbody, bind_ok]
    exact hout

theorem emitted_final_sumcheck_rounds_fold_f_eq
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (n : Usize) (r : aspis_core.field.QM31)
    (hf_len : 2 * n.val ≤ f.val.length)
    (hn_lt : 2 * n.val < 2 ^ 32)
    (hf_c : AllCanonWide f.val) (hr_c : CanonQM31 r) :
    ∃ out,
      verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n r
        (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize = ok out ∧
      out.val.length = n.val ∧
      AllCanonWide out.val ∧
      (∀ i < n.val,
        absWideVec out i = CpLink.oneTxFold (absKQ r) (absWideVec f) i) :=
  fold_loop1_spec f n r hf_len hn_lt hf_c hr_c n.val 0#usize
    (alloc.vec.Vec.with_capacity _ n) (by simp) (by rfl)
    (fun i hi => by simp [alloc.vec.Vec.with_capacity] at hi)
    (fun i hi => by simp [alloc.vec.Vec.with_capacity] at hi)

theorem emitted_final_sumcheck_rounds_fold_u_eq
    (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (n : Usize) (r : aspis_core.field.QM31)
    (hu_len : 2 * n.val ≤ u.val.length)
    (hn_lt : 2 * n.val < 2 ^ 32)
    (hu_c : AllCanonWide u.val) (hr_c : CanonQM31 r) :
    ∃ out,
      verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2 u n r
        (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n) 0#usize = ok out ∧
      out.val.length = n.val ∧
      AllCanonWide out.val ∧
      (∀ i < n.val,
        absWideVec out i = CpLink.oneTxFold (absKQ r) (absWideVec u) i) := by
  have heq : verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2 =
      verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 := by
    funext u n r next_u m
    unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2
      verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1
    congr 1
  rw [heq]
  exact emitted_final_sumcheck_rounds_fold_f_eq u n r hu_len hn_lt hu_c hr_c

/-! ## 6. Transcript `scalar_k` Totality + Full 6-Round `final_sumcheck_rounds` Equivalence -/

private theorem transcript_scalar_k_total
    {H : Type} (d : aspis_core.digest.Digest32 H)
    (hDigTotal : ∀ h parts, ∃ out, d.digest h parts = ok out)
    (t : transcript.Transcript H) (row : U8) (payload : Slice U8) :
    ∃ r t', transcript.Transcript.scalar_k d t row payload = ok (r, t') ∧ CanonQM31 r := by
  have habsorb : ∃ t1, transcript.Transcript.absorb d t row payload = ok t1 := by
    unfold transcript.Transcript.absorb
    simp only [Aeneas.Std.lift, bind_ok]
    obtain ⟨out, hout⟩ := hDigTotal t.hash _
    exact ⟨{ t with state := out }, by rw [hout, bind_ok]⟩
  obtain ⟨t1, ht1⟩ := habsorb
  have hblock : ∃ blk t2, transcript.Transcript.block d t row payload = ok (blk, t2) := by
    unfold transcript.Transcript.block
    rw [ht1, bind_ok]
    simp only [Aeneas.Std.lift, bind_ok]
    obtain ⟨blk, hblk⟩ := hDigTotal t1.hash _
    rw [hblk, bind_ok]
    obtain ⟨st2, hst2⟩ := hDigTotal t1.hash _
    rw [hst2, bind_ok]
    exact ⟨blk, { t1 with state := st2 }, rfl⟩
  obtain ⟨blk, t2, hblk⟩ := hblock
  obtain ⟨r, hr, hrc⟩ := Pin3Con.qm31_sample_total blk
  obtain ⟨we, hwe, _, _⟩ := ew_from_qm31_spec r hrc
  refine ⟨r, t2, ?_, hrc⟩
  unfold transcript.Transcript.scalar_k
  rw [hblk, bind_ok]
  change (do
    let out ← sampler.qm31_sample blk
    let i ← Aeneas.Std.lift (UScalar.cast .Usize row)
    let we ← aspis_core.field.wide_exact.WideExact.from_qm31 out
    trace.value 4#u16 i we
    ok (out, t2)) = ok (r, t2)
  unfold trace.value
  simp only [hr, hwe, Aeneas.Std.lift, bind_ok]

private theorem oneTxS0_congr {N : Nat} {f1 f2 u1 u2 : Nat → EW}
    (hf : ∀ i < 2 * N, f1 i = f2 i) (hu : ∀ i < 2 * N, u1 i = u2 i) :
    CpLink.oneTxS0 N f1 u1 = CpLink.oneTxS0 N f2 u2 := by
  unfold CpLink.oneTxS0
  apply Finset.sum_congr rfl
  intro m hm
  have hmlt : m < N := Finset.mem_range.mp hm
  rw [hf (2 * m) (by omega), hu (2 * m) (by omega)]

private theorem oneTxS1_congr {N : Nat} {f1 f2 u1 u2 : Nat → EW}
    (hf : ∀ i < 2 * N, f1 i = f2 i) (hu : ∀ i < 2 * N, u1 i = u2 i) :
    CpLink.oneTxS1 N f1 u1 = CpLink.oneTxS1 N f2 u2 := by
  unfold CpLink.oneTxS1
  apply Finset.sum_congr rfl
  intro m hm
  have hmlt : m < N := Finset.mem_range.mp hm
  rw [hf (2 * m + 1) (by omega), hu (2 * m + 1) (by omega)]

private theorem oneTxS2_congr {N : Nat} {f1 f2 u1 u2 : Nat → EW}
    (hf : ∀ i < 2 * N, f1 i = f2 i) (hu : ∀ i < 2 * N, u1 i = u2 i) :
    CpLink.oneTxS2 N f1 u1 = CpLink.oneTxS2 N f2 u2 := by
  unfold CpLink.oneTxS2
  apply Finset.sum_congr rfl
  intro m hm
  have hmlt : m < N := Finset.mem_range.mp hm
  rw [hf (2 * m) (by omega), hf (2 * m + 1) (by omega),
    hu (2 * m) (by omega), hu (2 * m + 1) (by omega)]

private theorem oneTxC2_congr {N : Nat} {f1 f2 u1 u2 : Nat → EW}
    (hf : ∀ i < 2 * N, f1 i = f2 i) (hu : ∀ i < 2 * N, u1 i = u2 i) :
    CpLink.oneTxC2 N f1 u1 = CpLink.oneTxC2 N f2 u2 := by
  unfold CpLink.oneTxC2
  rw [oneTxS0_congr hf hu, oneTxS1_congr hf hu, oneTxS2_congr hf hu]

private theorem oneTxSumcheckRounds_congr :
    ∀ (cs : List KQ) {f1 f2 u1 u2 : Nat → EW},
      (∀ i < 2 ^ cs.length, f1 i = f2 i) →
      (∀ i < 2 ^ cs.length, u1 i = u2 i) →
      CpLink.oneTxSumcheckRounds cs f1 u1 = CpLink.oneTxSumcheckRounds cs f2 u2
  | [], _, _, _, _, _, _ => rfl
  | r :: rs, f1, f2, u1, u2, hf, hu => by
    have hpow : 2 * 2 ^ rs.length = 2 ^ (r :: rs).length := by
      simp [List.length_cons, pow_succ, Nat.mul_comm]
    simp only [CpLink.oneTxSumcheckRounds, List.cons.injEq, Prod.mk.injEq, true_and]
    refine ⟨⟨oneTxS0_congr (fun i hi => hf i (by omega)) (fun i hi => hu i (by omega)),
             oneTxC2_congr (fun i hi => hf i (by omega)) (fun i hi => hu i (by omega))⟩, ?_⟩
    apply oneTxSumcheckRounds_congr rs
    · intro i hi
      unfold CpLink.oneTxFold
      rw [hf (2 * i) (by omega), hf (2 * i + 1) (by omega)]
    · intro i hi
      unfold CpLink.oneTxFold
      rw [hu (2 * i) (by omega), hu (2 * i + 1) (by omega)]

/-- Causal round-by-round specification of `final_sumcheck_rounds_loop1`:
for any remaining round count `k` (`b + k = 6`, `f.len = u.len = 2^k`, `out.len = 64 * b`),
emitted `final_sumcheck_rounds_loop1` returns `ok cert` of length `384`, drawing canonical
challenges `rs` (`rs.length = k`) via `Transcript.scalar_k` on rows `34 + b .. 39` from each
emitted 64-byte round message, and appending the exact `AspisR33.claimsPayload` bytes of
`CpLink.oneTxSumcheckRounds (rs.map absKQ) (absWideVec f) (absWideVec u)`. -/
private theorem final_sumcheck_rounds_loop1_spec
    {H : Type} (d : aspis_core.digest.Digest32 H)
    (hDigTotal : ∀ h parts, ∃ out, d.digest h parts = ok out) :
    ∀ k (b : Usize)
      (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (t : transcript.Transcript H)
      (u : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
      (out : alloc.vec.Vec U8)
      (hbk : b.val + k = 6)
      (hflen : f.val.length = 2 ^ k)
      (hulen : u.val.length = 2 ^ k)
      (houtlen : out.val.length = 64 * b.val)
      (hfc : AllCanonWide f.val)
      (huc : AllCanonWide u.val),
      ∃ (cert : alloc.vec.Vec U8) (rs : List aspis_core.field.QM31)
        (ts : List (transcript.Transcript H)),
        verifier.candidate.one_tx.final_sumcheck_rounds_loop1 d
          { start := b, «end» := 6#usize } f t u (Std.U32.wrapping_shl 1#u32 30#u32) out = ok cert ∧
        cert.val.length = 384 ∧
        rs.length = k ∧
        ts.length = k + 1 ∧
        ts.head? = some t ∧
        (∀ r ∈ rs, CanonQM31 r) ∧
        (∀ j (hj : j < k),
          ∃ (s4 : Slice U8) (r_j : aspis_core.field.QM31) (t_j t_j1 : transcript.Transcript H),
            rs[j]? = some r_j ∧
            ts[j]? = some t_j ∧
            ts[j + 1]? = some t_j1 ∧
            s4.val = (cert.val.drop (64 * (b.val + j))).take 64 ∧
            transcript.Transcript.scalar_k d t_j
              (U8.ofNatCore (34 + b.val + j) (by change 34 + b.val + j < 2 ^ 8; omega)) s4 =
              ok (r_j, t_j1)) ∧
        cert.val.map AspisRefine.codecByte =
          out.val.map AspisRefine.codecByte ++
            ((CpLink.oneTxSumcheckRounds (rs.map absKQ)
                (absWideVec f) (absWideVec u)).map
              (fun entry => AspisR33.claimsPayload entry.2.1 entry.2.2)).flatten := by
  intro k
  induction k with
  | zero =>
    intro b f t u out hbk hflen hulen houtlen hfc huc
    have hnext := wp_to_ok_r (core.iter.range.IteratorRange.next_Usize_none_spec
      { start := b, «end» := 6#usize } (by
        change b.val ≥ (6#usize : Usize).val; have : (6#usize : Usize).val = 6 := rfl; omega))
    obtain ⟨⟨opt, r'⟩, hr, hopt, _⟩ := hnext
    subst hopt
    refine ⟨out, [], [t], ?_, by omega, rfl, rfl, rfl, by simp, fun j hj => by omega, ?_⟩
    · unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1
      rw [loop_step_1_r]; dsimp only
      have hbody : verifier.candidate.one_tx.final_sumcheck_rounds_loop1.body d
          (Std.U32.wrapping_shl 1#u32 30#u32) { start := b, «end» := 6#usize } f t u out =
          ok (.done out) := by
        unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1.body
        rw [hr, bind_ok]; rfl
      rw [hbody, bind_ok]
    · simp [CpLink.oneTxSumcheckRounds]
  | succ k ih =>
    intro b f t u out hbk hflen hulen houtlen hfc huc
    have hblt : b.val < 6 := by omega
    have hnext := wp_to_ok_r (core.iter.range.IteratorRange.next_Usize_some_spec
      { start := b, «end» := 6#usize } (by
        change b.val < (6#usize : Usize).val; have : (6#usize : Usize).val = 6 := rfl; omega))
    obtain ⟨⟨opt, r'⟩, hr, hopt, hr's, hr'e⟩ := hnext
    subst hopt
    have hr's_nat : r'.start.val = b.val + 1 := by
      change r'.start.val = ({ start := b, «end» := 6#usize } : core.ops.range.Range Usize).start.val + 1 at hr's
      exact hr's
    have hr'_eq : r' = { start := r'.start, «end» := 6#usize } := by
      cases r'; simp only [core.ops.range.Range.mk.injEq, true_and]; exact hr'e
    have hpow_le : 2 ^ (k + 1) ≤ 64 := by
      calc 2 ^ (k + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 64 := by decide
    obtain ⟨n, hn_div, hn_val⟩ := usize_div_two_r (alloc.vec.Vec.len f)
    have hn_eq : n.val = 2 ^ k := by
      have hfl : (alloc.vec.Vec.len f).val = f.val.length := rfl
      rw [hn_val, hfl, hflen, pow_succ]; omega
    obtain ⟨s0, s1, s2, hs012, cs0, cs1, cs2, es0, es1, es2⟩ :=
      emitted_final_sumcheck_rounds_loop1_loop0_eq f u n (by omega) (by omega) (by omega) hfc huc
    obtain ⟨we, hwe, cwe, ewe⟩ := ew_sub_spec s2 s1 cs2 cs1
    obtain ⟨we1, hwe1, cwe1, ewe1⟩ := ew_sub_spec we s1 cwe cs1
    obtain ⟨we2, hwe2, cwe2, ewe2⟩ := ew_add_spec we1 s0 cwe1 cs0
    obtain ⟨c2, hc2, cc2, ec2⟩ := ew_mul_half_spec we2 cwe2
    have ec2' : absEW c2 = CpLink.oneTxC2 n.val (absWideVec f) (absWideVec u) := by
      rw [ec2, ewe2, ewe1, ewe, es0, es1, es2, CpLink.oneTxC2]
    obtain ⟨a0, ha0, ha0_mod⟩ := pa_wide_to_le_bytes_refines s0 cs0
    obtain ⟨a1, ha1, ha1_mod⟩ := pa_wide_to_le_bytes_refines c2 cc2
    have ha0_len : a0.val.length = 32 := by have := a0.property; scalar_tac
    have ha1_len : a1.val.length = 32 := by have := a1.property; scalar_tac
    obtain ⟨out1, hout1, hout1v⟩ := vec_extend_from_slice_u8_r out (Array.to_slice a0) (by
      simp only [Array.to_slice, Slice.from_val, ha0_len]; omega)
    obtain ⟨out2, hout2, hout2v⟩ := vec_extend_from_slice_u8_r out1 (Array.to_slice a1) (by
      simp only [Array.to_slice, Slice.from_val, hout1v, List.length_append, ha0_len, ha1_len]; omega)
    have hout2_val : out2.val = out.val ++ (a0.val ++ a1.val) := by
      rw [hout2v, hout1v]; simp [Array.to_slice, Slice.from_val, List.append_assoc]
    have hout2_len : out2.val.length = 64 * b.val + 64 := by
      rw [hout2_val, List.length_append, List.length_append, houtlen, ha0_len, ha1_len]
    have hi2_val : (UScalar.cast .U8 b).val = b.val := by
      rw [UScalar.cast_val_eq]
      change b.val % 256 = b.val
      exact Nat.mod_eq_of_lt (by omega)
    have hi3_eq : Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND (UScalar.cast .U8 b) =
        U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega) := by
      apply UScalar.eq_of_val_eq
      have hrow : verifier.candidate.one_tx.ROW_ROUND.val = 34 := by
        unfold verifier.candidate.one_tx.ROW_ROUND; rfl
      change (verifier.candidate.one_tx.ROW_ROUND.val + (UScalar.cast .U8 b).val) % 2 ^ 8 = 34 + b.val
      rw [hrow, hi2_val]; exact Nat.mod_eq_of_lt (by omega)
    have hi4_val : (Std.Usize.wrapping_mul 64#usize b).val = 64 * b.val := by
      have h64 : (64#usize : Usize).val = 64 := rfl
      have h := PlatformWord.usize_wrapping_mul_val 64#usize b (by rw [h64]; omega)
      rw [h64] at h; exact h
    have hi6_val : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize b) 64#usize).val =
        64 * b.val + 64 := by
      have h64 : (64#usize : Usize).val = 64 := rfl
      have h := PlatformWord.usize_wrapping_add_val (Std.Usize.wrapping_mul 64#usize b) 64#usize
        (by rw [hi4_val, h64]; omega)
      rw [hi4_val, h64] at h; exact h
    obtain ⟨s4, hs4, hs4v⟩ := vec_slice_range_u8_r out2
      (Std.Usize.wrapping_mul 64#usize b)
      (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 64#usize b) 64#usize)
      (by omega) (by omega)
    have hs4_val : s4.val = a0.val ++ a1.val := by
      have hsub : 64 * b.val + 64 - 64 * b.val = 64 := by omega
      have hlen64 : (a0.val ++ a1.val).length = 64 := by rw [List.length_append, ha0_len, ha1_len]
      rw [hs4v, hi4_val, hi6_val, hsub, hout2_val, ← houtlen, List.drop_left, ← hlen64, List.take_length]
    obtain ⟨r_b, t1, hsk, hrc_b⟩ := transcript_scalar_k_total d hDigTotal t
      (U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega)) s4
    obtain ⟨nf, hnf, hnf_len, hnf_c, hnf_v⟩ :=
      emitted_final_sumcheck_rounds_fold_f_eq f n r_b (by omega) (by omega) hfc hrc_b
    obtain ⟨nu, hnu, hnu_len, hnu_c, hnu_v⟩ :=
      emitted_final_sumcheck_rounds_fold_u_eq u n r_b (by omega) (by omega) huc hrc_b
    obtain ⟨cert, rs_tail, ts_tail, hrec, hcert_len, hrs_len, hts_len, hts_head, hrs_c, hsk_tail, hcert_mod⟩ :=
      ih r'.start nf t1 nu out2 (by omega) (by omega) (by omega) (by omega) hnf_c hnu_c
    have hcert_prefix : cert.val.take out2.val.length = out2.val := by
      have hmap_take := congrArg (List.take out2.val.length) hcert_mod
      rw [← List.map_take, List.take_left' (by rw [List.length_map])] at hmap_take
      have hinj : Function.Injective AspisRefine.codecByte := by
        intro x y hxy
        apply UScalar.eq_of_val_eq
        exact congrArg Fin.val hxy
      exact List.map_injective_iff.mpr hinj hmap_take
    have hs4_in_cert : (cert.val.drop (64 * b.val)).take 64 = s4.val := by
      have htake_drop : (cert.val.drop (64 * b.val)).take 64 =
          ((cert.val.take (64 * b.val + 64)).drop (64 * b.val)).take 64 := by
        rw [List.drop_take, List.take_take]
        have : min 64 (64 * b.val + 64 - 64 * b.val) = 64 := by omega
        rw [this]
      rw [htake_drop, ← hout2_len, hcert_prefix, hout2_val, ← houtlen, List.drop_left]
      have hlen64 : (a0.val ++ a1.val).length = 64 := by rw [List.length_append, ha0_len, ha1_len]
      rw [← hlen64, List.take_length, hs4_val]
    have hrounds_fold :
        CpLink.oneTxSumcheckRounds (rs_tail.map absKQ) (absWideVec nf) (absWideVec nu) =
        CpLink.oneTxSumcheckRounds (rs_tail.map absKQ)
          (CpLink.oneTxFold (absKQ r_b) (absWideVec f))
          (CpLink.oneTxFold (absKQ r_b) (absWideVec u)) := by
      apply oneTxSumcheckRounds_congr
      · intro i hi
        rw [List.length_map, hrs_len] at hi
        exact hnf_v i (by omega)
      · intro i hi
        rw [List.length_map, hrs_len] at hi
        exact hnu_v i (by omega)
    refine ⟨cert, r_b :: rs_tail, t :: ts_tail, ?_, hcert_len, by simp [hrs_len], by simp [hts_len],
      rfl, ?_, ?_, ?_⟩
    · unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1
      rw [loop_step_1_r]; dsimp only
      have hbody : verifier.candidate.one_tx.final_sumcheck_rounds_loop1.body d
          (Std.U32.wrapping_shl 1#u32 30#u32) { start := b, «end» := 6#usize } f t u out =
          ok (.cont (r', nf, t1, nu, out2)) := by
        unfold verifier.candidate.one_tx.final_sumcheck_rounds_loop1.body
        rw [hr, bind_ok]
        change (do
          let n' ← alloc.vec.Vec.len f / 2#usize
          let (s0', s1', s2') ←
            verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop0
              { start := 0#usize, «end» := n' } f u
              aspis_core.field.wide_exact.WideExact.ZERO
              aspis_core.field.wide_exact.WideExact.ZERO
              aspis_core.field.wide_exact.WideExact.ZERO
          let we ← aspis_core.field.wide_exact.WideExact.sub s2' s1'
          let we1 ← aspis_core.field.wide_exact.WideExact.sub we s1'
          let we2 ← aspis_core.field.wide_exact.WideExact.add we1 s0'
          let c2' ← aspis_core.field.wide_exact.WideExact.mul_m31 we2 (Std.U32.wrapping_shl 1#u32 30#u32)
          let a ← aspis_core.field.wide_exact.WideExact.to_le_bytes s0'
          let s ← lift (Array.to_slice a)
          let out1' ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
          let a1 ← aspis_core.field.wide_exact.WideExact.to_le_bytes c2'
          let s3 ← lift (Array.to_slice a1)
          let out2' ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1' s3
          let i2 ← lift (UScalar.cast .U8 b)
          let i3 ← lift (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND i2)
          let i4 ← lift (Std.Usize.wrapping_mul 64#usize b)
          let i5 ← lift (Std.Usize.wrapping_mul 64#usize b)
          let i6 ← lift (Std.Usize.wrapping_add i5 64#usize)
          let s4' ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out2' { start := i4, «end» := i6 }
          let (r_b', t1') ← transcript.Transcript.scalar_k d t i3 s4'
          let next_f := alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n'
          let next_f1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n' r_b' next_f 0#usize
          let next_u := alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n'
          let next_u1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2 u n' r_b' next_u 0#usize
          ok (ControlFlow.cont (r', next_f1, t1', next_u1, out2'))) = ok (.cont (r', nf, t1, nu, out2))
        rw [hn_div, bind_ok, hs012, bind_ok]
        change (do
          let we ← aspis_core.field.wide_exact.WideExact.sub s2 s1
          let we1 ← aspis_core.field.wide_exact.WideExact.sub we s1
          let we2 ← aspis_core.field.wide_exact.WideExact.add we1 s0
          let c2' ← aspis_core.field.wide_exact.WideExact.mul_m31 we2 (Std.U32.wrapping_shl 1#u32 30#u32)
          let a ← aspis_core.field.wide_exact.WideExact.to_le_bytes s0
          let s ← lift (Array.to_slice a)
          let out1' ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
          let a1 ← aspis_core.field.wide_exact.WideExact.to_le_bytes c2'
          let s3 ← lift (Array.to_slice a1)
          let out2' ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1' s3
          let i2 ← lift (UScalar.cast .U8 b)
          let i3 ← lift (Std.U8.wrapping_add verifier.candidate.one_tx.ROW_ROUND i2)
          let i4 ← lift (Std.Usize.wrapping_mul 64#usize b)
          let i5 ← lift (Std.Usize.wrapping_mul 64#usize b)
          let i6 ← lift (Std.Usize.wrapping_add i5 64#usize)
          let s4' ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out2' { start := i4, «end» := i6 }
          let (r_b', t1') ← transcript.Transcript.scalar_k d t i3 s4'
          let next_f := alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n
          let next_f1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n r_b' next_f 0#usize
          let next_u := alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n
          let next_u1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2 u n r_b' next_u 0#usize
          ok (ControlFlow.cont (r', next_f1, t1', next_u1, out2'))) = ok (.cont (r', nf, t1, nu, out2))
        simp only [hwe, hwe1, hwe2, hc2, ha0, hout1, ha1, hout2, hi3_eq, hs4, hsk,
          Aeneas.Std.lift, bind_ok]
        change (do
          let next_f := alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n
          let next_f1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop1 f n r_b next_f 0#usize
          let next_u := alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact n
          let next_u1 ← verifier.candidate.one_tx.final_sumcheck_rounds_loop1_loop2 u n r_b next_u 0#usize
          ok (ControlFlow.cont (r', next_f1, t1, next_u1, out2))) = ok (.cont (r', nf, t1, nu, out2))
        simp only [hnf, hnu, bind_ok]
      rw [hbody, bind_ok, hr'_eq]
      exact hrec
    · intro r hr_mem
      rcases List.mem_cons.mp hr_mem with rfl | htail
      · exact hrc_b
      · exact hrs_c r htail
    · intro j hj
      cases j with
      | zero =>
        have hts0 : ts_tail[0]? = some t1 := by
          cases ts_tail with
          | nil => simp at hts_len
          | cons hd tl =>
            simp only [List.head?_cons, Option.some.injEq] at hts_head
            simpa using hts_head
        refine ⟨s4, r_b, t, t1, rfl, rfl, hts0, ?_, ?_⟩
        · simpa using hs4_in_cert.symm
        · simpa using hsk
      | succ j' =>
        obtain ⟨s4', r_j', tj, tj1, hrj', htj, htj1, hs4'v, hsk'⟩ := hsk_tail j' (by omega)
        refine ⟨s4', r_j', tj, tj1, hrj', htj, htj1, ?_, ?_⟩
        · rw [hs4'v, hr's_nat]; congr 2; omega
        · convert hsk' using 2
          apply UScalar.eq_of_val_eq
          change 34 + b.val + (j' + 1) = 34 + r'.start.val + j'
          omega
    · rw [hcert_mod, hout2_val, List.map_append, List.map_append, ha0_mod, ha1_mod,
        List.append_assoc, ← claimsPayload_eq_append, hrounds_fold]
      simp only [List.map_cons, CpLink.oneTxSumcheckRounds, List.length_map, hrs_len,
        List.flatten_cons, es0, ec2', hn_eq]

/-- Length of `oneTxSumcheckRounds` equals the challenge list length. -/
theorem oneTxSumcheckRounds_length (l : List KQ) (f u : ℕ → EW) :
    (CpLink.oneTxSumcheckRounds l f u).length = l.length := by
  induction l generalizing f u with
  | nil => rfl
  | cons _ tl ih => simp [CpLink.oneTxSumcheckRounds, ih]

/-- Length of G32's 6-round `roundsFrom` equals 6. -/
theorem roundsFrom_ofFn_length (cs : Fin 6 → KQ) (f u : ℕ → EW) :
    (AspisRefine.HonestFinalRowsW5.roundsFrom (List.ofFn cs) f u).length = 6 := by
  rw [← CpLink.oneTxSumcheckRounds_eq_roundsFrom, oneTxSumcheckRounds_length, List.length_ofFn]

/-- Extract the 6 `(s0, c2)` certificate pairs from a length-6 round list. -/
def roundsCertPairs (R : List (KQ × EW × EW)) (hR : R.length = 6) :
    Fin 6 → AspisRefine.HonestCertificate.Pair :=
  fun i => let r := R[i.val]'(by omega); (r.2.1, r.2.2)

private theorem flatten_claimsPayload_eq_certificate (R : List (KQ × EW × EW)) (hR : R.length = 6) :
    (R.map (fun entry => AspisR33.claimsPayload entry.2.1 entry.2.2)).flatten =
      AspisRefine.HonestCertificate.certificate (roundsCertPairs R hR) := by
  unfold AspisRefine.HonestCertificate.certificate AspisRefine.HonestCertificate.payload roundsCertPairs
  congr 1
  apply List.ext_getElem
  · rw [List.length_map, List.length_ofFn, hR]
  · intro i hi hj
    rw [List.getElem_map, List.getElem_ofFn]

/-- **Emitted `one_tx::final_sumcheck_rounds` = G32 `HonestCertificate.certificate`** (100% 32-bit unconditional).

For any total `Digest32 H` oracle and canonical 64-element inputs `(f, relation, query)` and
`(claim, rhs2)`, the actual emitted `ProverAspis.verifier.candidate.one_tx.final_sumcheck_rounds`
unconditionally succeeds with a 384-byte certificate whose bytes equal G32's
`AspisRefine.HonestCertificate.certificate` for `HonestFinalRowsW5.roundsFrom` driven by the exact
causal transcript challenges drawn on rows `33..39`. -/
theorem emitted_final_sumcheck_rounds_eq_g32
    {H : Type} (d : aspis_core.digest.Digest32 H)
    (hDigTotal : ∀ h parts, ∃ out, d.digest h parts = ok out)
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (relation : Slice aspis_core.field.wide_exact.WideExact)
    (query : Slice aspis_core.field.QM31)
    (hash : H)
    (hclaim_c : CanonWide claim) (hrhs2_c : CanonWide rhs2)
    (hf_len : f.val.length = 64) (hrel_len : relation.val.length = 64) (hq_len : query.val.length = 64)
    (hf_c : AllCanonWide f.val) (hrel_c : AllCanonWide relation.val) (hq_c : AllCanonQM31 query.val) :
    ∃ (cert : alloc.vec.Vec U8)
      (cb : Array U8 64#usize)
      (lambda : aspis_core.field.QM31)
      (t1 : transcript.Transcript H)
      (cs : Fin 6 → aspis_core.field.QM31)
      (ts : Fin 7 → transcript.Transcript H)
      (rounds : List (KQ × EW × EW))
      (hR : rounds.length = 6),
      verifier.candidate.one_tx.final_sumcheck_rounds d p claim rhs2 f relation query hash = ok cert ∧
      cert.val.length = 384 ∧
      cb.val.map AspisRefine.codecByte =
        AspisR33.claimsPayload (absEW claim) (absEW rhs2) ∧
      transcript.Transcript.scalar_k d { state := p.state, hash } 33#u8 (Array.to_slice cb) =
        ok (lambda, t1) ∧
      CanonQM31 lambda ∧
      ts 0 = t1 ∧
      (∀ i : Fin 6, CanonQM31 (cs i)) ∧
      (∀ i : Fin 6, ∃ s4 : Slice U8,
        s4.val = (cert.val.drop (64 * i.val)).take 64 ∧
        transcript.Transcript.scalar_k d (ts i.castSucc)
          (U8.ofNatCore (34 + i.val) (by change 34 + i.val < 2 ^ 8; omega)) s4 =
          ok (cs i, ts i.succ)) ∧
      rounds = AspisRefine.HonestFinalRowsW5.roundsFrom
        (List.ofFn (fun i : Fin 6 => absKQ (cs i))) (absWideVec f)
        (fun j => absWideSlice relation j +
          AspisR1.LiteralOpeningView.eK (absQM31Slice query j * absKQ lambda)) ∧
      cert.val.map AspisRefine.codecByte =
        AspisRefine.HonestCertificate.certificate (roundsCertPairs rounds hR) ∧
      AspisRefine.CompleteV2.Arith.HonestRounds AspisR1.LiteralOpeningView.eK rounds (absWideVec f)
        (fun j => absWideSlice relation j +
          AspisR1.LiteralOpeningView.eK (absQM31Slice query j * absKQ lambda)) := by
  obtain ⟨cb, hcb, hcb_mod⟩ := pa_claims_bytes_refines claim rhs2 hclaim_c hrhs2_c
  obtain ⟨lambda, t1, hsk33, hlam_c⟩ :=
    transcript_scalar_k_total d hDigTotal { state := p.state, hash } 33#u8 (Array.to_slice cb)
  obtain ⟨u1, hu1, hu1_len, hu1_c, hu1_v⟩ :=
    emitted_final_sumcheck_rounds_loop0_eq relation query lambda hrel_len hq_len hrel_c hq_c hlam_c
  obtain ⟨cert, rs, tsL, hloop1, hcert_len, hrs_len, hts_len, hts_head, hrs_c, hsk_all, hcert_mod⟩ :=
    final_sumcheck_rounds_loop1_spec d hDigTotal 6 0#usize f t1 u1 (alloc.vec.Vec.new U8)
      (by rfl) (by simpa using hf_len) (by simpa using hu1_len) (by simp [alloc.vec.Vec.new]) hf_c hu1_c
  let cs : Fin 6 → aspis_core.field.QM31 := fun i => rs[i.val]'(by omega)
  let ts : Fin 7 → transcript.Transcript H := fun i => tsL[i.val]'(by omega)
  let rounds : List (KQ × EW × EW) :=
    CpLink.oneTxSumcheckRounds (rs.map absKQ) (absWideVec f) (absWideVec u1)
  have hR : rounds.length = 6 := by
    simp only [rounds, oneTxSumcheckRounds_length, List.length_map, hrs_len]
  have hcs_list : List.ofFn cs = rs := by
    apply List.ext_getElem
    · simp [hrs_len]
    · intro i hi hj; simp only [List.getElem_ofFn, cs]
  have hts0 : ts 0 = t1 := by
    cases tsL with
    | nil => simp at hts_len
    | cons hd tl =>
      simp only [List.head?_cons, Option.some.injEq] at hts_head
      simpa [ts] using hts_head
  have hcsK_list : List.ofFn (fun i : Fin 6 => absKQ (cs i)) = rs.map absKQ := by
    rw [← hcs_list, List.map_ofFn]; rfl
  have hu1_eq_u0 : ∀ i < 2 ^ (rs.map absKQ).length,
      absWideVec u1 i =
        absWideSlice relation i +
          AspisR1.LiteralOpeningView.eK (absQM31Slice query i * absKQ lambda) := by
    intro i hi
    rw [List.length_map, hrs_len] at hi
    exact hu1_v i (by simpa using hi)
  have hrounds_eq :
      rounds = AspisRefine.HonestFinalRowsW5.roundsFrom
        (List.ofFn (fun i : Fin 6 => absKQ (cs i))) (absWideVec f)
        (fun j => absWideSlice relation j +
          AspisR1.LiteralOpeningView.eK (absQM31Slice query j * absKQ lambda)) := by
    dsimp only [rounds]
    rw [oneTxSumcheckRounds_congr (rs.map absKQ) (fun _ _ => rfl) hu1_eq_u0,
      ← hcsK_list, CpLink.oneTxSumcheckRounds_eq_roundsFrom]
  refine ⟨cert, cb, lambda, t1, cs, ts, rounds, hR, ?_, hcert_len, hcb_mod, hsk33, hlam_c, hts0,
    fun i => hrs_c (cs i) (List.getElem_mem _), ?_, hrounds_eq, ?_, ?_⟩
  · unfold verifier.candidate.one_tx.final_sumcheck_rounds
      transcript.Transcript.resume verifier.candidate.one_tx.ROW_CLAIMS
    rw [bind_ok, hcb, bind_ok, Aeneas.Std.lift, bind_ok]
    change (do
      let (lambda', t1') ←
        transcript.Transcript.scalar_k d { state := p.state, hash := hash } 33#u8 (Array.to_slice cb)
      let u1' ← verifier.candidate.one_tx.final_sumcheck_rounds_loop0 relation query lambda'
        (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact 64#usize) 0#usize
      let i ← lift (Std.U32.wrapping_shl 1#u32 30#u32)
      verifier.candidate.one_tx.final_sumcheck_rounds_loop1 d
        { start := 0#usize, «end» := 6#usize } f t1' u1' i (alloc.vec.Vec.new Std.U8)) = ok cert
    rw [hsk33, bind_ok]
    change (do
      let u1' ← verifier.candidate.one_tx.final_sumcheck_rounds_loop0 relation query lambda
        (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact 64#usize) 0#usize
      let i ← lift (Std.U32.wrapping_shl 1#u32 30#u32)
      verifier.candidate.one_tx.final_sumcheck_rounds_loop1 d
        { start := 0#usize, «end» := 6#usize } f t1 u1' i (alloc.vec.Vec.new Std.U8)) = ok cert
    simp only [hu1, hloop1, Aeneas.Std.lift, bind_ok]
  · intro i
    obtain ⟨s4, r_j, t_j, t_j1, hrj, htj, htj1, hs4v, hskj⟩ := hsk_all i.val i.isLt
    have hrj_eq : r_j = cs i := by
      have : rs[i.val]? = some (cs i) := List.getElem?_eq_getElem (by omega)
      rw [this, Option.some.injEq] at hrj; exact hrj.symm
    have htj_eq : t_j = ts i.castSucc := by
      have : tsL[i.val]? = some (ts i.castSucc) := List.getElem?_eq_getElem (by omega)
      rw [this, Option.some.injEq] at htj; exact htj.symm
    have htj1_eq : t_j1 = ts i.succ := by
      have : tsL[i.val + 1]? = some (ts i.succ) := List.getElem?_eq_getElem (by omega)
      rw [this, Option.some.injEq] at htj1; exact htj1.symm
    refine ⟨s4, ?_, ?_⟩
    · simpa using hs4v
    · have h0 : (0#usize : Usize).val = 0 := rfl
      have hrow_eq : U8.ofNatCore (34 + (0#usize : Usize).val + i.val)
          (by change 34 + (0#usize : Usize).val + i.val < 2 ^ 8; rw [h0]; omega) =
          U8.ofNatCore (34 + i.val) (by change 34 + i.val < 2 ^ 8; omega) := by
        apply UScalar.eq_of_val_eq; rfl
      rw [hrow_eq, hrj_eq, htj_eq, htj1_eq] at hskj
      exact hskj
  · rw [hcert_mod]
    have hnil : (alloc.vec.Vec.new U8).val.map AspisRefine.codecByte = [] := rfl
    rw [hnil, List.nil_append]
    exact flatten_claimsPayload_eq_certificate rounds hR
  · rw [hrounds_eq]
    exact AspisRefine.HonestFinalRowsW5.roundsFrom_honest _ _ _

#print axioms pa_wide_to_le_bytes_eq_x1
#print axioms pa_claims_bytes_eq_x1
#print axioms pa_wide_to_le_bytes_refines
#print axioms pa_claims_bytes_refines
#print axioms emitted_final_sumcheck_rounds_loop0_eq
#print axioms emitted_final_sumcheck_rounds_loop1_loop0_eq
#print axioms emitted_final_sumcheck_rounds_fold_f_eq
#print axioms emitted_final_sumcheck_rounds_fold_u_eq
#print axioms emitted_final_sumcheck_rounds_eq_g32

end CpLink
end
