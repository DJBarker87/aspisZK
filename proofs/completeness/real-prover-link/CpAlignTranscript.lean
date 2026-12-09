import PlatformWord
import AspisHonestConcreteFullCompleteG32
import CpAlignEmittedBase

/-!
# CpAlign Part 2(b) Stage 2: Transcript Frames, Challenge Samplers, and Refusal Alignment (`CpAlignTranscript`)

Proves the EXACT mathematical identity of every transcript oracle frame, every challenge sampler,
and the row-31 query scanner between PVSim (`PVSim.Semantic`, `PVSim.Causal`) and G32
(`AspisRefine.HonestCausalProgsW17`, `AspisRefine.HonestConcreteFullG32`):

1. **Exact oracle frame address identities** (`frameAddress = frameAddressNode AspisRR.RoundKS23.node`):
   - Public init (`.start r0`), semantic rows 0..26 (`.semantic`), opening reseed (`.openingStart 2`),
     opening rows 27..32 (`.opening`), squeeze (`.challenge`), and advance (`.advance`).
2. **Exact rank & all-5 challenge sampler identities** (for EVERY 32-byte state `s : State`):
   - `semantic_rank_eq_blockRank`: `Semantic.rank s = (R0C.ModuloField.blockRank s).val`.
   - `q4OfQM31Exact_semChal_eq_semantic_sample`: rows 0..26 & 32 (`lambda`, `chi`, `later[0..12]`,
     `alpha[0..9]`, raw circle params `t0, t1`, `rho`).
   - `e5OfWideExact_gamma_eq_gammaSample5`: row 27 (`gamma`).
   - `e5OfWideExact_ordinary_eq_ordinarySample5`: rows 28, 29, 30 (`kappa`, `alpha0`, `alpha1`).
   - `queryWords5_eq_samplerWords` & `scanPairs5_eq_scanOut`: row 31 (22-query scanner: identical
     accepted/exhausted verdict, identical 22 query positions, identical post-query state `s32`!).
3. **Row-by-row step alignment**:
   - `row0_step_eq`: given ONLY `pub_PV = pub_G32` and `r0_PV = r0_G32`, `lambda_PV = lam_G32`
     and post-row-0 state matches identically.
   - `plainSemRow_step_eq` (rows 1..25), `reseedSemRow26_eq` (row 26 + reseed),
     `plainOpenRow_step_eq` (rows 27..30, 32), `queryRow31Prog_eq_queryAnswers5` (row 31).
4. **Refusal guard transport**:
   - `not_refusedEarlyGuards_of_chEarly_eq` (Checks 5 & 6),
   - `not_refusedPostQueryGuards_of_chFull_eq` (Checks 9, 10, 11),
   - `queryRow31Prog_eq_queryAnswers5` (Check 8).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open scoped BigOperators
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisRefine AspisRefine.CompleteV2 AspisRefine.HonestTranscriptW5
open AspisRefine.HonestFieldsW5 AspisRefine.HonestFinalRowsW5
open AspisRefine.HonestProviderW15
open AspisRefine.HonestCausalProgsW17 AspisRefine.HonestConcreteFullG32
open PVSim PVSim.Semantic PVSim.Causal

attribute [local instance] Classical.propDecidable

private abbrev P31 : Nat := AspisCircleGroupOrder.P
private theorem P31_eq : P31 = 2147483647 := rfl
private theorem P31_pos : 0 < P31 := by decide
private theorem P31_pow4_pos : 0 < P31 ^ 4 := Nat.pow_pos P31_pos
private theorem P31_pow8_pos : 0 < P31 ^ 8 := Nat.pow_pos P31_pos
private theorem P31_pow8_sub1_pos : 0 < P31 ^ 8 - 1 := by
  have h1 : 1 < P31 := by decide
  have h2 : 1 < P31 ^ 8 := one_lt_pow₀ h1 (by omega)
  omega

/-! ## 1. Exact Oracle Frame Address Identities -/

theorem frameAddress_start_eq (pub : AspisRR.Public) (r0 : State) :
    frameAddress pub (.start r0) =
      frameAddressNode AspisRR.RoundKS23.node pub (.start r0) := rfl

theorem frameAddress_semantic_eq (pub : AspisRR.Public) (st : State) (i : Nat)
    (tag : Fin 256) (p : Bytes) :
    frameAddress pub (.semantic st i tag p) =
      frameAddressNode AspisRR.RoundKS23.node pub (.semantic st i tag p) := rfl

theorem frameAddress_challenge_eq (pub : AspisRR.Public) (s : State) :
    frameAddress pub (.challenge s) =
      frameAddressNode AspisRR.RoundKS23.node pub (.challenge s) := rfl

theorem frameAddress_advance_eq (pub : AspisRR.Public) (s : State) :
    frameAddress pub (.advance s) =
      frameAddressNode AspisRR.RoundKS23.node pub (.advance s) := rfl

private theorem opening_domain_utf8 :
    "UNPROVED:R1:PRIVATE-SALTED:P3".toUTF8.toList =
      ([85, 78, 80, 82, 79, 86, 69, 68, 58, 82, 49, 58, 80, 82, 73, 86, 65, 84, 69, 45,
        83, 65, 76, 84, 69, 68, 58, 80, 51] : List UInt8) := by
  have size : "UNPROVED:R1:PRIVATE-SALTED:P3".toUTF8.size = 29 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false])
  decide

theorem openingStart_address_eq (pub : AspisRR.Public) (v : Fin 256) (s : State) :
    (OpeningFrame5.start v s).address =
      frameAddressNode AspisRR.RoundKS23.node pub (.openingStart v s) := by
  simp only [OpeningFrame5.address, frameAddressNode, frameAddress,
    AspisR1.RawTranscriptFrameBytes.reseed]
  congr 1
  congr 1
  simp only [PVSim.Prelude.ascii, opening_domain_utf8]
  decide

theorem openingAbsorb_address_eq (pub : AspisRR.Public) (s : State) (r : Nat) (p : Bytes) :
    (OpeningFrame5.absorb s r p).address =
      frameAddressNode AspisRR.RoundKS23.node pub (.opening s r p) := by
  have hle : PVSim.Prelude.le p.length 4 = AspisR1.RawTranscriptFrameBytes.lengthBytes p.length := by
    simp [PVSim.Prelude.le, AspisR1.RawTranscriptFrameBytes.lengthBytes, List.range_succ]
  simp only [OpeningFrame5.address, frameAddressNode, frameAddress,
    AspisRR.Fixed.openingAbsorbAddress, AspisR1.RawTranscriptFrameBytes.absorb, hle,
    List.append_assoc]
  rfl

theorem openingSqueeze_address_eq (pub : AspisRR.Public) (s : State) :
    (OpeningFrame5.squeeze s).address =
      frameAddressNode AspisRR.RoundKS23.node pub (.challenge s) := rfl

theorem openingAdvance_address_eq (pub : AspisRR.Public) (s : State) :
    (OpeningFrame5.advance s).address =
      frameAddressNode AspisRR.RoundKS23.node pub (.advance s) := rfl

/-! ## 2. Exact Rank & All-5 Challenge Sampler Identities -/

private theorem foldr_base256 (f : Nat → Nat) :
    ∀ n, (List.range n).foldr (fun i acc => f i + 256 * acc) 0 =
      ∑ i : Fin n, f i.val * 256 ^ i.val
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
      have hlin : ∀ (l : List Nat) (c : Nat),
          l.foldr (fun i acc => f i + 256 * acc) c =
            l.foldr (fun i acc => f i + 256 * acc) 0 + 256 ^ l.length * c := by
        intro l
        induction l with
        | nil => intro c; simp
        | cons x xs ih =>
          intro c
          rw [List.foldr_cons, List.foldr_cons, ih c, List.length_cons]
          ring
      rw [hlin (List.range n) (f n + 256 * 0), List.length_range, foldr_base256 f n,
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_zero, Nat.add_zero]
      ring

theorem semantic_rank_eq_blockRank (s : State) :
    Semantic.rank s = (R0C.ModuloField.blockRank s).val := by
  rw [R0C.ModuloField.blockRank_value]
  unfold Semantic.rank
  rw [foldr_base256 (fun i => (s ⟨i % 32, Nat.mod_lt _ (by omega)⟩).val) 32]
  apply Finset.sum_congr rfl
  intro i _
  have hfin : (⟨i.val % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hfin]

private theorem finFunctionFinEquiv_symm_digit {n k : Nat} (hk : 0 < k)
    (x : Fin (k ^ n)) (i : Fin n) :
    (finFunctionFinEquiv.symm x i).val = (x.val / k ^ i.val) % k := by
  set f : Fin n → Fin k := finFunctionFinEquiv.symm x
  have hx : x.val = ∑ j : Fin n, (f j).val * k ^ j.val := by
    have h1 := Equiv.apply_symm_apply finFunctionFinEquiv x
    have h2 := congrArg Fin.val h1
    rw [finFunctionFinEquiv_apply] at h2
    exact h2.symm
  have hsplit : ∀ (m : Nat) (g : Fin m → Fin k) (j : Fin m),
      (∑ t : Fin m, (g t).val * k ^ t.val) / k ^ j.val % k = (g j).val := by
    intro m
    induction m with
    | zero => intro g j; exact Fin.elim0 j
    | succ m ih =>
      intro g j
      rw [Fin.sum_univ_succ]
      have hfactor : ∑ t : Fin m, (g t.succ).val * k ^ t.succ.val =
          k * ∑ t : Fin m, (g t.succ).val * k ^ t.val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp only [Fin.val_succ, pow_succ']
        ring
      simp only [Fin.val_zero, pow_zero, Nat.mul_one]
      rw [hfactor]
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (g 0).isLt]
      · intro j'
        simp only [Fin.val_succ, pow_succ']
        rw [← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (g 0).isLt, Nat.zero_add]
        exact ih (fun t => g t.succ) j'
  rw [hx]
  exact (hsplit n f i).symm

private theorem mod_pow_div_mod (r p n i : Nat) (hp : 0 < p) (hi : i < n) :
    ((r % p ^ n) / p ^ i) % p = (r / p ^ i) % p := by
  have hpow : p ^ n = p ^ i * p * p ^ (n - i - 1) := by
    rw [← pow_succ, ← pow_add]
    congr 1; omega
  have h1 : r = r % p ^ n + p ^ n * (r / p ^ n) := (Nat.mod_add_div r (p ^ n)).symm
  have hmul : p ^ n * (r / p ^ n) =
      p ^ i * (p * (p ^ (n - i - 1) * (r / p ^ n))) := by
    rw [hpow]; ring
  have h2 : r / p ^ i = (r % p ^ n) / p ^ i + p * (p ^ (n - i - 1) * (r / p ^ n)) := by
    conv_lhs => rw [h1, hmul]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hp)]
  rw [h2, Nat.add_mul_mod_self_left]

private theorem decode4_coords (a b c d : Nat)
    (ha : a < P31) (hb : b < P31) (hc : c < P31) (hd : d < P31) :
    let q := AspisV8R19.SamplerFieldDecode.decode4 a b c d
    q.re.re.val = a ∧ q.re.im.val = b ∧ q.im.re.val = c ∧ q.im.im.val = d := by
  dsimp only [AspisV8R19.SamplerFieldDecode.decode4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ZMod.val_natCast_of_lt ha)
  · exact (ZMod.val_natCast_of_lt hb)
  · exact (ZMod.val_natCast_of_lt hc)
  · exact (ZMod.val_natCast_of_lt hd)

/-- **Semantic / circle / rho challenge equality (rows 0..26 and 32)**:
`q4OfQM31Exact (PayloadW10.unlift (semChal s)) = Semantic.sample s` for EVERY `s : State`. -/
theorem q4OfQM31Exact_semChal_eq_semantic_sample (s : State) :
    q4OfQM31Exact (PayloadW10.unlift (R0P.SemSource.semChal s)) = Semantic.sample s := by
  have hunlift : PayloadW10.unlift (R0P.SemSource.semChal s) = R0P.SemSource.qm31Sample s := by
    unfold R0P.SemSource.semChal
    exact PayloadW10.unlift_lift (R0P.SemSource.qm31Sample s)
  rw [hunlift]
  set x : Fin (P31 ^ 4) := R0C.ModuloCounting.reduce P31_pow4_pos (R0C.ModuloField.blockRank s)
  set f : Fin 4 → Fin P31 := finFunctionFinEquiv.symm x
  have hqm : R0P.SemSource.qm31Sample s =
      AspisV8R19.SamplerFieldDecode.decode4 (f 0).val (f 1).val (f 2).val (f 3).val := rfl
  rw [hqm]
  have hx_val : x.val = (R0C.ModuloField.blockRank s).val % P31 ^ 4 := rfl
  have hf : ∀ i : Fin 4, (f i).val = (Semantic.rank s / P31 ^ i.val) % P31 := by
    intro i
    rw [finFunctionFinEquiv_symm_digit P31_pos x i, hx_val, ← semantic_rank_eq_blockRank s]
    exact mod_pow_div_mod (Semantic.rank s) P31 4 i.val P31_pos i.isLt
  have hdec := decode4_coords (f 0).val (f 1).val (f 2).val (f 3).val
    (f 0).isLt (f 1).isLt (f 2).isLt (f 3).isLt
  funext i
  fin_cases i <;> apply Fin.ext
  · exact hdec.1.trans (hf 0)
  · exact hdec.2.1.trans (hf 1)
  · exact hdec.2.2.1.trans (hf 2)
  · exact hdec.2.2.2.trans (hf 3)

/-- **Opening ordinary challenge equality (rows 28, 29, 30: `kappa`, `alpha0`, `alpha1`)**:
`e5OfWideExact (R0C.ModuloField.ordinary s) = ordinarySample5 s` for EVERY `s : State`. -/
theorem e5OfWideExact_ordinary_eq_ordinarySample5 (s : State) :
    e5OfWideExact (R0C.ModuloField.ordinary s) = ordinarySample5 s := by
  set x : Fin (P31 ^ 8) := R0C.ModuloCounting.reduce P31_pow8_pos (R0C.ModuloField.blockRank s)
  set f : Fin 8 → Fin P31 := finFunctionFinEquiv.symm x
  have hord : R0C.ModuloField.ordinary s =
      ⟨AspisV8R19.SamplerFieldDecode.decode4 (f 0).val (f 1).val (f 2).val (f 3).val,
       AspisV8R19.SamplerFieldDecode.decode4 (f 4).val (f 5).val (f 6).val (f 7).val⟩ := rfl
  rw [hord]
  have hx_val : x.val = (R0C.ModuloField.blockRank s).val % P31 ^ 8 := rfl
  have hf : ∀ i : Fin 8, (f i).val = (Semantic.rank s / P31 ^ i.val) % P31 := by
    intro i
    rw [finFunctionFinEquiv_symm_digit P31_pos x i, hx_val, ← semantic_rank_eq_blockRank s]
    exact mod_pow_div_mod (Semantic.rank s) P31 8 i.val P31_pos i.isLt
  have hdecL := decode4_coords (f 0).val (f 1).val (f 2).val (f 3).val
    (f 0).isLt (f 1).isLt (f 2).isLt (f 3).isLt
  have hdecR := decode4_coords (f 4).val (f 5).val (f 6).val (f 7).val
    (f 4).isLt (f 5).isLt (f 6).isLt (f 7).isLt
  funext i
  fin_cases i <;> apply Fin.ext
  · exact hdecL.1.trans (hf 0)
  · exact hdecL.2.1.trans (hf 1)
  · exact hdecL.2.2.1.trans (hf 2)
  · exact hdecL.2.2.2.trans (hf 3)
  · exact hdecR.1.trans (hf 4)
  · exact hdecR.2.1.trans (hf 5)
  · exact hdecR.2.2.1.trans (hf 6)
  · exact hdecR.2.2.2.trans (hf 7)

/-- **Opening `gamma` challenge equality (row 27)**:
`e5OfWideExact (R0C.ModuloField.gamma s) = gammaSample5 s` for EVERY `s : State`. -/
theorem e5OfWideExact_gamma_eq_gammaSample5 (s : State) :
    e5OfWideExact (R0C.ModuloField.gamma s) = gammaSample5 s := by
  set y : Fin (P31 ^ 8 - 1) := R0C.ModuloCounting.reduce P31_pow8_sub1_pos (R0C.ModuloField.blockRank s)
  set x : Fin (P31 ^ 8) := ⟨y.val + 1, by have := y.isLt; have := P31_pow8_pos; omega⟩
  set f : Fin 8 → Fin P31 := finFunctionFinEquiv.symm x
  have hgam : R0C.ModuloField.gamma s =
      ⟨AspisV8R19.SamplerFieldDecode.decode4 (f 0).val (f 1).val (f 2).val (f 3).val,
       AspisV8R19.SamplerFieldDecode.decode4 (f 4).val (f 5).val (f 6).val (f 7).val⟩ := rfl
  rw [hgam]
  have hx_val : x.val = Semantic.rank s % (P31 ^ 8 - 1) + 1 := by
    rw [semantic_rank_eq_blockRank s]; rfl
  have hf : ∀ i : Fin 8, (f i).val = ((Semantic.rank s % (P31 ^ 8 - 1) + 1) / P31 ^ i.val) % P31 := by
    intro i
    rw [finFunctionFinEquiv_symm_digit P31_pos x i, hx_val]
  have hdecL := decode4_coords (f 0).val (f 1).val (f 2).val (f 3).val
    (f 0).isLt (f 1).isLt (f 2).isLt (f 3).isLt
  have hdecR := decode4_coords (f 4).val (f 5).val (f 6).val (f 7).val
    (f 4).isLt (f 5).isLt (f 6).isLt (f 7).isLt
  funext i
  fin_cases i <;> apply Fin.ext
  · exact hdecL.1.trans (hf 0)
  · exact hdecL.2.1.trans (hf 1)
  · exact hdecL.2.2.1.trans (hf 2)
  · exact hdecL.2.2.2.trans (hf 3)
  · exact hdecR.1.trans (hf 4)
  · exact hdecR.2.1.trans (hf 5)
  · exact hdecR.2.2.1.trans (hf 6)
  · exact hdecR.2.2.2.trans (hf 7)

/-! ## 3. Exact Row-31 Query Scanner Equivalence (`scanPairs5 = Q22.scanOut`) -/

/-- Group a 32-byte little-endian integer into 8 little-endian 32-bit words. -/
private theorem rank_eq_sum_words (s : State) :
    Semantic.rank s = ∑ j : Fin 8, AspisV8R19.SamplerWords.word s j * (2 ^ 32) ^ j.val := by
  rw [semantic_rank_eq_blockRank s, R0C.ModuloField.blockRank_value]
  have hbij : ∑ i : Fin 32, (s i).val * 256 ^ i.val =
      ∑ j : Fin 8, ∑ k : Fin 4, (s ⟨4 * j.val + k.val, by omega⟩).val * 256 ^ (4 * j.val + k.val) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (i : Fin 32) _ => (⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by
        simp only [Prod.mk.injEq, Fin.ext_iff] at h
        exact Fin.ext (by omega))
      (fun p _ => ⟨⟨4 * p.1.val + p.2.val, by omega⟩, Finset.mem_univ _, by
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega⟩)
      (fun i _ => by
        have hmul : 4 * (i.val / 4) + i.val % 4 = i.val := by omega
        have hfin : (⟨4 * (i.val / 4) + i.val % 4, by omega⟩ : Fin 32) = i := Fin.ext hmul
        rw [hfin, hmul])
  rw [hbij]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_four]
  unfold AspisV8R19.SamplerWords.word
  have h232 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  have hbase : 256 ^ (4 * j.val) = (2 ^ 32) ^ j.val := by rw [pow_mul, h232]
  set B : Nat := (2 ^ 32) ^ j.val
  have p0 : 256 ^ (4 * j.val + 0) = B := by rw [Nat.add_zero, hbase]
  have p1 : 256 ^ (4 * j.val + 1) = 256 * B := by rw [pow_succ, hbase, Nat.mul_comm]
  have p2 : 256 ^ (4 * j.val + 2) = 65536 * B := by
    rw [pow_add, hbase, show (256 : Nat) ^ 2 = 65536 by decide, Nat.mul_comm]
  have p3 : 256 ^ (4 * j.val + 3) = 16777216 * B := by
    rw [pow_add, hbase, show (256 : Nat) ^ 3 = 16777216 by decide, Nat.mul_comm]
  change (s ⟨4 * j.val + 0, _⟩).val * 256 ^ (4 * j.val + 0) +
         (s ⟨4 * j.val + 1, _⟩).val * 256 ^ (4 * j.val + 1) +
         (s ⟨4 * j.val + 2, _⟩).val * 256 ^ (4 * j.val + 2) +
         (s ⟨4 * j.val + 3, _⟩).val * 256 ^ (4 * j.val + 3) = _
  rw [p0, p1, p2, p3]
  have h0 : (⟨4 * j.val + 0, by omega⟩ : Fin 32) = ⟨4 * j.val, by omega⟩ := Fin.ext (Nat.add_zero _)
  rw [h0]
  ring

private theorem sum_base_div_mod {B : Nat} (hB : 0 < B) :
    ∀ (m : Nat) (g : Fin m → Nat), (∀ i, g i < B) →
      ∀ j : Fin m, (∑ i : Fin m, g i * B ^ i.val) / B ^ j.val % B = g j
  | 0, _, _, j => Fin.elim0 j
  | m + 1, g, hlt, j => by
      rw [Fin.sum_univ_succ]
      have hfactor : ∑ i : Fin m, g i.succ * B ^ i.succ.val =
          B * ∑ i : Fin m, g i.succ * B ^ i.val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.val_succ, pow_succ']
        ring
      simp only [Fin.val_zero, pow_zero, Nat.mul_one]
      rw [hfactor]
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt 0)]
      · intro j'
        simp only [Fin.val_succ, pow_succ']
        rw [← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hlt 0), Nat.zero_add]
        exact sum_base_div_mod hB m (fun i => g i.succ) (fun i => hlt i.succ) j'

private theorem rank_div_pow256_mod (s : State) (j : Fin 8) :
    (Semantic.rank s / 2 ^ (32 * j.val)) % 2 ^ 18 =
      AspisV8R19.SamplerWords.masked 18 (AspisV8R19.SamplerWords.word s j) := by
  rw [AspisV8R19.SamplerWords.masked_eq_mod, rank_eq_sum_words s, pow_mul]
  have hw := sum_base_div_mod (B := 2 ^ 32) (by decide) 8
    (fun k => AspisV8R19.SamplerWords.word s k)
    (fun k => AspisV8R19.SamplerWords.word_bound s k) j
  rw [← hw]
  exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))).symm

theorem queryWords5_eq_samplerWords (s : State) :
    queryWords5 s = AspisV8R19.SamplerWords.words 18 s := by
  apply List.ext_getElem
  · simp [queryWords5, AspisV8R19.SamplerWords.words]
  · intro i h1 h2
    simp only [queryWords5, AspisV8R19.SamplerWords.words, List.getElem_map, List.getElem_range,
      List.getElem_ofFn]
    exact rank_div_pow256_mod s ⟨i, by simp [queryWords5] at h1; exact h1⟩

private theorem scanWords5_eq_q22_scan :
    ∀ (ws : List Nat) (qs : List Nat) (draws : Nat),
      draws + ws.length ≤ 64 →
      (AspisV8R19.Q22WordScan.scan ⟨qs, draws⟩ ws).1.accepted = (scanWords5 ws qs).1 ∧
      (AspisV8R19.Q22WordScan.scan ⟨qs, draws⟩ ws).2 = (scanWords5 ws qs).2 ∧
      ((scanWords5 ws qs).2 = false →
        (AspisV8R19.Q22WordScan.scan ⟨qs, draws⟩ ws).1.draws = draws + ws.length)
  | [], qs, draws, _ => by simp [AspisV8R19.Q22WordScan.scan, scanWords5]
  | w :: ws, qs, draws, hcap => by
      simp only [List.length_cons] at hcap
      have hdne : draws ≠ 64 := by omega
      by_cases h22 : qs.length = 22
      · simp [AspisV8R19.Q22WordScan.scan, scanWords5, h22]
      · simp only [AspisV8R19.Q22WordScan.scan, h22, hdne, or_self, ↓reduceIte,
          scanWords5, AspisV8R19.Q22WordScan.keep]
        have ih := scanWords5_eq_q22_scan ws (if w ∈ qs then qs else qs ++ [w]) (draws + 1) (by omega)
        refine ⟨ih.1, ih.2.1, fun hf => ?_⟩
        rw [ih.2.2 hf, List.length_cons]
        omega

private theorem scanPairs5_eq_scanOut_aux :
    ∀ (n : Nat) (ps : List Pair5) (qs : List Nat) (draws : Nat) (last : State),
      ps.length = n → draws + 8 * n ≤ 64 →
      let bs := ps.map Pair5.squeezed
      let xs := ps.map Pair5.advanced
      let r := R0C.V3.Q22.scanOut n ⟨qs, draws⟩ bs xs last
      match scanPairs5 ps qs last with
      | .accepted out st => r = (.ok out, st)
      | .exhausted out => r.1 = .error out.length
  | 0, [], qs, draws, last, _, _ => by
      dsimp only [scanPairs5, R0C.V3.Q22.scanOut, AspisV8R19.Q22WordScan.finish]
      by_cases h22 : qs.length = 22 <;> simp [h22]
  | 0, _ :: _, _, _, _, hlen, _ => by simp at hlen
  | n + 1, [], _, _, _, hlen, _ => by simp at hlen
  | n + 1, p :: ps, qs, draws, last, hlen, hcap => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hdlt : draws < 64 := by omega
      have hws : (AspisV8R19.SamplerWords.words 18 p.squeezed).length = 8 :=
        AspisV8R19.SamplerWords.words_length 18 p.squeezed
      have hsc := scanWords5_eq_q22_scan (AspisV8R19.SamplerWords.words 18 p.squeezed) qs draws (by omega)
      rw [← queryWords5_eq_samplerWords p.squeezed] at hsc
      simp only [List.map_cons, scanPairs5, R0C.V3.Q22.scanOut, ite_eq_left hdlt,
        ← queryWords5_eq_samplerWords p.squeezed]
      by_cases hstop : (scanWords5 (queryWords5 p.squeezed) qs).2 = true
      · have hstop2 : (AspisV8R19.Q22WordScan.scan ⟨qs, draws⟩ (queryWords5 p.squeezed)).2 = true :=
          hsc.2.1.trans hstop
        have hlen22 : (scanWords5 (queryWords5 p.squeezed) qs).1.length = 22 := by
          have haux : ∀ (ws : List Nat) (acc : List Nat),
              (scanWords5 ws acc).2 = true → (scanWords5 ws acc).1.length = 22 := by
            intro ws
            induction ws with
            | nil => intro acc h; simp [scanWords5] at h
            | cons w rest ihw =>
              intro acc h
              unfold scanWords5 at h ⊢
              by_cases ha : acc.length = 22
              · simp [ha]
              · simp only [ite_eq_right ha] at h ⊢; exact ihw _ h
          exact haux _ _ hstop
        simp only [hstop, hstop2, ↓reduceIte, AspisV8R19.Q22WordScan.finish, hsc.1, hlen22]
      · have hstop_f : (scanWords5 (queryWords5 p.squeezed) qs).2 = false :=
          Bool.eq_false_iff.mpr hstop
        have hstop2 : (AspisV8R19.Q22WordScan.scan ⟨qs, draws⟩ (queryWords5 p.squeezed)).2 = false :=
          hsc.2.1.trans hstop_f
        simp only [hstop_f, hstop2, Bool.false_eq_true, ↓reduceIte]
        have hd' : (AspisV8R19.Q22WordScan.scan ⟨qs, draws⟩ (queryWords5 p.squeezed)).1 =
            ⟨(scanWords5 (queryWords5 p.squeezed) qs).1, draws + 8⟩ := by
          cases hq : AspisV8R19.Q22WordScan.scan ⟨qs, draws⟩ (queryWords5 p.squeezed) with
          | mk st b =>
            cases st with
            | mk acc dr =>
              have h1 := hsc.1; have h2 := hsc.2.2 hstop_f
              simp only [hq] at h1 h2
              rw [queryWords5_eq_samplerWords, hws] at h2
              simp [h1, h2]
        rw [hd']
        exact scanPairs5_eq_scanOut_aux n ps (scanWords5 (queryWords5 p.squeezed) qs).1
          (draws + 8) p.advanced hlen (by omega)

private theorem queryChainProg_eq_pairsAnswers5 (pub : AspisRR.Public) (H : Bytes → State) :
    ∀ (n : Nat) (u : State) (bs xs : List State),
      let r := (eval H (queryChainProg AspisRR.RoundKS23.node pub n u bs xs)).2
      r.1 = bs ++ (pairsAnswers5 H n u).map Pair5.squeezed ∧
      r.2.1 = xs ++ (pairsAnswers5 H n u).map Pair5.advanced
  | 0, _, bs, xs => by simp [queryChainProg, pairsAnswers5, eval]
  | n + 1, u, bs, xs => by
      dsimp only [queryChainProg, pairsAnswers5]
      simp only [eval_bind, askFrameNode_eval, eval, List.map_cons]
      have hsq : frameAddressNode AspisRR.RoundKS23.node pub (.challenge u) =
          (OpeningFrame5.squeeze u).address := rfl
      have hadv : frameAddressNode AspisRR.RoundKS23.node pub (.advance u) =
          (OpeningFrame5.advance u).address := rfl
      rw [hsq, hadv]
      have ih := queryChainProg_eq_pairsAnswers5 pub H n
        (H (OpeningFrame5.advance u).address)
        (bs ++ [H (OpeningFrame5.squeeze u).address])
        (xs ++ [H (OpeningFrame5.advance u).address])
      simp only [List.append_assoc, List.singleton_append] at ih
      exact ih

/-- **Exact row-31 equivalence (`queryRow31Prog = queryAnswers5`)**:
On identical input state `s31` and payload `p31`, G32's `queryRow31Prog` and PVSim's `queryAnswers5`
agree on accepted/exhausted verdict, all 22 query positions, and the post-query state `s32`! -/
theorem queryRow31Prog_eq_queryAnswers5 (pub : AspisRR.Public) (H : Bytes → State)
    (s31 : State) (p31 : Bytes) :
    let qPV := queryAnswers5 H s31 p31
    let ch31 := (eval H (queryRow31Prog AspisRR.RoundKS23.node pub s31 p31)).2.1
    match qPV.outcome with
    | .accepted qs s32 =>
        ch31 = UnifiedSampler.liftQuery (.ok qs, s32) ∧
        ¬ RefusedRow31Sampler ch31 ∧
        ch31.2 = s32
    | .exhausted _ =>
        RefusedRow31Sampler ch31 := by
  dsimp only [queryRow31Prog, queryAnswers5, QueryReceipt5.outcome]
  simp only [eval_bind, askFrameNode_eval, eval]
  rw [← openingAbsorb_address_eq pub s31 31 p31]
  set u := H (OpeningFrame5.absorb s31 31 p31).address
  have hch := queryChainProg_eq_pairsAnswers5 pub H 8 u [] []
  simp only [List.nil_append] at hch
  rw [hch.1, hch.2]
  have hscan := scanPairs5_eq_scanOut_aux 8 (pairsAnswers5 H 8 u) [] 0 u
    (pairsAnswers5_length H 8 u) (by omega)
  dsimp only at hscan
  cases ho : scanPairs5 (pairsAnswers5 H 8 u) [] u with
  | accepted qs s32 =>
    rw [ho] at hscan
    dsimp only [R0C.V3.Q22.q0] at hscan ⊢
    rw [hscan]
    refine ⟨rfl, ?_, rfl⟩
    unfold RefusedRow31Sampler CompleteV2Row8.Row31Refused UnifiedSampler.liftQuery
    simp
  | exhausted qs =>
    rw [ho] at hscan
    dsimp only [R0C.V3.Q22.q0] at hscan ⊢
    unfold RefusedRow31Sampler CompleteV2Row8.Row31Refused UnifiedSampler.liftQuery
    cases hr : R0C.V3.Q22.scanOut 8 { accepted := [], draws := 0 }
        ((pairsAnswers5 H 8 u).map Pair5.squeezed)
        ((pairsAnswers5 H 8 u).map Pair5.advanced) u with
    | mk res st =>
      rw [hr] at hscan
      dsimp only at hscan
      rw [hscan]
      simp

/-! ## 4. Row-by-Row Transcript Step Alignment (Rows 0..32) -/

/-- **Row 0 (`lambda`)**: Given identical `pub` and C1 root `r0`, PVSim's `Semantic.step ... 0 0 []`
and G32's `row0Prog` produce the EXACT same post-row-0 state and the EXACT same challenge `lambda`. -/
theorem row0_step_eq (pub : AspisRR.Public) (H : Bytes → State) (r0 : State) :
    let s0 := H (frameAddress pub (.start r0))
    let z0 := Semantic.step pub H s0 0 0 []
    let ch0 := (eval H (row0Prog AspisRR.RoundKS23.node pub r0)).2.1
    z0.state = ch0.2 ∧
    z0.value = q4OfQM31Exact (PayloadW10.unlift (chalVal ch0)) := by
  dsimp only [row0Prog, Semantic.step]
  simp only [eval_bind, askFrameNode_eval, eval, TranscriptView.liftChallenge,
    SelectedTranscriptParams.params_sigma, SelectedChallengeMap.sigma, chalVal]
  refine ⟨rfl, ?_⟩
  exact (q4OfQM31Exact_semChal_eq_semantic_sample _).symm

/-- **Plain semantic row `i` (`1 ≤ i ≤ 25`)**: Given identical input state `st`, tag, and payload,
PVSim's `Semantic.step` and G32's `plainSemRowProg` produce the EXACT same post-row state and
challenge `Q4`. -/
theorem plainSemRow_step_eq (pub : AspisRR.Public) (H : Bytes → State)
    (st : State) (i : Nat) (hi : i ≤ 25) (tag : Fin 256) (p : Bytes) :
    let z := Semantic.step pub H st i tag p
    let ch := (eval H (plainSemRowProg AspisRR.RoundKS23.node pub st i tag p)).2.1
    z.state = ch.2 ∧
    z.value = q4OfQM31Exact (PayloadW10.unlift (chalVal ch)) := by
  have h27 : i ≠ 27 := by omega
  have hopen : ¬ (i = 28 ∨ i = 29 ∨ i = 30) := by omega
  have h31 : i ≠ 31 := by omega
  dsimp only [plainSemRowProg, Semantic.step]
  simp only [eval_bind, askFrameNode_eval, eval, TranscriptView.liftChallenge,
    SelectedTranscriptParams.params_sigma, SelectedChallengeMap.sigma,
    ite_eq_right h27, ite_eq_right hopen, ite_eq_right h31, chalVal]
  refine ⟨rfl, ?_⟩
  exact (q4OfQM31Exact_semChal_eq_semantic_sample _).symm

/-- **Row 26 (reseeded circle row)**: Given `pub.tag = 2`, identical input state `st`, tag, and
payload, PVSim's `Semantic.step` + `OpeningFrame5.start 2` reseed produces the EXACT same
post-reseed opening start state and raw row-26 challenge as G32's `reseedSemRowProg`. -/
theorem reseedSemRow26_eq (pub : AspisRR.Public) (htag : pub.tag = 2) (H : Bytes → State)
    (st : State) (tag : Fin 256) (p : Bytes) :
    let z := Semantic.step pub H st 26 tag p
    let sOpen := H (OpeningFrame5.start 2 z.state).address
    let ch := (eval H (reseedSemRowProg AspisRR.RoundKS23.node pub st tag p)).2.1
    sOpen = ch.2 ∧
    z.value = q4OfQM31Exact (PayloadW10.unlift (chalVal ch)) := by
  dsimp only [reseedSemRowProg, Semantic.step]
  simp only [eval_bind, askFrameNode_eval, eval, TranscriptView.liftChallenge,
    SelectedTranscriptParams.params_sigma, SelectedChallengeMap.sigma, chalVal, htag]
  refine ⟨?_, ?_⟩
  · exact congrArg H (openingStart_address_eq pub 2 _)
  · exact (q4OfQM31Exact_semChal_eq_semantic_sample _).symm

/-- **Opening rows 27, 28, 29, 30, 32**: Given identical input state `st` and payload `p`,
PVSim's `blockAnswers5` and G32's `plainOpenRowProg` produce the EXACT same post-row state
and exact challenge (`gamma` at 27, `ordinary` at 28/29/30, `rho` at 32). -/
theorem plainOpenRow_step_eq (pub : AspisRR.Public) (H : Bytes → State)
    (st : State) (i : Nat) (p : Bytes) :
    let b := blockAnswers5 H st i p
    let ch := (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st i p)).2.1
    b.advanced = ch.2 ∧
    (i = 27 → gammaSample5 b.squeezed = e5OfWideExact (chalVal ch)) ∧
    ((i = 28 ∨ i = 29 ∨ i = 30) → ordinarySample5 b.squeezed = e5OfWideExact (chalVal ch)) ∧
    (i = 32 → Semantic.sample b.squeezed = q4OfQM31Exact (PayloadW10.unlift (chalVal ch))) := by
  dsimp only [plainOpenRowProg, blockAnswers5]
  simp only [eval_bind, askFrameNode_eval, eval, TranscriptView.liftChallenge,
    SelectedTranscriptParams.params_sigma, SelectedChallengeMap.sigma, chalVal]
  rw [← openingAbsorb_address_eq pub st i p, ← openingSqueeze_address_eq pub,
    ← openingAdvance_address_eq pub]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro rfl; exact (e5OfWideExact_gamma_eq_gammaSample5 _).symm
  · intro hi
    rcases hi with rfl | rfl | rfl <;> exact (e5OfWideExact_ordinary_eq_ordinarySample5 _).symm
  · rintro rfl; exact (q4OfQM31Exact_semChal_eq_semantic_sample _).symm

/-! ## 5. Guard & Refusal Transport (Checks 5, 6, 9, 10, 11) -/

theorem not_refusedEarlyGuards_of_chEarly_eq
    (P25 : LiteralTranscript.Prefix) (chPV : PublicChallenges7)
    (hch : chEarlyOfPrefix P25 = chPV)
    (he16 : PTOP.GuardModel.early16 (ManySpend.Quick.realIssued chPV))
    (hes : PTOP.GuardModel.earlySearch (ManySpend.Quick.realIssued chPV)) :
    ¬ RefusedTraceGuardEarly16 P25 ∧ ¬ RefusedRoundGuard3 P25 := by
  constructor
  · unfold RefusedTraceGuardEarly16 RefusedTraceGuardEarly16Gen realGuardSuite
    dsimp only
    rw [hch, decide_eq_true he16]
    decide
  · unfold RefusedRoundGuard3 RefusedRoundGuard3Gen realGuardSuite
    dsimp only
    rw [hch, decide_eq_true hes]
    decide

theorem not_refusedPostQueryGuards_of_chFull_eq
    (P33 : LiteralTranscript.Prefix) (q : Fin 22 → Fin 262144) (chPV : PublicChallenges7)
    (hch : chFullOfPrefix P33 q = chPV)
    (htg : ManySpend.Quick.realModelTraceGuard chPV = true)
    (hg4 : ManySpend.Quick.realModelGuard4 chPV = true)
    (hnd : ManySpend.Quick.realModelNonDegenerateCheck chPV = true) :
    ¬ RefusedTraceGuard P33 q ∧ ¬ RefusedGuard4 P33 q ∧ ¬ RefusedNonDegenerateCheck P33 q := by
  refine ⟨?_, ?_, ?_⟩
  · unfold RefusedTraceGuard RefusedTraceGuardGen realGuardSuite
    dsimp only; rw [hch, htg]; decide
  · unfold RefusedGuard4 RefusedGuard4Gen realGuardSuite
    dsimp only; rw [hch, hg4]; decide
  · unfold RefusedNonDegenerateCheck RefusedNonDegenerateCheckGen realGuardSuite
    dsimp only; rw [hch, hnd]; decide

end CpAlign
end
