import iff.ForwardExport
import rev.TopReverse
import rev.RevParents
import StdSemantics

/-!
# Reverse Completeness + Oracle Trace Containment (`iff.ReverseContains`)

Proves that whenever `Rev.WireAcceptance` holds on a trace `t` satisfying `TraceSound H t`,
`OrderedStates t Q`, and `Uncontested basisF t Q` (along with the common caller and allocation
premises), NOT ONLY does the translated verifier return `Result.ok (.Ok ())`
(`Rev.verifier_ok_of_wire`), BUT ALSO every single SHA-256 request in `Requests pub o b s H`
is already present in `t` with digest `value (H k)` (`TraceContains t (value ∘ H) (Requests pub o b s H)`).
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Iff

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-! ### 1. Basic `TraceSound` containment helpers -/

private theorem mem_trace_of_lookup_eq_some {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {k : Bytes} {d : RO.Digest} (h : t.lookup k = some d) :
    (k, value (H k)) ∈ t := by
  have hmem := mem_of_lookup_eq_some h
  rwa [ht k d hmem] at hmem

private theorem mem_trace_of_lookup_isSome {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {k : Bytes} (h : (t.lookup k).isSome) :
    (k, value (H k)) ∈ t := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  exact mem_trace_of_lookup_eq_some ht hd

private theorem mem_trace_of_presentHash {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {d : RO.Digest} {tag : Bytes}
    (h : presentHash t d tag = true) :
    (octets d ++ tag, value (H (octets d ++ tag))) ∈ t :=
  mem_trace_of_lookup_isSome ht h

private theorem first_eq_stop_val {H : Bytes → Block} {d : Block} {ku c : U8}
    {pt : QuinticCirclePoint} {s : Fin 16}
    (hf : First H d ku 0 c pt)
    (hmiss : ∀ n < s.val, parameter H d ku n ∈ m) (hgood : parameter H d ku s.val ∉ m) :
    c.val = s.val := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hf.2.2.2.1 (hmiss c.val hlt)
  · exact hgood (hf.2.2.1 s.val (Nat.zero_le _) hgt)

private theorem blocks_logged_exact_rev (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (k : ℕ) (hi : iter.val + k = 8) (hd : draws.val + 8 * k = 64) (ok : Good a n) :
    ∃ u v p,
      Returns H (Observed.TranscriptF5_queries_loop0 s a n draws buf old d iter)
        (u, v, afterBlocks H p d) (queryCalls H p d) ∧
      Good u v ∧ p ≤ k ∧ (0 < k → 0 < p) ∧
      (∀ j < p - 1, ∃ S, readWords (8 * j + 7) (outputs H p d) (seen a n).toFinset = some S ∧ S.card < 21) ∧
      (p < k → ∃ S, readWords (8 * (p - 1) + 7) (outputs H p d) (seen a n).toFinset = some S ∧ S.card = 21) := by
  induction k generalizing a n draws iter buf old d with
  | zero =>
    have e : iter = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst iter
    refine ⟨a, n, 0, ?_, ok, le_rfl, by simp, by simp, by simp⟩
    unfold Observed.TranscriptF5_queries_loop0
    apply returns_done h
    simp only [Observed.TranscriptF5_queries_loop0_body, lt_self_iff_false, ↓reduceIte,
      returns_pure, afterBlocks, queryCalls, and_self]
  | succ k ih =>
    have live : iter.val < 8 := by omega
    obtain ⟨u, v, w, stop, run, g, post, scan, _, S0, hS0, hS0card⟩ :=
      Rev.words_loop_stop_spec (H (suffix d 1)) a n draws 0#usize 8 ok (by omega) (by simp) (by decide)
    obtain ⟨buf', step⟩ := block_requests H h s a n draws iter buf old d live u v w stop run
    unfold Observed.TranscriptF5_queries_loop0
    cases stop with
    | true =>
      refine ⟨u, v, 1, returns_done h _ _ step, g, by omega, by omega, by simp, fun _ => ?_⟩
      refine ⟨S0, ?_, hS0card⟩
      simp only [Nat.sub_self, mul_zero, zero_add, outputs, List.append_nil]
      have htake : ∀ {m' : ℕ} (xs : List U32) (ss : Finset U32), readWords m' xs ss = readWords m' (xs.take m') ss := by
        intro m' xs ss; unfold readWords; congr 1; funext i; exact (List.getElem?_take_of_lt i.isLt).symm
      rw [htake, show (words (H (suffix d 1)) 0#usize 8).take 7 = words (H (suffix d 1)) 0#usize 7 by
        simp only [words, List.take_succ_cons, List.take_zero]]
      exact hS0
    | false =>
      have eq : w.val = draws.val + 8 := post
      have next : (inc iter).val = iter.val + 1 := next_val iter 8#usize live
      obtain ⟨a', n', p, e, g', le, hpos_k, hbef, hat⟩ :=
        ih u v w (inc iter) buf' (H (suffix d 1)) (H (suffix d 2)) (by omega) (by omega) g
      refine ⟨a', n', p + 1, ?_, g', by omega, by omega, ?_, ?_⟩
      · change Returns _ _ _ ([suffix d 1, suffix d 2] ++ queryCalls H p (H (suffix d 2)))
        exact returns_cont h _ _ step e
      · intro j hj
        cases j with
        | zero =>
          refine ⟨S0, ?_, hS0card⟩
          simp only [mul_zero, zero_add, outputs]
          have htake : ∀ {m' : ℕ} (xs : List U32) (ss : Finset U32), readWords m' xs ss = readWords m' (xs.take m') ss := by
            intro m' xs ss; unfold readWords; congr 1; funext i; exact (List.getElem?_take_of_lt i.isLt).symm
          rw [htake, List.take_append_of_le_length (by rw [word_length]; decide),
            show (words (H (suffix d 1)) 0#usize 8).take 7 = words (H (suffix d 1)) 0#usize 7 by
              simp only [words, List.take_succ_cons, List.take_zero]]
          exact hS0
        | succ j' =>
          have hpk : 0 < k := by omega
          have hp0 : 0 < p := hpos_k hpk
          obtain ⟨Sj, hSj, hSjcard⟩ := hbef j' (by omega)
          refine ⟨Sj, ?_, hSjcard⟩
          rw [show 8 * (j' + 1) + 7 = 8 + (8 * j' + 7) by omega, outputs, scan]
          exact hSj
      · intro hlt
        have hpk : 0 < k := by omega
        have hp0 : 0 < p := hpos_k hpk
        obtain ⟨Sp, hSp, hSpcard⟩ := hat (by omega)
        refine ⟨Sp, ?_, hSpcard⟩
        rw [show 8 * (p + 1 - 1) + 7 = 8 + (8 * (p - 1) + 7) by omega, outputs, scan]
        exact hSp

private theorem partial_scan_prefix_map_rev {k : ℕ} (hk : k ≤ 64) (H : Bytes → Block) (p : ℕ) (d : Block) :
    readWords k (outputs H p d) ∅ =
      (Partial.scan k
        (fun i : Fin k => Partial.unpack (fun j : Fin 8 => probeBlock H p d j.val) ⟨i.val, by omega⟩)
        ∅).map (Finset.map lineIndex) := by
  have hm := scan_map lineIndex k
    (fun i : Fin k => Partial.unpack (fun j : Fin 8 => probeBlock H p d j.val) ⟨i.val, by omega⟩) ∅
  rw [Finset.map_empty] at hm
  rw [← hm, readWords]
  congr 1; funext i
  exact unpack_position H p d ⟨i.val, by omega⟩

/-! ### 2. Containment of ordinary, pair, affine, retry, and scan rows -/

private theorem ordinary_step_in_trace {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {b : Script Q} {x claims : Bytes} {stops : Stops}
    {r : ℕ} (h27 : r ≠ 27) (h30 : r ≠ 30) (h32 : r ≠ 32) (h33 : r ≠ 33) (h34 : r ≠ 34)
    {st : Block} {out : RO.Digest} {f : Bytes}
    (hfr : frameBytes x claims r = some f)
    (hstep : Sequential.step t b x claims stops (value st) r = some out) :
    let key := octets (value st) ++ f
    let d := H key
    out = value (H (suffix d 2)) ∧
    ∀ k ∈ [key, suffix d 1, suffix d 2], (k, value (H k)) ∈ t := by
  intro key d
  obtain ⟨f', v_dig, hf', _, hlu, hsq⟩ := absorbedBefore t b x claims stops hstep
  rw [hfr, Option.some.injEq] at hf'
  subst hf'
  have hmem0 : (key, value d) ∈ t := mem_trace_of_lookup_eq_some ht hlu
  have hv_eq : v_dig = value d := ht.lookup hlu
  subst hv_eq
  have hnot3233 : ¬(r = 32 ∨ r = 33) := by omega
  simp only [squeezeRow, h34, h27, h30, hnot3233, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, hadv⟩ := hsq
  have hp1 : presentHash t (value d) [1] = true := guarded gu
  have hmem1 : (suffix d 1, value (H (suffix d 1))) ∈ t := by
    simpa [suffix, octets_value] using mem_trace_of_presentHash ht hp1
  unfold advance at hadv
  have hmem2 : (suffix d 2, value (H (suffix d 2))) ∈ t := by
    simpa [suffix, octets_value] using mem_trace_of_lookup_eq_some ht hadv
  have hout : out = value (H (suffix d 2)) := by
    simpa [suffix, octets_value] using ht.lookup hadv
  refine ⟨hout, fun k hk => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact hmem0
  · exact hmem1
  · exact hmem2

private theorem taggedChain_in_trace {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {b : Script Q} {x claims : Bytes} {stops : Stops}
    {i n : ℕ} {st last : Block} {ks : List Bytes} {out : RO.Digest}
    (chain : TaggedChain H x i n st last ks)
    (hfold : (List.range' i n).foldlM (Sequential.step t b x claims stops) (value st) = some out) :
    out = value last ∧ ∀ k ∈ ks, (k, value (H k)) ∈ t := by
  induction chain generalizing out with
  | empty st =>
    simp only [List.range'_zero, List.foldlM_nil, Option.pure_def, Option.some.injEq] at hfold
    exact ⟨hfold.symm, by simp⟩
  | @more ru n st last rest hlt hval hcan tail ih =>
    rw [List.range'_succ, List.foldlM_cons] at hfold
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
    obtain ⟨mid, hstep, hrest⟩ := hfold
    have hfr : frameBytes x claims ru.val = some (rowFrame ru (rowRecord x ru)) := by
      obtain ⟨f, _, hf, _, _, _⟩ := absorbedBefore t b x claims stops hstep
      obtain ⟨_, _, hfeq⟩ := frameBytes_eq_rowFrame (r := ru.val) (by omega) hf
      have hf_eq : f = rowFrame ru (rowRecord x ru) :=
        hfeq.trans (congrArg (fun u => rowFrame u (rowRecord x u)) (UScalar.val_eq_imp _ ru rfl))
      rw [hf, hf_eq]
    obtain ⟨hmid, hmem⟩ := ordinary_step_in_trace ht (by omega) (by omega) (by omega) (by omega)
      (by omega) hfr hstep
    subst hmid
    obtain ⟨hout, hrest_mem⟩ := ih hrest
    refine ⟨hout, fun k hk => ?_⟩
    rw [List.mem_append] at hk
    rcases hk with h1 | h2
    · exact hmem k h1
    · exact hrest_mem k h2

private theorem taggedChain_eq_semState {H : Bytes → Block} {x pubBytes : Bytes}
    {i n : ℕ} {st last : Block} {ks : List Bytes}
    (hi : i + n = 27) (hst : st = semState H x pubBytes i)
    (ch : TaggedChain H x i n st last ks) :
    last = semState H x pubBytes 27 := by
  induction ch with
  | empty st' => exact hst
  | @more ru n' st' last' rest' hlt _ _ tail' ih =>
    apply ih (by omega)
    rw [hst]
    conv_rhs => unfold semState
    rw [dite_eq_left hlt]
    exact congrArg (fun u => H (suffix (H (rowKey (semState H x pubBytes ru.val) x u)) 2))
      (UScalar.val_eq_imp _ _ rfl).symm

private theorem step30_in_trace {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {b : Script Q} {x claims : Bytes} {stops : Stops}
    {st : State} {ood : Slice U8} {out : RO.Digest}
    (hfr : frameBytes x claims 30 = some (frame 30#u8 ood))
    (hstep : Sequential.step t b x claims stops (value st.state) 30 = some out) :
    let key := absorbKey st 30#u8 ood
    let d := H key
    out = value (H (suffix d 2)) ∧
    ∀ k ∈ [key] ++ (affineCalls d ++ [suffix d 2]), (k, value (H k)) ∈ t := by
  intro key d
  obtain ⟨f', v_dig, hf', _, hlu, hsq⟩ := absorbedBefore t b x claims stops hstep
  rw [hfr, Option.some.injEq] at hf'
  subst hf'
  have hkey_eq : octets (value st.state) ++ frame 30#u8 ood = key := rfl
  rw [hkey_eq] at hlu
  have hmem0 : (key, value d) ∈ t := mem_trace_of_lookup_eq_some ht hlu
  have hv_eq : v_dig = value d := ht.lookup hlu
  subst hv_eq
  simp only [squeezeRow, show ¬(30 : ℕ) = 34 by decide, show ¬(30 : ℕ) = 27 by decide, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, hadv⟩ := hsq
  have hp_all : ∀ i : Fin 29, ∀ j : Fin 2,
      presentHash t (value d) [1, (i.val + 1).toUInt8, j.val.toUInt8] = true := guarded gu
  unfold advance at hadv
  have hmem2 : (suffix d 2, value (H (suffix d 2))) ∈ t := by
    simpa [suffix, octets_value] using mem_trace_of_lookup_eq_some ht hadv
  have hout : out = value (H (suffix d 2)) := by
    simpa [suffix, octets_value] using ht.lookup hadv
  refine ⟨hout, fun k hk => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hk
  rcases hk with rfl | haff | rfl
  · exact hmem0
  · unfold affineCalls at haff
    rw [List.mem_flatMap] at haff
    obtain ⟨i, hi, hk_ij⟩ := haff
    have hilt : i < 29 := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_ij
    rcases hk_ij with rfl | rfl
    · simpa [affineKey, octets_value] using mem_trace_of_presentHash ht (hp_all ⟨i, hilt⟩ 0)
    · simpa [affineKey, octets_value] using mem_trace_of_presentHash ht (hp_all ⟨i, hilt⟩ 1)
  · exact hmem2

private theorem pair_step_in_trace {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {b : Script Q} {x claims : Bytes} {stops : Stops}
    {r : ℕ} (hr : r = 32 ∨ r = 33) {rowU : U8} {st : State} {data : Slice U8} {out : RO.Digest}
    (hfr : frameBytes x claims r = some (frame rowU data))
    (hstep : Sequential.step t b x claims stops (value st.state) r = some out) :
    let key := absorbKey st rowU data
    let d := H key
    out = value (H (suffix d 2)) ∧
    ∀ k ∈ [key] ++ (doubleCalls d ++ [suffix d 2]), (k, value (H k)) ∈ t := by
  intro key d
  obtain ⟨f', v_dig, hf', _, hlu, hsq⟩ := absorbedBefore t b x claims stops hstep
  rw [hfr, Option.some.injEq] at hf'
  subst hf'
  have hkey_eq : octets (value st.state) ++ frame rowU data = key := rfl
  rw [hkey_eq] at hlu
  have hmem0 : (key, value d) ∈ t := mem_trace_of_lookup_eq_some ht hlu
  have hv_eq : v_dig = value d := ht.lookup hlu
  subst hv_eq
  simp only [squeezeRow, show r ≠ 34 by omega, show r ≠ 27 by omega, show r ≠ 30 by omega,
    hr, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, hadv⟩ := hsq
  have hp_all : ∀ j : Fin 2, presentHash t (value d) [1, j.val.toUInt8] = true := guarded gu
  unfold advance at hadv
  have hmem2 : (suffix d 2, value (H (suffix d 2))) ∈ t := by
    simpa [suffix, octets_value] using mem_trace_of_lookup_eq_some ht hadv
  have hout : out = value (H (suffix d 2)) := by
    simpa [suffix, octets_value] using ht.lookup hadv
  refine ⟨hout, fun k hk => ?_⟩
  simp only [List.mem_append, doubleCalls, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | (rfl | rfl) | rfl
  · exact hmem0
  · simpa [drawKey, octets_value] using mem_trace_of_presentHash ht (hp_all 0)
  · simpa [drawKey, octets_value] using mem_trace_of_presentHash ht (hp_all 1)
  · exact hmem2

private theorem scanBlocks_queryCalls_in_trace {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) :
    ∀ (n : ℕ) (d : Block) (out : RO.Digest),
      scanBlocks t n (value d) = some out →
      out = value (afterBlocks H n d) ∧
      ∀ k ∈ queryCalls H n d, (k, value (H k)) ∈ t
  | 0, d, out, h => by
    simp only [scanBlocks, Option.some.injEq] at h
    exact ⟨h.symm, by simp [queryCalls]⟩
  | n + 1, d, out, h => by
    unfold scanBlocks at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, gu, next, hnext, hrest⟩ := h
    have hp1 : presentHash t (value d) [1] = true := guarded gu
    have hmem1 : (suffix d 1, value (H (suffix d 1))) ∈ t := by
      simpa [suffix, octets_value] using mem_trace_of_presentHash ht hp1
    unfold advance at hnext
    have hmem2 : (suffix d 2, value (H (suffix d 2))) ∈ t := by
      simpa [suffix, octets_value] using mem_trace_of_lookup_eq_some ht hnext
    have hnext_eq : next = value (H (suffix d 2)) := by
      simpa [suffix, octets_value] using ht.lookup hnext
    subst hnext_eq
    obtain ⟨hout, hrest_mem⟩ := scanBlocks_queryCalls_in_trace ht n (H (suffix d 2)) out hrest
    refine ⟨hout, fun k hk => ?_⟩
    simp only [queryCalls, List.mem_cons] at hk
    rcases hk with rfl | rfl | hk'
    · exact hmem1
    · exact hmem2
    · exact hrest_mem k hk'

private theorem pieces_50_add (x claims : Bytes) (i : ℕ) (hi : i < 6) :
    Sequential.pieces x claims (50 + i) 80 = slice (slice x 64472 480) (80 * i) 80 := by
  have h1 : Sequential.pieces x claims (50 + i) 80 = slice x (64472 + 80 * i) 80 := by
    unfold Sequential.pieces
    rw [ite_eq_right (by omega : ¬(50 + i ≤ 27))]
    split <;> first | omega | (rw [ite_eq_left (by omega : 50 ≤ 50 + i), Nat.add_sub_cancel_left])
  rw [h1]
  unfold slice
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

private theorem shape_50_add (i : ℕ) (hi : i < 6) : shape (50 + i) = some ([], 80) := by
  interval_cases i <;> rfl

private theorem readFinal_in_trace {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {b : Script Q} {x claims : Bytes} {stops : Stops}
    {cert : Slice U8} (hcert_bytes : bytes cert.val = slice x 64472 480)
    (hcert_len : cert.val.length = 480) :
    ∀ (n i : ℕ) (_hi : i + n ≤ 6) (st : State) (v : G) (out : RO.Digest),
      (∀ j < n, WellFormed (slice (bytes cert.val) (80 * (i + j)) 80)) →
      (List.range' (50 + i) n).foldlM (Sequential.step t b x claims stops) (value st.state) = some out →
      ∀ k ∈ (readFinal H (bytes cert.val) n i st v).calls, (k, value (H k)) ∈ t
  | 0, _, _, _, _, _, _, _ => by simp [readFinal]
  | n + 1, i, hi, st, v, out, hwf, hfold => by
    have hwf0 : WellFormed (slice (bytes cert.val) (80 * i) 80) := by
      simpa using hwf 0 (Nat.zero_lt_succ n)
    rw [List.range'_succ, List.foldlM_cons] at hfold
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
    obtain ⟨mid, hstep, hrest⟩ := hfold
    have hfr : frameBytes x claims (50 + i) =
        some ([0, (210 + i).toUInt8] ++ le32 80 ++ slice (bytes cert.val) (80 * i) 80) := by
      obtain ⟨f, _, hf, _, _, _⟩ := absorbedBefore t b x claims stops hstep
      have hsh := shape_50_add i (by omega)
      have hpc : Sequential.pieces x claims (50 + i) 80 = slice (bytes cert.val) (80 * i) 80 := by
        rw [hcert_bytes]; exact pieces_50_add x claims i (by omega)
      have hfeq : f = [0, (210 + i).toUInt8] ++ le32 80 ++ slice (bytes cert.val) (80 * i) 80 := by
        have hf' := hf
        unfold frameBytes at hf'
        simp only [hsh, Option.bind_eq_bind, Option.bind_some] at hf'
        by_cases hc : (50 + i ≤ 27 → slice x (recordOffset (50 + i)) 5 = [] ++ le32 80) ∧
            (Sequential.pieces x claims (50 + i) 80).length = 80 ∧
            (50 + i ≠ 4 → if 50 + i = 33 then wordsOK ((Sequential.pieces x claims (50 + i) 80).drop 32) 240
                          else wordsOK (Sequential.pieces x claims (50 + i) 80) 80)
        · rw [ite_eq_left hc, Option.some.injEq] at hf'
          rw [← hf', hpc, show 160 + (50 + i) = 210 + i by omega, List.nil_append]
        · rw [ite_eq_right hc] at hf'; cases hf'
      rw [hf, hfeq]
    obtain ⟨hmid, hmem⟩ := ordinary_step_in_trace ht (by omega) (by omega) (by omega) (by omega)
      (by omega) hfr hstep
    have hmid' : mid = value ({ st with state := H (suffix (H (roundKey st i (slice (bytes cert.val) (80 * i) 80))) 2) }.state) := hmid
    rw [hmid'] at hrest
    have hrest_mem := readFinal_in_trace ht hcert_bytes hcert_len n (i + 1) (by omega)
      { st with state := H (suffix (H (roundKey st i (slice (bytes cert.val) (80 * i) 80))) 2) }
      (evaluate (slice (bytes cert.val) (80 * i) 80) v
        (ordinaryCoin H (H (roundKey st i (slice (bytes cert.val) (80 * i) 80)))))
      out
      (fun j hj => by
        have := hwf (j + 1) (by omega)
        rwa [show i + (j + 1) = i + 1 + j by omega] at this)
      (by rw [show 50 + (i + 1) = 50 + i + 1 by omega]; exact hrest)
    intro k hk
    simp only [readFinal, hwf0, ↓reduceIte, List.mem_cons] at hk
    rcases hk with rfl | rfl | rfl | hk'
    · exact hmem _ List.mem_cons_self
    · exact hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hrest_mem k hk'

/-! ### 3. Containment of merged Merkle parent keys (`Sweep` and `Traverse`) -/

private theorem hop_keys_eq {nodes : Slots} {x : Cell} {xs ys : List Cell}
    {k l : ℕ} {a c : Bytes} (hop : Hop nodes x k xs ys l a c) (ord : Sorted (x :: xs))
    (b : Bool) (f : Layer) (fit : FitsLayer (x :: xs) b f) (tail : Bytes)
    (read : (slotBytes nodes b).drop k = gapsAt (x :: xs) f ++ tail) :
    FitsLayer ys b f ∧ (slotBytes nodes b).drop l = gapsAt ys f ++ tail ∧
    (if b then c else a) = joins f (parent x.key).val := by
  have later := (hop_order hop ord).2.1
  have fx := fit x List.mem_cons_self
  have hjs : joins f (parent x.key).val = sideKey x.key (f x.key.val) (f (sibling x.key.val)) := by
    rw [joins, parent_val, sideKey, sibling]
    split
    · rw [show 2 * (x.key.val / 2) + 1 = x.key.val + 1 by omega, show 2 * (x.key.val / 2) = x.key.val by omega]
    · rw [show 2 * (x.key.val / 2) = x.key.val - 1 by omega, show x.key.val - 1 + 1 = x.key.val by omega]
  rw [hjs, fx]
  cases hop with
  | @both y ys eq =>
    obtain ⟨ev, _, e⟩ := paired_keys _ _ ((List.pairwise_cons.mp ord).1 y (by simp)) eq
    have pair : y.key.val = sibling x.key.val := by rw [sibling, ite_eq_left ev, e]
    rw [gapsAt, gaps_two x y ys later pair] at read
    refine ⟨fun z hz => fit z (by simp [hz]), read, ?_⟩
    rw [← pair, fit y (by simp), sideKey, ite_eq_left ev]
    cases b <;> rfl
  | @single xs u v _ _ left right =>
    rw [slot_chunk (nodes := nodes) left right b, gapsAt, gaps_one x xs later,
      List.flatMap_cons, List.append_assoc] at read
    have eq := congrArg (List.take 32) read
    rw [List.take_left' (octets_size _), List.take_left' (octets_size _)] at eq
    have key := octets_injective eq
    rw [eq, List.append_cancel_left_eq] at read
    refine ⟨fun z hz => fit z (by simp [hz]), read, ?_⟩
    rw [← key]
    cases b <;> rfl

private theorem sweep_keys_mem {H : Bytes → Block} {d : Bool} {nodes : Slots}
    {xs : List Cell} {k : ℕ} {ks : List Bytes} {ys : List Cell} {l : ℕ}
    (run : Sweep H d nodes xs k ks (some (ys, l))) (ord : Sorted xs)
    (f₀ f₁ : Layer) (fit₀ : FitsLayer xs false f₀) (hd_fit₁ : d = true → FitsLayer xs true f₁)
    (tail₀ tail₁ : Bytes)
    (read₀ : (slotBytes nodes false).drop k = gapsAt xs f₀ ++ tail₀)
    (hd_read₁ : d = true → (slotBytes nodes true).drop k = gapsAt xs f₁ ++ tail₁) :
    (∀ key ∈ ks,
      (∃ y ∈ ys, key = joins f₀ y.key.val) ∨ (d = true ∧ ∃ y ∈ ys, key = joins f₁ y.key.val)) ∧
    (slotBytes nodes false).drop l = tail₀ ∧
    (d = true → (slotBytes nodes true).drop l = tail₁) ∧
    (∀ y ∈ ys, lane y false = value (H (joins f₀ y.key.val))) ∧
    (d = true → ∀ y ∈ ys, lane y true = value (H (joins f₁ y.key.val))) := by
  generalize hr : some (ys, l) = r at run
  induction run generalizing ys l with
  | finish =>
    cases hr
    exact ⟨by simp, by simpa [gapsAt, gaps, positions, absent] using read₀,
      fun hd => by simpa [gapsAt, gaps, positions, absent] using hd_read₁ hd,
      by simp, fun _ => by simp⟩
  | short _ _ => cases hr
  | @step x xs ys' k' l' a c keys r' hop rest ih =>
    cases r' with
    | none => simp [prepend] at hr
    | some p =>
      rcases p with ⟨zs, m'⟩
      simp only [prepend, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨fit₀', read₀', eq₀⟩ := hop_keys_eq hop ord false f₀ fit₀ tail₀ read₀
      have h1 : d = true → FitsLayer ys' true f₁ ∧ (slotBytes nodes true).drop l' = gapsAt ys' f₁ ++ tail₁ ∧
          c = joins f₁ (parent x.key).val := fun hd =>
        hop_keys_eq hop ord true f₁ (hd_fit₁ hd) tail₁ (hd_read₁ hd)
      obtain ⟨hkeys, htail₀, htail₁, hout₀, hout₁⟩ :=
        ih (hop_order hop ord).1 fit₀' (fun hd => (h1 hd).1) read₀' (fun hd => (h1 hd).2.1) rfl
      refine ⟨?_, htail₀, htail₁, ?_, ?_⟩
      · intro key hmem
        rw [List.mem_append] at hmem
        rcases hmem with hhead | htail
        · cases d with
          | false =>
            simp only [calls, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hhead
            left; exact ⟨up H x a c, List.mem_cons_self, hhead.trans eq₀⟩
          | true =>
            simp only [calls, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hhead
            rcases hhead with h | h
            · rw [h]; left; exact ⟨up H x a c, List.mem_cons_self, eq₀⟩
            · rw [h]; right; exact ⟨rfl, up H x a c, List.mem_cons_self, (h1 rfl).2.2⟩
        · rcases hkeys key htail with ⟨y, hy, rfl⟩ | ⟨hd, y, hy, rfl⟩
          · left; exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
          · right; exact ⟨hd, y, List.mem_cons_of_mem _ hy, rfl⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only [up, ← eq₀]; rfl
        · exact hout₀ y hy
      · intro hd y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only [up, ← (h1 hd).2.2]; rfl
        · exact hout₁ hd y hy

private theorem traverse_keys_in_trace {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {d : Bool} {nodes : Slots}
    {depth : ℕ} {xs : List Cell} {k : ℕ} {ks : List Bytes} {ys : List Cell} {l : ℕ}
    (run : Traverse H d nodes depth xs k ks (some (ys, l))) (ord : Sorted xs)
    (u : Locations) (a c : Layers) (n : ℕ) (hbound : n + depth ≤ 21)
    (pos : positions xs = active u n)
    (fit₀ : FitsLayer xs false (a n)) (hd_fit₁ : d = true → FitsLayer xs true (c n))
    (tail₀ tail₁ : Bytes)
    (read₀ : (slotBytes nodes false).drop k = (List.range' n depth).flatMap (required u a) ++ tail₀)
    (hd_read₁ : d = true → (slotBytes nodes true).drop k = (List.range' n depth).flatMap (required u c) ++ tail₁)
    (par₀ : ∀ j < 21, ∀ i ∈ active u (j + 1), (joins (a j) i, a (j + 1) i) ∈ t)
    (hd_par₁ : d = true → ∀ j < 21, ∀ i ∈ active u (j + 1), (joins (c j) i, c (j + 1) i) ∈ t) :
    ∀ key ∈ ks, (key, value (H key)) ∈ t := by
  generalize hr : some (ys, l) = r at run
  induction run generalizing n ys l with
  | endTree => simp
  | short _ => cases hr
  | @next m' xs k ks ys' l' ts r' step rest ih =>
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc,
      show required u a n = gapsAt xs (a n) by simp [required, gapsAt, gaps, pos]] at read₀
    have read₁' : d = true → (slotBytes nodes true).drop k =
        gapsAt xs (c n) ++ ((List.range' (n + 1) m').flatMap (required u c) ++ tail₁) := fun hd => by
      have h := hd_read₁ hd
      rw [List.range'_succ, List.flatMap_cons, List.append_assoc,
        show required u c n = gapsAt xs (c n) by simp [required, gapsAt, gaps, pos]] at h
      exact h
    obtain ⟨hkeys, htail₀, htail₁, hout₀, hout₁⟩ :=
      sweep_keys_mem step ord (a n) (c n) fit₀ hd_fit₁ _ _ read₀ read₁'
    have hnext := active_next step ord u n pos
    have hfit₀' : FitsLayer ys' false (a (n + 1)) := by
      intro y hy
      have hi : y.key.val ∈ active u (n + 1) := by rw [← hnext, member_key]; exact ⟨y, hy, rfl⟩
      rw [hout₀ y hy, ht _ _ (par₀ n (by omega) y.key.val hi)]
    have hfit₁' : d = true → FitsLayer ys' true (c (n + 1)) := by
      intro hd y hy
      have hi : y.key.val ∈ active u (n + 1) := by rw [← hnext, member_key]; exact ⟨y, hy, rfl⟩
      rw [hout₁ hd y hy, ht _ _ (hd_par₁ hd n (by omega) y.key.val hi)]
    have hrest_mem := ih (sweep_order step ord ys' l' rfl).1 (n + 1) (by omega) hnext
      hfit₀' hfit₁' htail₀ htail₁ hr
    intro key hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · rcases hkeys key h1 with ⟨y, hy, rfl⟩ | ⟨hd, y, hy, rfl⟩
      · have hi : y.key.val ∈ active u (n + 1) := by rw [← hnext, member_key]; exact ⟨y, hy, rfl⟩
        have hm := par₀ n (by omega) y.key.val hi
        rwa [ht _ _ hm] at hm
      · have hi : y.key.val ∈ active u (n + 1) := by rw [← hnext, member_key]; exact ⟨y, hy, rfl⟩
        have hm := hd_par₁ hd n (by omega) y.key.val hi
        rwa [ht _ _ hm] at hm
    · exact hrest_mem key h2

/-! ### 4. Modular segment containment (`pre`, `mid`, `post`) -/

private theorem relations_det {b : Slice U8} {p : PreparedF5W24} {g : BatchValues}
    {msg₁ msg₂ : Slice U8} {claim₁ claim₂ rhs₁ rhs₂ : Decic}
    {geo₁ geo₂ : QueryGeometryF5} {cert₁ cert₂ : Slice U8} {w₁ w₂ : Weights} {root₁ root₂ : Block}
    (h1 : Relations b p g msg₁ claim₁ rhs₁ geo₁ cert₁ w₁ root₁)
    (h2 : Relations b p g msg₂ claim₂ rhs₂ geo₂ cert₂ w₂ root₂) :
    msg₁ = msg₂ ∧ claim₁ = claim₂ ∧ rhs₁ = rhs₂ ∧ geo₁ = geo₂ ∧ cert₁ = cert₂ ∧
      w₁ = w₂ ∧ root₁ = root₂ := by
  obtain ⟨h1', o1, pr1, j1, l1, r01, d01, f1, r11, d11, fl1, ar1,
    eh1, eg1, ew1, eo1, epr1, ej1, el1, er01, ed01, ef1, er11, ed11, ec1, em1, ece1,
    efl1, ear1, er1⟩ := h1
  obtain ⟨h2', o2, pr2, j2, l2, r02, d02, f2, r12, d12, fl2, ar2,
    eh2, eg2, ew2, eo2, epr2, ej2, el2, er02, ed02, ef2, er12, ed12, ec2, em2, ece2,
    efl2, ear2, er2⟩ := h2
  rw [eh1, Result.ok.injEq] at eh2; subst eh2
  rw [eg1, Result.ok.injEq, core.result.Result.Ok.injEq] at eg2; subst eg2
  rw [ew1, Result.ok.injEq] at ew2; subst ew2
  rw [eo1, Result.ok.injEq] at eo2; subst eo2
  rw [epr1, Result.ok.injEq, core.result.Result.Ok.injEq] at epr2; subst epr2
  rw [ej1, Result.ok.injEq, core.result.Result.Ok.injEq] at ej2; subst ej2
  rw [el1, Result.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at el2
  rw [er01, Result.ok.injEq] at er02; subst er02
  rw [ed01, Result.ok.injEq] at ed02; subst ed02
  rw [ef1, Result.ok.injEq, core.result.Result.Ok.injEq] at ef2; subst ef2
  rw [er11, Result.ok.injEq] at er12; subst er12
  rw [ed11, Result.ok.injEq] at ed12; subst ed12
  rw [ec1, Result.ok.injEq, core.result.Result.Ok.injEq] at ec2; subst ec2
  rw [em1, Result.ok.injEq] at em2; subst em2
  rw [ece1, Result.ok.injEq] at ece2; subst ece2
  rw [efl1, Result.ok.injEq] at efl2; subst efl2
  rw [ear1, Result.ok.injEq] at ear2; subst ear2
  rw [er1, Result.ok.injEq] at er2; subst er2
  exact ⟨rfl, rfl, el2.2.2, rfl, rfl, rfl, rfl⟩

private theorem scanState_traceSound_rev {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) :
    ∀ (k : ℕ) (d : Block) (out : RO.Digest),
      scanBlocks t k (value d) = some out →
      ∀ j ≤ k, scanState t (value d) j = value (afterBlocks H j d)
  | 0, d, _, _, j, hj => by have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst hj0; rfl
  | k + 1, d, out, h, 0, _ => rfl
  | k + 1, d, out, h, j + 1, hj => by
    unfold scanBlocks at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, next, hnext, hrest⟩ := h
    have hnext_eq : next = value (H (suffix d 2)) := by
      unfold advance at hnext; simpa [suffix, octets_value] using ht.lookup hnext
    subst hnext_eq
    have hshift : ∀ n, scanState t (value d) (n + 1) = scanState t (value (H (suffix d 2))) n := by
      intro n; induction n with
      | zero => simp [scanState, hnext]
      | succ n ihn =>
        change (advance t (scanState t (value d) (n + 1)) [2]).getD 0 =
          (advance t (scanState t (value (H (suffix d 2))) n) [2]).getD 0
        rw [ihn]
    rw [hshift j, afterBlocks]
    exact scanState_traceSound_rev ht k (H (suffix d 2)) out hrest j (by omega)

private theorem mem_trace_of_mapTrace_swap {H : Bytes → Block} {t : Exchange.Trace} {k : Bytes}
    (hmem : (Pin3Wire.swapHeader k, value (pin3H H (Pin3Wire.swapHeader k))) ∈ Pin3Wire.mapTrace t) :
    (k, value (H k)) ∈ t := by
  have h1 : (Pin3Wire.swapHeader (Pin3Wire.swapHeader k), value (pin3H H (Pin3Wire.swapHeader k))) ∈
      Pin3Wire.mapTrace (Pin3Wire.mapTrace t) :=
    List.mem_map_of_mem (f := fun p : Bytes × Digest => (Pin3Wire.swapHeader p.1, p.2)) hmem
  rw [Pin3Wire.mapTrace_involutive, Pin3Wire.swapHeader_involutive,
      pin3H, Function.comp_apply, Pin3Wire.swapHeader_involutive] at h1
  exact h1

private theorem fold_step_of_mapTrace {Q : ℕ} {t : Exchange.Trace} {b : Script Q} {x claims : Bytes}
    {stops : Stops} {rs : List ℕ} {st : Digest} {out : Option Digest}
    (h : rs.foldlM (Sequential.step (Pin3Wire.mapTrace t) b (Pin3Wire.swapMagic x) claims stops) st = out) :
    rs.foldlM (Sequential.step t b x claims stops) st = out := by
  induction rs generalizing st with
  | nil => exact h
  | cons r tl ih =>
    simp only [List.foldlM_cons] at h ⊢
    rw [Pin3Wire.step_mapTrace] at h
    cases hs : Sequential.step t b x claims stops st r with
    | none => rw [hs] at h; exact h
    | some nxt => rw [hs] at h; exact ih h

private theorem openingsAt_swapMagic_rc (x : Bytes) (k : Fin 21) :
    openingsAt (Pin3Wire.swapMagic x) k = openingsAt x k := by
  unfold openingsAt
  dsimp only
  rw [Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega)]

private theorem area_swapMagic_rc {x : Bytes} {off cap : ℕ} (ho : 7 ≤ off) {xs : Bytes}
    (h : area (Pin3Wire.swapMagic x) off cap xs) : area x off cap xs := by
  unfold area at h ⊢
  rwa [Pin3Wire.swapMagic_slice_ge7 x off (32 * cap) ho] at h

private theorem prep_in_trace {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope} {b : Slice U8} {s : SolanaDigest}
    {l : List (Fin Q)} {t : Exchange.Trace} {log : Run.Recorded (Pin3Wire.mapTrace t) bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log i).isSome}
    {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    {p : PreparedF5W24} {g : BatchValues} {pre : List Bytes}
    (h : SHA H) (ht : TraceSound H t)
    (inputs : InputBytesMatch pub o (publicBytes pay env))
    (ord : OrderedStates (Pin3Wire.mapTrace t) Q) (unique : Uncontested bF (Pin3Wire.mapTrace t) Q)
    (okParse : parseProof (Pin3Wire.mapTrace t) (script log) (Pin3Wire.swapMagic (bytes b.val)) claims stops (publicBytes pay env) = some z)
    (minimal : StopsMinimal bF (Pin3Wire.mapTrace t) (script log) stops)
    (prep : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub o b s (Array.repeat 30#usize Decic.ZERO))
      (.Ok p, g) pre) :
    ∀ k ∈ pre, (k, value (H k)) ∈ t := by
  let t' := Pin3Wire.mapTrace t
  have ht' : TraceSound (pin3H H) t' := traceSound_mapTrace ht
  have hwire := parseProof_implies_wireChecks okParse
  have len : b.val.length = 65372 := by rw [← bytes_length]; exact hwire.1.1
  obtain ⟨_, _, _, hab27, st30, hstep27', hfold_rest'⟩ := parseProof_semState ht' ord okParse
  have hstep27 : Sequential.step t (script log) (bytes b.val) claims stops
      (value (semState H (bytes b.val) (publicBytes pay env) 27)) 27 = some st30 := by
    rwa [Pin3Wire.step_mapTrace] at hstep27'
  have hfold_rest : (List.range' 30 6 ++ List.range' 49 7).foldlM
      (Sequential.step t (script log) (bytes b.val) claims stops) st30 = some z :=
    fold_step_of_mapTrace hfold_rest'
  rw [List.foldlM_append] at hfold_rest
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold_rest
  obtain ⟨st49, hfold30, _⟩ := hfold_rest
  change ([30, 31, 32, 33, 34, 35] : List ℕ).foldlM
    (Sequential.step t (script log) (bytes b.val) claims stops) st30 = some st49 at hfold30
  simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hfold30
  obtain ⟨st31, hstep30, st32, hstep31, st33, hstep32, st34, hstep33, st35, hstep34, st49', hstep35, rfl⟩ := hfold30
  have phases := prep_phases H h pub o b s _ _ p _ len prep
  obtain ⟨initial, vals, tail, last, seed, ood, inactive, first_s, second_s, final_msg,
    st0, t₁, t₂, t₃, t₄, t₅, t₆, u_p, v_p, win, eo, ed, ef, ec, el, ea, ps_eq,
    l27, seedCalls, l30, l31, l32, l33, l34, l35, r27, rseed, r30, r31, r32, r33, r34, r35, order_p⟩ := phases
  obtain ⟨init, tagged, _, rfl, _, chain, htail_eq, _, fr27⟩ := win
  obtain ⟨hpub_len, hhead⟩ := initial_match h (inputBytesMatch_implies_publicMatch inputs) len prep
  have hinit_eq : init = Pin3Wire.pin3Header ++ publicBytes pay env ++ slice (bytes b.val) 16 32 := by
    have h1 : pre.head? = some init := by rw [order_p]; rfl
    exact Option.some.inj (h1.symm.trans hhead)
  have hsw_init : Pin3Wire.swapHeader init = header ++ publicBytes pay env ++ slice (Pin3Wire.swapMagic (bytes b.val)) 16 32 := by
    rw [hinit_eq, Pin3Wire.swapMagic_slice_ge7 _ 16 32 (by decide)]
    exact Pin3Wire.swapHeader_pin3Initial (publicBytes pay env) (slice (bytes b.val) 16 32) hpub_len
      (by simp [slice, bytes_length, len])
  have hparse_unfold := okParse
  unfold parseProof at hparse_unfold
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hparse_unfold
  obtain ⟨_, _, _, _, d0, hd0_lu, hfold_all'⟩ := hparse_unfold
  have hmem_init : (init, value (H init)) ∈ t := by
    rw [← hsw_init] at hd0_lu
    exact mem_trace_of_mapTrace_swap (mem_trace_of_lookup_eq_some ht' hd0_lu)
  have hd0_eq : d0 = value (H init) := by
    rw [← hsw_init] at hd0_lu
    have h1 := ht'.lookup hd0_lu
    rwa [pin3H, Function.comp_apply, Pin3Wire.swapHeader_involutive] at h1
  subst hd0_eq
  have hfold_all : rows.foldlM (Sequential.step t (script log) (bytes b.val) claims stops) (value (H init)) = some z :=
    fold_step_of_mapTrace hfold_all'
  have hrows_split : rows = List.range' 0 27 ++ (27 :: (List.range' 30 6 ++ List.range' 49 7)) := by decide
  rw [hrows_split, List.foldlM_append] at hfold_all
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold_all
  obtain ⟨d27_in, hfold27, _⟩ := hfold_all
  obtain ⟨_, hmem_tagged⟩ := taggedChain_in_trace ht chain hfold27
  have hlast_blk : last = semState H (bytes b.val) (publicBytes pay env) 27 :=
    taggedChain_eq_semState rfl (by rw [hinit_eq]; rfl) chain
  -- Row 27 (`l27 ++ seedCalls`)
  obtain ⟨u0, v0, w0, ca, cb, cc, fa, fb, fc, _, _, hseed_eq, hl27⟩ := outside_run h s last tail r27
  obtain ⟨hst0_eq, hseedCalls⟩ := rseed.same (reseed_run H h s seed)
  have hst0_val : st0.state = H (seedKey seed) := by rw [hst0_eq]
  have hrow27_eq : row27 last tail =
      rowKey (semState H (bytes b.val) (publicBytes pay env) 27) (bytes b.val) 27#u8 := by
    rw [hlast_blk]; unfold row27 rowKey rowFrame; rw [htail_eq]; rfl
  set d27 := H (row27 last tail)
  have hab27' : absorbed t' (script log) 27 = value d27 := by rw [hab27, ← hrow27_eq]
  have hretry_miss : ∀ (k : Fin 3) (ku : U8), ku.val = k.val →
      (∀ n < (stops.outside k).val, parameter H d27 ku n ∈ m) ∧
      parameter H d27 ku (stops.outside k).val ∉ m := by
    intro k ku hku
    have hAt (j : Fin 16) (hle : j ≤ stops.outside k) :
        parameter H d27 ku j.val ∈ m ↔ j < stops.outside k := by
      have hret := minimal.valid.retry k j hle
      rw [hab27'] at hret
      unfold retryWord at hret
      have hkey : octets (value d27) ++ [1, k.val.toUInt8, j.val.toUInt8] = attemptKey d27 ku j.val := by
        unfold attemptKey byte; rw [hku]
      rw [hkey] at hret
      cases hv : (Pin3Wire.mapTrace t).lookup (attemptKey d27 ku j.val) with
      | none => simp [hv] at hret
      | some v =>
        simp only [hv] at hret
        obtain ⟨v', hv_eq', hv_iff⟩ := hret
        cases hv_eq'
        have hv_eq : v = value (pin3H H (attemptKey d27 ku j.val)) := ht'.lookup hv
        have hlen_att : (attemptKey d27 ku j.val).length = 35 := by simp [attemptKey, octets]
        rw [pin3H_of_len_ne (by omega) (by omega)] at hv_eq
        rw [hv_eq, reduce_basis] at hv_iff
        exact hv_iff
    refine ⟨fun n hn => (hAt ⟨n, lt_trans hn (stops.outside k).isLt⟩ (le_of_lt hn)).mpr hn,
      mt (hAt (stops.outside k) le_rfl).mp (lt_irrefl _)⟩
  have hca : ca.val = (stops.outside 0).val :=
    first_eq_stop_val fa (hretry_miss 0 0#u8 rfl).1 (hretry_miss 0 0#u8 rfl).2
  have hcb : cb.val = (stops.outside 1).val :=
    first_eq_stop_val fb (hretry_miss 1 1#u8 rfl).1 (hretry_miss 1 1#u8 rfl).2
  have hcc : cc.val = (stops.outside 2).val :=
    first_eq_stop_val fc (hretry_miss 2 2#u8 rfl).1 (hretry_miss 2 2#u8 rfl).2
  have hstep27_res : st30 = value st0.state ∧
      (∀ k ∈ l27, (k, value (H k)) ∈ t) ∧ (∀ k ∈ seedCalls, (k, value (H k)) ∈ t) := by
    obtain ⟨fr, v27, hfr, _, hlu27, hsq27⟩ := absorbedBefore t (script log) (bytes b.val) claims stops hstep27
    have hfr_eq : fr = [0, 187] ++ bytes tail.val := Option.some.inj (hfr.symm.trans (fr27 claims).2)
    subst hfr_eq
    have hin27 : octets (value (semState H (bytes b.val) (publicBytes pay env) 27)) ++
        ([0, 187] ++ bytes tail.val) = row27 last tail := by rw [← hlast_blk]; rfl
    rw [hin27] at hlu27
    have hmem27_0 : (row27 last tail, value d27) ∈ t := mem_trace_of_lookup_eq_some ht hlu27
    have hd27_eq : v27 = value d27 := ht.lookup hlu27
    subst hd27_eq
    simp only [squeezeRow, show ¬(27 : ℕ) = 34 by decide, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq27
    obtain ⟨_, gu27, seed_d, hseed_lu, hres_lu⟩ := hsq27
    have hpres : ∀ (i : Fin 3) (n : ℕ), n ≤ (stops.outside i).val →
        presentHash t (value d27) [1, i.val.toUInt8, n.toUInt8] = true := guarded gu27
    have hret_mem : ∀ k ∈ retries d27 ca cb cc, (k, value (H k)) ∈ t := by
      intro k hk
      unfold retries at hk
      simp only [List.mem_append] at hk
      rcases hk with (h0 | h1) | h2
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h0
        have hle : n ≤ (stops.outside 0).val := by have := List.mem_range.mp hn; omega
        simpa [attemptKey, byte] using mem_trace_of_presentHash ht (hpres 0 n hle)
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h1
        have hle : n ≤ (stops.outside 1).val := by have := List.mem_range.mp hn; omega
        simpa [attemptKey, byte] using mem_trace_of_presentHash ht (hpres 1 n hle)
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h2
        have hle : n ≤ (stops.outside 2).val := by have := List.mem_range.mp hn; omega
        simpa [attemptKey, byte] using mem_trace_of_presentHash ht (hpres 2 n hle)
    have hsk_eq : octets (value d27) ++ 2 :: List.ofFn (fun i : Fin 3 => (stops.outside i).val.toUInt8) =
        stateKey d27 ca cb cc := by
      change octets (value d27) ++ [2, (stops.outside 0).val.toUInt8,
        (stops.outside 1).val.toUInt8, (stops.outside 2).val.toUInt8] = stateKey d27 ca cb cc
      rw [← hca, ← hcb, ← hcc]; rfl
    unfold advance at hseed_lu
    rw [hsk_eq] at hseed_lu
    have hmem_sk : (stateKey d27 ca cb cc, value seed) ∈ t := by
      rw [hseed_eq]; exact mem_trace_of_lookup_eq_some ht hseed_lu
    have hseed_d_eq : seed_d = value seed := by rw [hseed_eq]; exact ht.lookup hseed_lu
    subst hseed_d_eq
    have hmem_seed : (seedKey seed, value (H (seedKey seed))) ∈ t :=
      mem_trace_of_lookup_eq_some ht hres_lu
    have hst30_eq : st30 = value st0.state := by rw [hst0_val]; exact ht.lookup hres_lu
    refine ⟨hst30_eq, ?_, ?_⟩
    · intro k hk
      rw [hl27] at hk
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | hret | rfl
      · exact hmem27_0
      · exact hret_mem k hret
      · rw [← hseed_eq]; exact hmem_sk
    · intro k hk
      rw [hseedCalls, List.mem_singleton] at hk
      subst hk; exact hmem_seed
  obtain ⟨hst30_eq, hmem_l27, hmem_seed⟩ := hstep27_res
  rw [hst30_eq] at hstep30
  -- Row 30 (`l30`)
  obtain ⟨_, ev30, _⟩ := affine_run H h st0 ood (short_section len (by decide) (by decide) eo)
  obtain ⟨eq30, hl30⟩ := r30.same ev30
  have ht1_eq : t₁ = { st0 with state := H (suffix (H (absorbKey st0 30#u8 ood)) 2) } := (Prod.mk.inj eq30).2
  obtain ⟨hst31_eq, hmem_l30⟩ := step30_in_trace ht (frame30 _ _ hwire eo claims) hstep30
  rw [← hl30] at hmem_l30
  rw [hst31_eq, show H (suffix (H (absorbKey st0 30#u8 ood)) 2) = t₁.state by rw [ht1_eq]] at hstep31
  -- Row 31 (`l31`)
  obtain ⟨_, ev31, _, _⟩ := scalar_log H h t₁ 31#u8 inactive (short_section len (by decide) (by decide) ed)
  obtain ⟨eq31, hl31⟩ := r31.same ev31
  have ht2_eq : t₂ = { t₁ with state := H (suffix (H (absorbKey t₁ 31#u8 inactive)) 2) } := (Prod.mk.inj eq31).2
  obtain ⟨hst32_eq, hmem_l31⟩ := ordinary_step_in_trace ht (by decide) (by decide) (by decide)
    (by decide) (by decide) (frame31 _ _ hwire ed claims) hstep31
  change ∀ k ∈ [absorbKey t₁ 31#u8 inactive, suffix (H (absorbKey t₁ 31#u8 inactive)) 1,
    suffix (H (absorbKey t₁ 31#u8 inactive)) 2], (k, value (H k)) ∈ t at hmem_l31
  rw [← hl31] at hmem_l31
  rw [hst32_eq, show H (suffix (H (octets (value t₁.state) ++ frame 31#u8 inactive)) 2) = t₂.state by
    rw [ht2_eq]; rfl] at hstep32
  -- Row 32 (`l32`)
  obtain ⟨_, ev32⟩ := pair_run H h t₂ 32#u8 first_s (short_section len (by decide) (by decide) ef)
  obtain ⟨eq32, hl32⟩ := r32.same ev32
  have ht3_eq : t₃ = { t₂ with state := H (suffix (H (absorbKey t₂ 32#u8 first_s)) 2) } := (Prod.mk.inj eq32).2
  obtain ⟨hst33_eq, hmem_l32⟩ := pair_step_in_trace ht (Or.inl rfl) (frame32 _ _ hwire ef claims) hstep32
  rw [← hl32] at hmem_l32
  rw [hst33_eq, show H (suffix (H (absorbKey t₂ 32#u8 first_s)) 2) = t₃.state by rw [ht3_eq]] at hstep33
  -- Row 33 (`l33`)
  obtain ⟨_, ev33⟩ := pair_run H h t₃ 33#u8 second_s (short_section len (by decide) (by decide) ec)
  obtain ⟨eq33, hl33⟩ := r33.same ev33
  have ht4_eq : t₄ = { t₃ with state := H (suffix (H (absorbKey t₃ 33#u8 second_s)) 2) } := (Prod.mk.inj eq33).2
  obtain ⟨hst34_eq, hmem_l33⟩ := pair_step_in_trace ht (Or.inr rfl) (frame33 _ _ hwire ec claims) hstep33
  rw [← hl33] at hmem_l33
  rw [hst34_eq, show H (suffix (H (absorbKey t₃ 33#u8 second_s)) 2) = t₄.state by rw [ht4_eq]] at hstep34
  -- Row 34 (`l34`)
  obtain ⟨lt_fm, ff34⟩ := final_frame _ _ hwire el
  have hlen_fm : final_msg.val.length < 2 ^ 32 := by rw [lt_fm]; decide
  have hstep34_res : st35 = value t₅.state ∧ ∀ k ∈ l34, (k, value (H k)) ∈ t := by
    obtain ⟨fr, v34, hfr, _, hlu34, hsq34⟩ := absorbedBefore t (script log) (bytes b.val) claims stops hstep34
    rw [ff34 claims, Option.some.injEq] at hfr
    subst hfr
    have hkey34 : octets (value t₄.state) ++ frame 34#u8 final_msg = absorbKey t₄ 34#u8 final_msg := rfl
    rw [hkey34] at hlu34
    have hmem34_0 : (absorbKey t₄ 34#u8 final_msg, value (H (absorbKey t₄ 34#u8 final_msg))) ∈ t :=
      mem_trace_of_lookup_eq_some ht hlu34
    set d34 := H (absorbKey t₄ 34#u8 final_msg)
    have hd34_eq : v34 = value d34 := ht.lookup hlu34
    subst hd34_eq
    simp only [squeezeRow, ↓reduceIte] at hsq34
    obtain ⟨hst35_eq, hmem_qc⟩ := scanBlocks_queryCalls_in_trace ht (stops.scan.val + 1) d34 st35 hsq34
    have hfm_bytes : bytes final_msg.val = slice (bytes b.val) 10392 2560 := by
      obtain ⟨s0, es0, _, hb0⟩ := region b 10392#usize 12952#usize 2560 (by simp) (by simp; omega)
      unfold sectionAt at el; rw [el, Result.ok.injEq] at es0; subst s0; exact hb0
    obtain ⟨q34, st35_blk, hq_rev, hst35_blk, _, _⟩ :=
      Rev.queries_rev (D := v2Geometry) (success := success) (leaves := leaves) h ht' ord unique
        okParse minimal t₄ final_msg lt_fm hfm_bytes st35 (by
          dsimp only [t']; rw [Pin3Wire.step_mapTrace]; exact hstep34)
    have ht5_eq : t₅.state = afterBlocks H (stops.scan.val + 1) d34 := by
      have h1 := r34.1
      rw [Observed.back_TranscriptF5_queries, hq_rev, Result.ok.injEq, Prod.mk.injEq] at h1
      have hblk_eq : st35_blk = afterBlocks H (stops.scan.val + 1) d34 :=
        value_inj (hst35_blk.trans hst35_eq)
      rw [← h1.2, hblk_eq]
    obtain ⟨u34, v34', last34, ev34, _, _, _⟩ := query_schedule_ordered H h t₄ final_msg hlen_fm
    obtain ⟨_, hl34⟩ := r34.same ev34
    have hlast_eq : last34 = stops.scan := by
      have hadv_mt (d : RO.Digest) : advance t' d [2] = advance t d [2] := by
        unfold advance
        exact Pin3Wire.mapTrace_lookup_fixed t
          (Pin3Wire.swapHeader_of_len_ne (by simp [octets]) (by simp [octets]))
      have hscanState_mt (d : RO.Digest) : ∀ k, scanState t' d k = scanState t d k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          change (advance t' (scanState t' d k) [2]).getD 0 = (advance t (scanState t d k) [2]).getD 0
          rw [ih, hadv_mt]
      have htrunc_t : OnlineProof.truncated t' (value d34) stops.scan =
          fun j : Fin 8 => probeBlock H (stops.scan.val + 1) d34 j.val := by
        funext j
        unfold OnlineProof.truncated probeBlock
        have hle_iff : (j ≤ stops.scan) ↔ (j.val < stops.scan.val + 1) := by
          change j.val ≤ stops.scan.val ↔ j.val < stops.scan.val + 1; omega
        by_cases hj : j ≤ stops.scan
        · rw [ite_eq_left hj, ite_eq_left (hle_iff.mp hj)]
          unfold scanWord
          rw [hscanState_mt, scanState_traceSound_rev ht (stops.scan.val + 1) d34 st35 hsq34 j.val (by omega)]
          have hfix1 : Pin3Wire.swapHeader (octets (value (afterBlocks H j.val d34)) ++ [1]) =
              octets (value (afterBlocks H j.val d34)) ++ [1] :=
            Pin3Wire.swapHeader_of_len_ne (by simp [octets]) (by simp [octets])
          rw [Pin3Wire.mapTrace_lookup_fixed t hfix1]
          exact (scanBlocks_traceSound ht (stops.scan.val + 1) d34 st35 hsq34).2 j.val (hle_iff.mp hj)
        · rw [ite_eq_right hj, ite_eq_right (mt hle_iff.mpr hj)]
      let a0 := Array.repeat 21#usize 0#u32
      have ok0 : Good a0 0#usize := by simp [Good, seen]
      obtain ⟨u', v', p', ev_loop, _, _, pos8, hbef, hat⟩ :=
        blocks_logged_exact_rev H h t₄.hash a0 0#usize 0#usize 0#usize
          (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8) d34 8 (by simp) (by simp) ok0
      have ev_full : Returns H (Observed.TranscriptF5_queries t₄ 34#u8 final_msg)
          (queryResult u' v', { t₄ with state := afterBlocks H p' d34 })
          (absorbKey t₄ 34#u8 final_msg :: queryCalls H p' d34) := by
        unfold Observed.TranscriptF5_queries
        have hinit : Returns H (Observed.TranscriptF5_absorb t₄ 34#u8 final_msg)
            { t₄ with state := d34 } [absorbKey t₄ 34#u8 final_msg] :=
          ⟨by rw [Observed.back_TranscriptF5_absorb]; exact absorb H h _ _ _ hlen_fm,
            absorb_requests H _ _ _ hlen_fm⟩
        rw [← List.append_nil (queryCalls H p' d34)]
        change Returns _ _ _ ([absorbKey t₄ 34#u8 final_msg] ++ (queryCalls H p' d34 ++ []))
        apply returns_seq h hinit
        apply returns_seq h ev_loop
        simp only [queryResult, QUERIES]; split <;> simp [returns_pure]
      have hp_last : p' = last34.val + 1 := by
        have hl := (ev34.same ev_full).2
        have hlen := congrArg List.length hl
        rw [List.length_cons, List.length_cons, query_count, query_count] at hlen
        omega
      have hab34 : absorbed t' (script log) 34 = value d34 := by
        have hst := hstep34
        unfold Sequential.step at hst
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨fr', hfr', _, hgu, _, _, _⟩ := hst
        rw [ff34 claims, Option.some.injEq] at hfr'; subst hfr'
        have hin34 : input t (script log (stageOf 34).1 (stageOf 34).2).pos =
            absorbKey t₄ 34#u8 final_msg := guarded hgu
        have hlen_t : t.length = Q := by simpa [t', Pin3Wire.mapTrace] using ord.1
        rw [absorbed_mapTrace]
        unfold absorbed absorbPos
        rw [ht.output_eq hlen_t, hin34]
      have houtputs_eq (n1 n2 k : ℕ) (hk64 : k ≤ 64) (h1 : k ≤ 8 * n1) (h2 : k ≤ 8 * n2) :
          readWords k (outputs H n1 d34) ∅ = readWords k (outputs H n2 d34) ∅ := by
        have hpref (n' : ℕ) (hk' : k ≤ 8 * n') :
            ∀ i : Fin k, (outputs H n' d34)[i.val]? = (outputs H 8 d34)[i.val]? := by
          intro i
          have hi64 : i.val < 64 := by omega
          rw [unpack_position H n' d34 ⟨i.val, hi64⟩, unpack_position H 8 d34 ⟨i.val, hi64⟩]
          set ab := (@finProdFinEquiv 8 8).symm ⟨i.val, hi64⟩ with hab_def
          have hab_val : ab.2.val + 8 * ab.1.val = i.val := by
            have h := congrArg Fin.val ((@finProdFinEquiv 8 8).apply_symm_apply ⟨i.val, hi64⟩)
            rw [← hab_def] at h; simpa [finProdFinEquiv] using h
          have hab1 : ab.1.val < n' := by omega
          have hab2 : ab.1.val < 8 := ab.1.isLt
          simp only [Partial.unpack, ← hab_def, probeBlock, hab1, hab2, ↓reduceIte]
        unfold readWords
        have hfn : (fun i : Fin k => (outputs H n1 d34)[i.val]?) =
            (fun i : Fin k => (outputs H n2 d34)[i.val]?) :=
          funext fun i => (hpref n1 h1 i).trans (hpref n2 h2 i).symm
        rw [hfn]
      have hp_eq : p' = stops.scan.val + 1 := by
        have hp_pos : 0 < p' := pos8 (by decide)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨Sp, hSp, hSp_card⟩ := hat (by omega)
          simp only [seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at hSp
          let j : Fin 8 := ⟨p' - 1, by omega⟩
          obtain ⟨Sj, hSj, hSj_card⟩ := minimal.scanBefore j (by change p' - 1 < stops.scan.val; omega)
          rw [hab34, htrunc_t] at hSj
          have hmap := partial_scan_prefix_map_rev (k := 8 * j.val + 7) (by omega) H (stops.scan.val + 1) d34
          rw [hSj, Option.map_some] at hmap
          have heq_rw := houtputs_eq (stops.scan.val + 1) p' (8 * (p' - 1) + 7) (by omega) (by omega) (by omega)
          rw [heq_rw, hSp, Option.some.injEq] at hmap
          have hcard_eq : (Sj.map lineIndex).card = Sp.card := congrArg Finset.card hmap.symm
          rw [Finset.card_map, hSp_card] at hcard_eq; omega
        · obtain ⟨Sp, hSp, hSp_card⟩ := hbef stops.scan.val (by omega)
          simp only [seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at hSp
          obtain ⟨Ss, hSs, hSs_card⟩ := minimal.scanAt (by omega)
          rw [hab34, htrunc_t] at hSs
          have hmap := partial_scan_prefix_map_rev (k := 8 * stops.scan.val + 7) (by omega) H (stops.scan.val + 1) d34
          rw [hSs, Option.map_some] at hmap
          have heq_rw := houtputs_eq (stops.scan.val + 1) p' (8 * stops.scan.val + 7) (by omega) (by omega) (by omega)
          rw [heq_rw, hSp, Option.some.injEq] at hmap
          have hcard_eq : (Ss.map lineIndex).card = Sp.card := congrArg Finset.card hmap.symm
          rw [Finset.card_map, hSs_card] at hcard_eq; omega
      exact Fin.ext (by omega)
    subst hlast_eq
    refine ⟨hst35_eq.trans (by rw [ht5_eq]), fun k hk => ?_⟩
    rw [hl34, List.mem_cons] at hk
    rcases hk with rfl | hk'
    · exact hmem34_0
    · exact hmem_qc k hk'
  obtain ⟨hst35_eq, hmem_l34⟩ := hstep34_res
  rw [hst35_eq] at hstep35
  -- Row 35 (`l35`)
  obtain ⟨_, ev35, _, _⟩ := scalar_log H h t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)) (by simp)
  obtain ⟨_, hl35⟩ := r35.same ev35
  obtain ⟨_, hmem_l35⟩ := ordinary_step_in_trace ht (by decide) (by decide) (by decide)
    (by decide) (by decide) (frame35 (bytes b.val) claims) hstep35
  change ∀ k ∈ [absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)),
    suffix (H (absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)))) 1,
    suffix (H (absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)))) 2],
    (k, value (H k)) ∈ t at hmem_l35
  rw [← hl35] at hmem_l35
  intro k hk
  rw [order_p] at hk
  simp only [List.mem_append, List.mem_cons] at hk
  rcases hk with (rfl | ht_m) | h27 | hsd | h30 | h31 | h32 | h33 | h34 | h35
  · exact hmem_init
  · exact hmem_tagged k ht_m
  · exact hmem_l27 k h27
  · exact hmem_seed k hsd
  · exact hmem_l30 k h30
  · exact hmem_l31 k h31
  · exact hmem_l32 k h32
  · exact hmem_l33 k h33
  · exact hmem_l34 k h34
  · exact hmem_l35 k h35

private theorem mid_in_trace {Q : ℕ} {H : Bytes → Block}
    {pay : Payment.Public} {env : Envelope} {b : Slice U8} {s : SolanaDigest}
    {l : List (Fin Q)} {t : Exchange.Trace} {log : Run.Recorded (Pin3Wire.mapTrace t) bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log i).isSome}
    {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    {p : PreparedF5W24} {g : BatchValues} {msg : Slice U8} {claim rhs : Decic}
    {geo : QueryGeometryF5} {cert : Slice U8} {w : Weights} {root : Block}
    {mid : List Bytes}
    (h : SHA H) (ht : TraceSound H t)
    (okParse : parseProof (Pin3Wire.mapTrace t) (script log) (Pin3Wire.swapMagic (bytes b.val)) claims stops (publicBytes pay env) = some z)
    (prepRev : PreparedRevSpec v2Geometry H (Pin3Wire.mapTrace t) log success leaves (bytes b.val) claims stops z p g)
    (relRev : RelationsRevSpec v2Geometry
      (fillScaled v2Layout (Sequential.claim v2Geometry v2Layout (Pin3Wire.mapTrace t)
        (Online.attempt bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log success leaves)).messages
        (Online.attempt bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log success leaves).leaves)
      (Pin3Wire.mapTrace t) log success leaves b p g msg claim rhs geo cert w root)
    (first : let r := Online.attempt bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log success leaves
      readG claims 0 = secondOut v2Geometry m
        (fillScaled v2Layout (Sequential.claim v2Geometry v2Layout (Pin3Wire.mapTrace t) r).messages r.leaves) r.w)
    (second : let r := Online.attempt bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log success leaves
      readG claims 1 = queryClaimOrd v2Geometry m
        (fillScaled v2Layout (Sequential.claim v2Geometry v2Layout (Pin3Wire.mapTrace t) r).messages r.leaves) r.w
        (OnlineV2.ordOf (Pin3Wire.mapTrace t) log (r.w .queries)))
    (hmid_run : Returns H (Observed.final_sumcheck_checks_f5 p msg claim rhs geo cert s w) (.Ok ()) mid) :
    ∀ k ∈ mid, (k, value (H k)) ∈ t := by
  have hfin_ev : FinalEvidence H p msg claim rhs geo cert s w mid :=
    final_evidence H h p msg claim rhs geo cert s w mid hmid_run
      relRev.claim_canon relRev.rhs_canon relRev.cert_len
  obtain ⟨data_cl, coin_cl, _, _, _, _, _, hcb, _, _, hmid_eq, _, hwf_cert, _, _, _, _⟩ := hfin_ev
  have hcl_ok : wordsOK claims 80 := by
    have h49 := (parseProof_frame_ok okParse (r := 49) (by decide) rfl).2.2 (by decide)
    simpa [Sequential.pieces] using h49
  obtain ⟨data_cl', hcb', hbytes_cl⟩ :=
    Rev.claims_bytes_eq relRev.claim_canon relRev.rhs_canon hcl_ok
      (first.trans relRev.claim_val.symm) (second.trans relRev.rhs_val.symm)
  rw [hcb, Result.ok.injEq] at hcb'; subst data_cl'
  have hcont : (List.range' 49 7).foldlM
      (Sequential.step t (script log) (bytes b.val) claims stops) (value p.state) = some z :=
    fold_step_of_mapTrace prepRev.state_cont
  rw [show List.range' 49 7 = 49 :: List.range' 50 6 by decide, List.foldlM_cons] at hcont
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcont
  obtain ⟨st50, hstep49, hfold50⟩ := hcont
  have hfr49 : frameBytes (bytes b.val) claims 49 = some (frame ROW_CLAIMS (Array.to_slice data_cl)) := by
    have hok49 := parseProof_frame_ok okParse (r := 49) (by decide) rfl
    rw [← Pin3Wire.frameBytes_swapMagic]
    unfold frameBytes
    simp only [show shape 49 = some ([], 80) from rfl, Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left hok49]
    unfold frame ROW_CLAIMS
    simp only [Sequential.pieces, Array.val_to_slice, hbytes_cl, data_cl.property]
    rfl
  obtain ⟨hst50_eq, hmem49⟩ := ordinary_step_in_trace ht (by decide) (by decide) (by decide)
    (by decide) (by decide) hfr49 hstep49
  subst hst50_eq
  have hmem50 := readFinal_in_trace ht relRev.cert_bytes relRev.cert_len 6 0 le_rfl
    { state := H (suffix (H (absorbKey { state := p.state, hash := s } ROW_CLAIMS (Array.to_slice data_cl))) 2),
      hash := s }
    (absG claim + absG rhs * algebraMap F G (absF coin_cl)) z
    (fun j hj => by simpa using hwf_cert j hj) hfold50
  intro k hk
  rw [hmid_eq] at hk
  simp only [List.mem_cons] at hk
  rcases hk with rfl | rfl | rfl | hk'
  · exact hmem49 _ List.mem_cons_self
  · exact hmem49 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact hmem49 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact hmem50 k hk'

private theorem merkle_in_trace {Q : ℕ} {H : Bytes → Block}
    {b : Slice U8} {s : SolanaDigest}
    {l : List (Fin Q)} {t : Exchange.Trace} {log : Run.Recorded (Pin3Wire.mapTrace t) bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log i).isSome}
    {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    {p : PreparedF5W24} {g : BatchValues} {root : Block} {aL cL vL : Layers}
    (h : SHA H) (ht : TraceSound H t) (len : 64472 ≤ b.val.length)
    (prepRev : PreparedRevSpec v2Geometry H (Pin3Wire.mapTrace t) log success leaves (bytes b.val) claims stops z p g)
    (nodes : let r := Online.attempt bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log success leaves
      NodesOrd v2Geometry (Pin3Wire.mapTrace t) r (OnlineV2.ordOf (Pin3Wire.mapTrace t) log (r.w .queries))
        (Pin3Wire.swapMagic (bytes b.val)) aL cL vL)
    (hrun_merkle : merged_merkle_f5 sha b p root s = Result.ok (.Ok ())) :
    ∀ k ∈ callsOf (Observed.merged_merkle_f5 b p root s) H, (k, value (H k)) ∈ t := by
  let t' := Pin3Wire.mapTrace t
  let r_att := Online.attempt bF v2Geometry pack₀ t' log success leaves
  let ordQ := OnlineV2.ordOf t' log (r_att.w .queries)
  let slot := (IOP.order (r_att.w .queries)).trans ordQ.symm
  let linesQ : Fin 21 → Line₁ := fun j => indexOrd v2Geometry m r_att.w ordQ j
  obtain ⟨x_k, y_k, perm, ex, ey, eq_k⟩ := opening_permutation p.queries
  obtain ⟨ok_p, ok_s⟩ := merge_success s b p root x_k y_k ex ey hrun_merkle
  let u_loc : Locations := fun j => (Exchange.line (linesQ (perm j))).val
  let w_loc : Locations := fun j => (linesQ (perm j)).1.val
  have hfull_rec := record_buffer H h s b (by omega) (rootAt p 0) (rootAt p 1) x_k perm true
    (fun j => (eq_k j).1.2) ⟨(Observed.back_merged_tree_pair_f5 _ _ _ _ _).trans ok_p, rfl⟩
  have hfold_rec := record_buffer H h s b (by omega) root root y_k perm false
    (fun j => (eq_k j).2.2) ⟨(Observed.back_merged_tree_f5 _ _ _ _ _).trans ok_s, rfl⟩
  obtain ⟨slots_p, xs_p, ks_p, first_log, rep_p, ox_p, _, p0_eq, p1_eq, ba_p, bc_p⟩ :=
    exact_bound_pair H h s b len _ _ x_k perm u_loc
      (fun j => (eq_k j).1.1.trans (prepRev.queries_ord _))
      (fun j => (Exchange.line _).isLt) hfull_rec
  obtain ⟨slots_f, ys_f, ts_f, last_log, rep_f, oy_f, _, p2_eq, bf_f⟩ :=
    exact_bound_single H h s b len root y_k perm w_loc
      (fun j => by apply (eq_k j).2.1.trans; rw [prepRev.queries_ord, folded_index])
      (fun j => by unfold w_loc; have lt := (linesQ (perm j)).1.isLt; change (linesQ (perm j)).1.val < 524288 at lt; omega)
      hfold_rec
  have hlog_eq : callsOf (Observed.merged_merkle_f5 b p root s) H =
      merkleCalls (leafA true b ∘ perm) (leafB b ∘ perm) (leafA false b ∘ perm) ks_p ts_f := by
    simp only [treePlan, Bool.false_eq_true, ↓reduceIte] at first_log last_log
    rw [tree_suffix _ h _ _ _ _ _ _ ex ey hrun_merkle, first_log, last_log,
      (leaf_lists b perm).1, (leaf_lists b perm).2, merkleCalls, List.append_assoc _ _ ts_f]
  let order' := perm.trans slot.symm
  have heq_slot (j) : slot (order' j) = perm j := slot.apply_symm_apply _
  have hsame_idx (j) : IOP.index v2Geometry m r_att.w (order' j) = linesQ (perm j) := by
    unfold linesQ indexOrd IOP.index
    exact congrArg Subtype.val (Equiv.apply_symm_apply (IOP.order (r_att.w .queries)) (ordQ (perm j)))
  have hfull_loc (j) : u_loc j = loc v2Geometry r_att (order' j) := by rw [loc, hsame_idx]
  have hfold_loc (j) : w_loc j = foldedLoc v2Geometry r_att (order' j) := by rw [foldedLoc, hsame_idx]
  change NodesOrd v2Geometry t' r_att ordQ (Pin3Wire.swapMagic (bytes b.val)) aL cL vL at nodes
  have first_m : Merge t (loc v2Geometry r_att) (fun j => (openingsAt (bytes b.val) (slot j)).1)
      (r_att.script .copy 0).root aL := by
    have h1 := merge_mapTrace nodes.first
    rw [Pin3Wire.mapTrace_involutive] at h1
    simpa only [openingsAt_swapMagic_rc] using h1
  have second_m : Merge t (loc v2Geometry r_att) (fun j => (openingsAt (bytes b.val) (slot j)).2.1)
      (r_att.script .theta 0).root cL := by
    have h1 := merge_mapTrace nodes.second
    rw [Pin3Wire.mapTrace_involutive] at h1
    simpa only [openingsAt_swapMagic_rc] using h1
  have fold_m : Merge t (foldedLoc v2Geometry r_att) (fun j => (openingsAt (bytes b.val) (slot j)).2.2)
      (r_att.script .fold₁ 0).root vL := by
    have h1 := merge_mapTrace nodes.fold
    rw [Pin3Wire.mapTrace_involutive] at h1
    simpa only [openingsAt_swapMagic_rc] using h1
  have ma : Merge t u_loc (leafA true b ∘ perm) (r_att.script .copy 0).root aL :=
    reindex (d := fun j => (openingsAt (bytes b.val) (slot j)).1) order' hfull_loc
      (fun j => congrArg (fun q => (openingsAt (bytes b.val) q).1) (heq_slot j).symm) first_m
  have mc : Merge t u_loc (leafB b ∘ perm) (r_att.script .theta 0).root cL :=
    reindex (d := fun j => (openingsAt (bytes b.val) (slot j)).2.1) order' hfull_loc
      (fun j => congrArg (fun q => (openingsAt (bytes b.val) q).2.1) (heq_slot j).symm) second_m
  have mv : Merge t w_loc (leafA false b ∘ perm) (r_att.script .fold₁ 0).root vL :=
    reindex (d := fun j => (openingsAt (bytes b.val) (slot j)).2.2) order' hfold_loc
      (fun j => congrArg (fun q => (openingsAt (bytes b.val) q).2.2) (heq_slot j).symm) fold_m
  have hmem_leafA : ∀ j : Fin 21, (leafA true b (perm j), value (H (leafA true b (perm j)))) ∈ t := by
    intro j; have hm := (ma.leaves j).2; rwa [ht _ _ hm] at hm
  have hmem_leafB : ∀ j : Fin 21, (leafB b (perm j), value (H (leafB b (perm j)))) ∈ t := by
    intro j; have hm := (mc.leaves j).2; rwa [ht _ _ hm] at hm
  have hmem_leafF : ∀ j : Fin 21, (leafA false b (perm j), value (H (leafA false b (perm j)))) ∈ t := by
    intro j; have hm := (mv.leaves j).2; rwa [ht _ _ hm] at hm
  obtain ⟨_, _, htr_p, _, _⟩ := report_ok rep_p false (by simp)
  obtain ⟨_, _, htr_f, _, _⟩ := report_ok rep_f false (by simp)
  have huniq_cell : ∀ {ys : List Cell}, Sorted ys → ∀ a ∈ ys, ∀ b ∈ ys, a.key.val = b.key.val → a = b := by
    intro ys hs; induction hs with
    | nil => intro _ ha; cases ha
    | @cons hd tl hhd _ ih =>
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd hab (Nat.ne_of_lt (hhd b hb'))
      · exact absurd hab.symm (Nat.ne_of_lt (hhd a ha'))
      · exact ih a ha' b hb' hab
  have hfit_a : FitsLayer xs_p false (aL 0) := by
    intro cell hcell
    have hmem : cell.key.val ∈ active u_loc 0 := by
      rw [← ba_p.1]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨cell, hcell, rfl⟩)
    simp only [active, Finset.mem_image, Finset.mem_univ, true_and, Nat.pow_zero, Nat.div_one] at hmem
    obtain ⟨j, hj⟩ := hmem
    obtain ⟨x, hx, hxk, hxv⟩ := ba_p.2 j
    have hxc : x = cell := huniq_cell ox_p x hx cell hcell (hxk.trans hj)
    subst hxc; rw [hxv, ← hj, ht _ _ (ma.leaves j).2]
  have hfit_c : FitsLayer xs_p true (cL 0) := by
    intro cell hcell
    have hmem : cell.key.val ∈ active u_loc 0 := by
      rw [← bc_p.1]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨cell, hcell, rfl⟩)
    simp only [active, Finset.mem_image, Finset.mem_univ, true_and, Nat.pow_zero, Nat.div_one] at hmem
    obtain ⟨j, hj⟩ := hmem
    obtain ⟨x, hx, hxk, hxv⟩ := bc_p.2 j
    have hxc : x = cell := huniq_cell ox_p x hx cell hcell (hxk.trans hj)
    subst hxc; rw [hxv, ← hj, ht _ _ (mc.leaves j).2]
  have hfit_v : FitsLayer ys_f false (vL 0) := by
    intro cell hcell
    have hmem : cell.key.val ∈ active w_loc 0 := by
      rw [← bf_f.1]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨cell, hcell, rfl⟩)
    simp only [active, Finset.mem_image, Finset.mem_univ, true_and, Nat.pow_zero, Nat.div_one] at hmem
    obtain ⟨j, hj⟩ := hmem
    obtain ⟨x, hx, hxk, hxv⟩ := bf_f.2 j
    have hxc : x = cell := huniq_cell oy_f x hx cell hcell (hxk.trans hj)
    subst hxc; rw [hxv, ← hj, ht _ _ (mv.leaves j).2]
  have harea_a := reindex_area order' hfull_loc (area_swapMagic_rc (by decide) nodes.slots.1)
  have harea_c := reindex_area order' hfull_loc (area_swapMagic_rc (by decide) nodes.slots.2.1)
  have harea_v := reindex_area order' hfold_loc (area_swapMagic_rc (by decide) nodes.slots.2.2)
  have hread_a : (slotBytes slots_p false).drop 0 =
      (List.range' 0 21).flatMap (required u_loc aL) ++ List.replicate (32 * 347 - (siblings u_loc aL).length) 0 := by
    rw [List.drop_zero, ← List.range_eq_range', ← p0_eq]; exact harea_a.2
  have hread_c : (slotBytes slots_p true).drop 0 =
      (List.range' 0 21).flatMap (required u_loc cL) ++ List.replicate (32 * 347 - (siblings u_loc cL).length) 0 := by
    rw [List.drop_zero, ← List.range_eq_range', ← p1_eq]; exact harea_c.2
  have hread_v : (slotBytes slots_f false).drop 0 =
      (List.range' 0 21).flatMap (required w_loc vL) ++ List.replicate (32 * 307 - (siblings w_loc vL).length) 0 := by
    rw [List.drop_zero, ← List.range_eq_range', ← p2_eq]; exact harea_v.2
  have hks_p_in := traverse_keys_in_trace ht htr_p ox_p u_loc aL cL 0 le_rfl ba_p.1
    hfit_a (fun _ => hfit_c) _ _ hread_a (fun _ => hread_c) ma.parents (fun _ => mc.parents)
  have hts_f_in := traverse_keys_in_trace ht htr_f oy_f w_loc vL vL 0 le_rfl bf_f.1
    hfit_v (by simp) _ [] hread_v (by simp) mv.parents (by simp)
  intro k hk
  rw [hlog_eq, merkleCalls] at hk
  simp only [List.mem_append] at hk
  rcases hk with ((h_int | h_kp) | h_of) | h_tf
  · unfold interleaved at h_int
    rw [List.mem_flatMap] at h_int
    obtain ⟨j, _, hj⟩ := h_int
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact hmem_leafA j
    · exact hmem_leafB j
  · exact hks_p_in k h_kp
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h_of
    exact hmem_leafF j
  · exact hts_f_in k h_tf

/-! ### 5. Main reverse completeness + trace containment theorem -/

/-- Reverse completeness + trace containment: under `SHA H`, `TraceSound H t`, `OrderedStates`,
`Uncontested`, the common caller/allocation/library premises, and `WireAcceptance` on
`Pin3Wire.mapTrace t` and `Pin3Wire.swapMagic (bytes b.val)`,
1. `verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())`, and
2. `TraceContains t (value ∘ H) (Requests pub o b s H)`. -/
theorem reverse_ok_and_contains {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest}
    {l : List (Fin Q)} {t : Exchange.Trace} {log : Run.Recorded (Pin3Wire.mapTrace t) bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log i).isSome}
    {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops}
    (h : SHA H) (ht : TraceSound H t)
    (inputs : InputBytesMatch pub o (publicBytes pay env))
    (valid : StatementValid pub) (stmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    (drop : DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (ord : OrderedStates (Pin3Wire.mapTrace t) Q) (unique : Uncontested bF (Pin3Wire.mapTrace t) Q)
    (accept : WireAcceptance log success leaves pay env (Pin3Wire.swapMagic (bytes b.val)) claims stops) :
    verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) ∧
    TraceContains t (value ∘ H) (Requests pub o b s H) := by
  have ht' : TraceSound (pin3H H) (Pin3Wire.mapTrace t) := traceSound_mapTrace ht
  have ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) :=
    verifier_ok_of_wire h ht' inputs valid stmt alloc drop chunks slices widen factor ord unique accept
  refine ⟨ok, ?_⟩
  obtain ⟨⟨parsed, _, first, second, checks⟩, minimal, aL, cL, vL, nodes⟩ := accept
  obtain ⟨z, okParse⟩ := Option.ne_none_iff_exists'.mp parsed
  have hwire := parseProof_implies_wireChecks okParse
  have len : b.val.length = 65372 := by rw [← bytes_length]; exact hwire.1.1
  obtain ⟨p_rev, g_rev, ep_rev, prepRev⟩ := from_proof_with_slices_rev (D := v2Geometry) (layout := v2Layout)
    (success := success) (leaves := leaves) rfl H h ht' inputs valid stmt alloc.semantic
    drop chunks ord unique okParse minimal s checks.semantic checks.distinct
  obtain ⟨msg_rev, claim_rev, rhs_rev, geo_rev, cert_rev, w_rev, root_rev, relRev⟩ :=
    relations_rev_v2 H okParse prepRev nodes checks.check
  obtain ⟨ps, ev, eqReq⟩ := (verifier_execution H h pub o b s _ (.ok (.Ok ()))).mpr ⟨ok, by simp, rfl⟩
  obtain ⟨p, g, msg, claim, rhs, geo, cert, w, root, lines, pre, mid, order, prep, sampled,
    rel, trees, _, _⟩ := accepted_log H h pub o b s ps ev
  have hpg : p = p_rev ∧ g = g_rev := by
    have h1 := prep.1
    rw [Observed.back_PreparedF5W24_from_proof_with_slices, ep_rev, Result.ok.injEq, Prod.mk.injEq] at h1
    exact ⟨(core.result.Result.Ok.inj h1.1).symm, h1.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hpg
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := relations_det rel relRev.rel
  have hks_eq : Requests pub o b s H =
      pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b p root s) H := by
    unfold Requests; rw [← eqReq]; exact order
  have hmid_run : Returns H (Observed.final_sumcheck_checks_f5 p msg claim rhs geo cert s w) (.Ok ()) mid := by
    obtain ⟨run, _, logRuns⟩ := (verifier_execution H h pub o b s _ _).mp ⟨ps, ev, rfl⟩
    obtain ⟨p', g', msg', claim', rhs', geo', cert', w', root', rel', prep', fin', _, order'⟩ :=
      verifier_segments H h pub o b s _
        ⟨(Observed.back_verify_unobserved_with_slices _ _ _ _).trans run, logRuns⟩
    have hps_same := prep.same ⟨prep', rfl⟩
    have hp' : p = p' := core.result.Result.Ok.inj (Prod.mk.inj hps_same.1).1
    have hg' : g = g' := (Prod.mk.inj hps_same.1).2
    subst hp' hg'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := relations_det rel rel'
    have hpre' := hps_same.2
    have hmid_eq : mid = callsOf (Observed.final_sumcheck_checks_f5 p msg claim rhs geo cert s w) H := by
      rw [← hpre'] at order'
      have := order.symm.trans order'
      simpa [List.append_assoc] using this
    rw [hmid_eq]
    exact ⟨fin', rfl⟩
  have hpre_in := prep_in_trace (success := success) (leaves := leaves) h ht inputs ord unique okParse minimal prep
  have hmid_in := mid_in_trace h ht okParse prepRev relRev first second hmid_run
  have hpost_in := merkle_in_trace h ht (by omega) prepRev nodes
    ((Observed.back_merged_merkle_f5 b p root s).symm.trans trees)
  intro k hk
  rw [hks_eq] at hk
  simp only [List.mem_append] at hk
  rcases hk with (hpre | hmid) | hpost
  · exact hpre_in k hpre
  · exact hmid_in k hmid
  · exact hpost_in k hpost

/-- Specialization of `reverse_ok_and_contains` under the 9-definition `library4.py`
`FunsExternal.lean` instantiation, discharging all five library premises via `StdSemantics`. -/
theorem reverse_ok_and_contains_library4 {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest}
    {l : List (Fin Q)} {t : Exchange.Trace} {log : Run.Recorded (Pin3Wire.mapTrace t) bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log i).isSome}
    {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops}
    (h : SHA H) (ht : TraceSound H t)
    (inputs : InputBytesMatch pub o (publicBytes pay env))
    (valid : StatementValid pub) (stmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    (ord : OrderedStates (Pin3Wire.mapTrace t) Q) (unique : Uncontested bF (Pin3Wire.mapTrace t) Q)
    (accept : WireAcceptance log success leaves pay env (Pin3Wire.swapMagic (bytes b.val)) claims stops) :
    verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) ∧
    TraceContains t (value ∘ H) (Requests pub o b s H) :=
  reverse_ok_and_contains h ht inputs valid stmt alloc
    V2.Refine.scratch_drop V2.Refine.chunk_rows V2.Refine.slice_contents
    V2.Refine.three_maps V2.Refine.factors_map ord unique accept

#print axioms reverse_ok_and_contains
#print axioms reverse_ok_and_contains_library4

end V2.Refine.Iff
end
