import ArithOpeningRows
import ReplayFirst
import ReplayParse

noncomputable section
namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Concrete.Dependence
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.R3.FieldOrder V2.Helper3 V2.MultiRho3
open V2.Coupling.Fifteen.Arith.Replay
open Forest.Derivation.Extended.Schedule
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_format f5w24_verify
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full
  Concrete.freeMap Concrete.displacement Concrete.balance Trial.model Trial.pointsOf Online.next
  Wire.points permSeed MultiRho3.logOf fullMerkleLayer R3.FieldOrder.drawAt

private theorem blk_len (b : Block) : b.val.length = 32 := by
  rw [b.property]; rfl

private theorem arr21_len (a : Array U32 21#usize) : a.val.length = 21 := by
  rw [a.property]; rfl

private theorem scanList_full_local (n : ℕ) (xs acc : List U32) (h : acc.length = 21) :
    scanList n xs acc = acc := by
  cases n with
  | zero => rfl
  | succ m => cases xs with
    | nil => rfl
    | cons _ _ => unfold scanList; rw [ite_eq_left h]

private theorem scanList_append_local (m n : ℕ) (xs ys acc : List U32) (h : xs.length = m) :
    scanList (m + n) (xs ++ ys) acc = scanList n ys (scanList m xs acc) := by
  induction m generalizing xs acc with
  | zero =>
    cases xs with
    | nil => simp [scanList]
    | cons _ _ => simp at h
  | succ m ih =>
    cases xs with
    | nil => simp at h
    | cons x rest =>
      simp only [List.length_cons] at h
      rw [show m + 1 + n = (m + n) + 1 by omega, List.cons_append, scanList, scanList]
      by_cases h21 : acc.length = 21
      · rw [ite_eq_left h21, ite_eq_left h21, scanList_full_local _ _ _ h21]
      · rw [ite_eq_right h21, ite_eq_right h21]
        by_cases hmem : x ∈ acc
        · rw [ite_eq_left hmem]; exact ih rest acc (by omega)
        · rw [ite_eq_right hmem]; exact ih rest (acc ++ [x]) (by omega)

private theorem block_idx (b : Block) (idx : Usize) (m : ℕ) (hm : idx.val = m) (hlt : m < 32) :
    Array.index_usize b idx = Result.ok (blockByte b m) := by
  have hlen : m < b.val.length := by rw [blk_len b]; exact hlt
  have h1 : Array.index_usize b idx = Result.ok (b.val[m]'hlen) := by
    simp [Array.index_usize, hm, List.getElem?_eq_getElem hlen]
  rw [h1]; congr 1
  unfold blockByte; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl

private theorem qword_step_exact (b : Block) (a : Array U32 21#usize) (n draws i : Usize)
    (ok : QueriesGood a n) (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8) :
    let cand : U32 := queryWord b i
    ∃ a' n',
      TranscriptF5.queries_loop0_loop0.body b a n draws i =
        Result.ok (ControlFlow.cont (a', n', Usize.wrapping_add draws 1#usize, Usize.wrapping_add i 1#usize)) ∧
      QueriesGood a' n' ∧
      seenQueries a' n' = if cand ∈ seenQueries a n then seenQueries a n else seenQueries a n ++ [cand] := by
  intro cand
  have hdup : ∀ (k : Usize) (hk : k.val ≤ n.val),
      TranscriptF5.queries_loop0_loop0_loop0 a n cand k =
        Result.ok (decide (cand ∈ (seenQueries a n).drop k.val)) := by
    intro k hk
    generalize hrem : n.val - k.val = rem
    induction rem generalizing k with
    | zero =>
      have hke : k.val = n.val := by omega
      have hdrop : (seenQueries a n).drop k.val = [] := by
        apply List.drop_eq_nil_of_le
        rw [seenQueries, List.length_take, arr21_len, Nat.min_eq_left ok.1]; omega
      rw [hdrop]; simp only [List.not_mem_nil, decide_false]
      unfold TranscriptF5.queries_loop0_loop0_loop0; rw [loop]
      simp only [TranscriptF5.queries_loop0_loop0_loop0.body, show ¬ k < n from by change ¬ k.val < n.val; omega,
        ↓reduceIte, bind_ok]
    | succ rem ih =>
      have hlt : k.val < n.val := by omega
      have hka : k.val < a.val.length := by rw [arr21_len]; omega
      have hidx : Array.index_usize a k = Result.ok (a.val[k.val]'hka) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hka]
      have hcons : (seenQueries a n).drop k.val = a.val[k.val]'hka :: (seenQueries a n).drop (k.val + 1) := by
        have hlt_s : k.val < (seenQueries a n).length := by
          rw [seenQueries, List.length_take, arr21_len, Nat.min_eq_left ok.1]; exact hlt
        rw [List.drop_eq_getElem_cons hlt_s]
        congr 1; simp [seenQueries]
      have hnext : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        usize_add_wrap_eq k 1#usize (by change k.val + 1 ≤ 2 ^ 30; omega)
      unfold TranscriptF5.queries_loop0_loop0_loop0; rw [loop]
      unfold TranscriptF5.queries_loop0_loop0_loop0.body
      rw [ite_eq_left (show k < n from hlt), hidx, bind_ok]
      by_cases heq : a.val[k.val]'hka = cand
      · rw [ite_eq_left heq, bind_ok, hcons, heq]; simp
      · rw [ite_eq_right heq, bind_lift, bind_ok, hcons]
        change TranscriptF5.queries_loop0_loop0_loop0 a n cand (Usize.wrapping_add k 1#usize) = _
        rw [ih (Usize.wrapping_add k 1#usize) (by omega) (by omega), hnext]
        simp only [List.mem_cons, show cand ≠ a.val[k.val]'hka from Ne.symm heq, false_or]
  have hlt8 : i < 8#usize := hi
  have hne21 : n ≠ QUERIES := fun h => by
    have hv := congrArg UScalar.val h
    have hq : QUERIES.val = 21 := by unfold QUERIES; rfl
    omega
  have hnd64 : draws ≠ 64#usize := fun h => by
    have hv := congrArg UScalar.val h; change draws.val = 64 at hv; omega
  have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val :=
    usize_mul_wrap_eq 4#usize i (by change 4 * i.val ≤ 2 ^ 30; omega)
  have h4i1 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize).val = 4 * i.val + 1 := by
    rw [usize_add_wrap_eq _ 1#usize (by rw [h4i]; change 4 * i.val + 1 ≤ 2 ^ 30; omega), h4i]; rfl
  have h4i2 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize).val = 4 * i.val + 2 := by
    rw [usize_add_wrap_eq _ 2#usize (by rw [h4i]; change 4 * i.val + 2 ≤ 2 ^ 30; omega), h4i]; rfl
  have h4i3 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize).val = 4 * i.val + 3 := by
    rw [usize_add_wrap_eq _ 3#usize (by rw [h4i]; change 4 * i.val + 3 ≤ 2 ^ 30; omega), h4i]; rfl
  have r0 : Array.index_usize b (Usize.wrapping_mul 4#usize i) = Result.ok (blockByte b (4 * i.val)) :=
    block_idx b _ (4 * i.val) h4i (by omega)
  have r1 : Array.index_usize b (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize) =
      Result.ok (blockByte b (4 * i.val + 1)) :=
    block_idx b _ (4 * i.val + 1) h4i1 (by omega)
  have r2 : Array.index_usize b (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize) =
      Result.ok (blockByte b (4 * i.val + 2)) :=
    block_idx b _ (4 * i.val + 2) h4i2 (by omega)
  have r3 : Array.index_usize b (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize) =
      Result.ok (blockByte b (4 * i.val + 3)) :=
    block_idx b _ (4 * i.val + 3) h4i3 (by omega)
  have hdup0 := hdup 0#usize (Nat.zero_le _)
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at hdup0
  have hcand_lt : cand.val < 2097152 := by
    have htl : TREE_LEVELS = 21#usize := by unfold TREE_LEVELS; rfl
    have hmask : (U32.wrapping_sub (U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS)) 1#u32).val = 2097151 := by
      rw [htl]
      have hcast : UScalar.cast .U32 21#usize = 21#u32 := by
        apply UScalar.val_eq_imp; simp [UScalar.cast]; rfl
      rw [hcast]; decide
    have hbv : cand.val = (blockWord32 b (4 * i.val)).val &&& 2097151 := by
      change ((blockWord32 b (4 * i.val)).bv &&& (U32.wrapping_sub (U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS)) 1#u32).bv).toNat = _
      rw [BitVec.toNat_and]
      exact congrArg ((blockWord32 b (4 * i.val)).val &&& ·) hmask
    rw [hbv]; exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
  have hcand_eq : (core.num.U32.from_le_bytes (Array.make 4#usize
      [blockByte b (4 * i.val), blockByte b (4 * i.val + 1),
       blockByte b (4 * i.val + 2), blockByte b (4 * i.val + 3)]) &&&
      U32.wrapping_sub (U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS)) 1#u32) = cand := rfl
  by_cases hmem : cand ∈ seenQueries a n
  · refine ⟨a, n, ?_, ok, by rw [ite_eq_left hmem]⟩
    unfold TranscriptF5.queries_loop0_loop0.body
    simp only [hlt8, hne21, hnd64, ↓reduceIte, bind_lift, r0, r1, r2, r3, bind_ok]
    rw [hcand_eq, hdup0, bind_ok, decide_eq_true hmem]
    simp only [↓reduceIte, bind_ok]
    rfl
  · obtain ⟨a', hup, ha'_at, ha'_ne⟩ := array_update_ok a n cand (by change n.val < 21; exact hn)
    let n' := Usize.wrapping_add n 1#usize
    have hn' : n'.val = n.val + 1 := usize_add_wrap_eq n 1#usize (by change n.val + 1 ≤ 2 ^ 30; omega)
    have hseen' : seenQueries a' n' = seenQueries a n ++ [cand] := by
      unfold seenQueries
      rw [hn', List.take_add_one, List.getElem?_eq_getElem (by rw [arr21_len]; omega)]
      have htake : a'.val.take n.val = a.val.take n.val := by
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        have hkn : k < n.val := by simp at hk1; omega
        rw [List.getElem_take, List.getElem_take]
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]; exact ha'_ne k (by omega))
      have hat : a'.val[n.val]'(by rw [arr21_len]; omega) = cand :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact ha'_at)
      rw [htake, hat]; rfl
    have hgood' : QueriesGood a' n' := by
      refine ⟨by omega, ?_, ?_⟩
      · rw [hseen', List.nodup_append]
        exact ⟨ok.2.1, List.nodup_singleton _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; intro h; exact hmem (h ▸ hx)⟩
      · intro c hc; rw [hseen', List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact ok.2.2 c hc
        · exact hcand_lt
    refine ⟨a', n', ?_, hgood', by rw [ite_eq_right hmem]; exact hseen'⟩
    unfold TranscriptF5.queries_loop0_loop0.body
    simp only [hlt8, hne21, hnd64, ↓reduceIte, bind_lift, r0, r1, r2, r3, bind_ok]
    rw [hcand_eq, hdup0, bind_ok, decide_eq_false hmem]
    simp only [Bool.false_eq_true, ↓reduceIte, hup, bind_ok]
    rfl

private theorem qwords_stop_iff (b : Block) (a : Array U32 21#usize) (n draws i : Usize) (k : ℕ)
    (ok : QueriesGood a n) (hd : draws.val + k ≤ 64) (hi : i.val + k = 8) :
    ∃ u v w stop,
      TranscriptF5.queries_loop0_loop0 a n draws b i = Result.ok (u, v, w, stop) ∧
      QueriesGood u v ∧
      (if stop then v.val = 21 else w.val = draws.val + k) ∧
      seenQueries u v = scanList k (queryWords b i k) (seenQueries a n) ∧
      (stop = true ↔ 0 < k ∧ 21 ≤ ((seenQueries a n).toFinset ∪ ((queryWords b i k).take (k - 1)).toFinset).card) := by
  induction k generalizing a n draws i with
  | zero =>
    have he : i = 8#usize := UScalar.val_eq_imp _ _ (by change i.val = 8; omega)
    subst he
    refine ⟨a, n, draws, false, ?_, ok, rfl, rfl, by simp⟩
    unfold TranscriptF5.queries_loop0_loop0; rw [loop]
    simp only [TranscriptF5.queries_loop0_loop0.body, lt_self_iff_false, ↓reduceIte, bind_ok]
  | succ k ih =>
    have hlt : i.val < 8 := by omega
    have hlen_a : (seenQueries a n).length = n.val := by
      rw [seenQueries, List.length_take, arr21_len, Nat.min_eq_left ok.1]
    have hcard_a : (seenQueries a n).toFinset.card = n.val := by
      rw [List.toFinset_card_of_nodup ok.2.1, hlen_a]
    by_cases hfull : n.val = 21
    · have he : n = 21#usize := UScalar.val_eq_imp _ _ hfull
      subst he
      have hlen21 : (seenQueries a 21#usize).length = 21 := by rw [hlen_a, hfull]
      refine ⟨a, 21#usize, draws, true, ?_, ok, rfl, (scanList_full_local _ _ _ hlen21).symm, ?_⟩
      · unfold TranscriptF5.queries_loop0_loop0; rw [loop]
        simp only [TranscriptF5.queries_loop0_loop0.body, QUERIES, show i < 8#usize from hlt, ↓reduceIte, bind_ok]
      · simp only [true_iff, Nat.zero_lt_succ, true_and]
        have h21 : (seenQueries a 21#usize).toFinset.card = 21 := by
          rw [List.toFinset_card_of_nodup ok.2.1, hlen21]
        have hle : (seenQueries a 21#usize).toFinset.card ≤
            ((seenQueries a 21#usize).toFinset ∪ ((queryWords b i (k + 1)).take k).toFinset).card :=
          Finset.card_le_card Finset.subset_union_left
        exact Nat.le_trans (le_of_eq h21.symm) hle
    · have hn : n.val < 21 := lt_of_le_of_ne ok.1 hfull
      obtain ⟨a', n', hbody, hok', hseen'⟩ := qword_step_exact b a n draws i ok hn (by omega) hlt
      have hdd : (Usize.wrapping_add draws 1#usize).val = draws.val + 1 :=
        usize_add_wrap_eq draws 1#usize (by change draws.val + 1 ≤ 2 ^ 30; omega)
      have hii : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_wrap_eq i 1#usize (by change i.val + 1 ≤ 2 ^ 30; omega)
      obtain ⟨u, v, w, stop, hrun, hg, hpost, hscan, hiff⟩ :=
        ih a' n' (Usize.wrapping_add draws 1#usize) (Usize.wrapping_add i 1#usize) hok' (by omega) (by omega)
      have hqw_head : queryWords b i (k + 1) = queryWord b i :: queryWords b (Usize.wrapping_add i 1#usize) k := rfl
      refine ⟨u, v, w, stop, ?_, hg, ?_, ?_, ?_⟩
      · unfold TranscriptF5.queries_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrun
      · rwa [hdd, show draws.val + 1 + k = draws.val + (k + 1) by omega] at hpost
      · rw [hqw_head, scanList, ite_eq_right (by omega : (seenQueries a n).length ≠ 21), hscan, hseen']
        by_cases hm : queryWord b i ∈ seenQueries a n <;> simp [hm]
      · rw [hiff]
        cases k with
        | zero =>
          simp only [Nat.lt_irrefl, false_and, Nat.zero_lt_succ, true_and, Nat.add_sub_cancel,
            List.take_zero, List.toFinset_nil, Finset.union_empty, hcard_a]
          exact ⟨False.elim, fun h => by omega⟩
        | succ k' =>
          simp only [Nat.zero_lt_succ, true_and, Nat.add_sub_cancel]
          rw [hqw_head, List.take_succ_cons, List.toFinset_cons]
          have hun : (seenQueries a' n').toFinset = insert (queryWord b i) (seenQueries a n).toFinset := by
            rw [hseen']; split_ifs with hm
            · exact (Finset.insert_eq_of_mem (List.mem_toFinset.mpr hm)).symm
            · ext x; simp [or_comm]
          rw [hun, Finset.insert_union, Finset.union_insert]

private theorem earliest_prop {n : ℕ} (p : Fin (n + 1) → Prop) (h : (Online.earliest p).val ≠ n) :
    p (Online.earliest p) := by
  unfold Online.earliest at h ⊢
  dsimp only at h ⊢
  by_cases hne : (Finset.univ.filter p).Nonempty
  · rw [dite_eq_left hne]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · rw [dite_eq_right hne] at h; exact absurd rfl h

private theorem earliest_le {n : ℕ} (p : Fin (n + 1) → Prop) (k : Fin (n + 1)) (hk : p k) :
    (Online.earliest p).val ≤ k.val := by
  unfold Online.earliest; dsimp only
  have hmem : k ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  have hne : (Finset.univ.filter p).Nonempty := ⟨k, hmem⟩
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ hmem

/-- Exact query-scan stop block and Row 35 (`rho` and `state_after35`) for `TranscriptF5.queries`
and `TranscriptF5.scalar_f` against the model log `L`. -/
theorem queries_stop_and_row35_eq_log {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : MultiRho3.Hash) (hO : DigestSpec inst hash (block ∘ H))
    (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (q_samp : Sample) (hq_samp : chooseSet (challenges (replies L i)).1.2 = some q_samp)
    (fm_b : Slice U8) (hfm_len : fm_b.val.length = 2560)
    (hfm_key : (block ∘ H) (transcriptAbsorbKey (block (replies L i 203)) 34#u8 fm_b) = block (replies L i 204))
    (hscan_ok : ∃ hlen : (scanList 64 (queryOutputs (block ∘ H) 8 (block (replies L i 204))) []).length = 21,
      ∀ j : Fin 21, ((scanList 64 (queryOutputs (block ∘ H) 8 (block (replies L i 204))) [])[j.val]'(by rw [hlen]; exact j.isLt)).val =
        (Exchange.line (Wire.indices L i j)).val) :
    let rawP := replies L i
    let s := (Online.stops e₀ rawP).scan
    ∃ (u_q : Array U32 21#usize) (t5 t6 : TranscriptF5 H_t) (rho : Quintic),
      TranscriptF5.queries inst { state := block (rawP 203), hash } 34#u8 fm_b =
        Result.ok (core.result.Result.Ok u_q, t5) ∧
      t5.state = block (rawP ⟨206 + 2 * s.val, by have := s.isLt; omega⟩) ∧
      t5.hash = hash ∧
      (∀ j : Fin 21, (u_q.val[j.val]'(by rw [u_q.property]; exact j.isLt)).val =
        (Exchange.line (Wire.indices L i j)).val) ∧
      TranscriptF5.scalar_f inst t5 35#u8 (Array.to_slice (Std.Array.empty U8)) false =
        Result.ok (rho, t6) ∧
      CanonF rho ∧ absF rho = Online.Wire.scalar e₀ rawP 222 ∧
      t6.state = block (rawP 223) := by
  intro rawP s
  let O : Bytes → Block := block ∘ H
  let d_q : Block := block (rawP 204)
  let toU32 : Line₁ → U32 := fun li => UScalar.ofNatCore (Exchange.line li).val (by
    have := (Exchange.line li).isLt; change _ < 2 ^ 32; omega)
  have htoU32_inj : Function.Injective toU32 := fun x y hxy => by
    have hv := congrArg UScalar.val hxy
    simp only [toU32, UScalar.ofNatCore_val_eq] at hv
    exact Exchange.line.injective (Fin.ext hv)
  have hq_all := queryOutputs_eq_challenges H a t actOf hv W i L hL hlive hcirc
  have hs_next : queryAfterBlocks O (s.val + 1) d_q = block (rawP ⟨206 + 2 * s.val, by have := s.isLt; omega⟩) := by
    have hsplit : ∀ (m : ℕ) (x : Block), queryAfterBlocks O (m + 1) x = O (octets (value (queryAfterBlocks O m x)) ++ [2]) := by
      intro m; induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; exact ih (O (octets (value x) ++ [2]))
    rw [hsplit s.val d_q, (hq_all s.val le_rfl).1]
    have hneed := needed_lt_221 W L i hlive hcirc (206 + 2 * s.val) (by have := s.isLt; omega)
    have hop : operation (Online.stops e₀ rawP) (206 + 2 * s.val) = .readAt [2] := by
      unfold operation
      have h4 : 206 + 2 * s.val < 221 := by have := s.isLt; omega
      have h5 : (206 + 2 * s.val - 205) / 2 ≤ (Online.stops e₀ rawP).scan.val := by change (206 + 2 * s.val - 205) / 2 ≤ s.val; omega
      have h6 : (206 + 2 * s.val) % 2 ≠ 1 := by omega
      simp only [h4, h6, ↓reduceIte,
        show ¬ (206 + 2 * s.val = 0) by omega,
        show ¬ (206 + 2 * s.val < 82) by omega, show ¬ (206 + 2 * s.val = 82) by omega,
        show ¬ (206 + 2 * s.val < 131) by omega, show ¬ (206 + 2 * s.val = 131) by omega,
        show ¬ (206 + 2 * s.val = 132) by omega, show ¬ (206 + 2 * s.val = 133) by omega,
        show ¬ (206 + 2 * s.val < 192) by omega, show ¬ (206 + 2 * s.val = 192) by omega,
        show ¬ (206 + 2 * s.val < 196) by omega, show ¬ (206 + 2 * s.val < 200) by omega,
        show ¬ (206 + 2 * s.val < 204) by omega, show ¬ (206 + 2 * s.val = 204) by omega]
      rw [dite_eq_right id, ite_eq_left h5]
    have hpar : parentAt (Online.stops e₀ rawP) (206 + 2 * s.val) = 204 + 2 * s.val := by
      unfold parentAt endAt
      have h4 : 206 + 2 * s.val < 221 := by have := s.isLt; omega
      simp only [show ¬ (206 + 2 * s.val ≤ 192) by omega, show ¬ (206 + 2 * s.val < 204) by omega,
        show ¬ (206 + 2 * s.val = 204) by omega, h4, ↓reduceIte]
      omega
    have hnext : Online.next e₀ ⟨a.bytes, realArith e₀ a t actOf⟩ W L
        (.inr (i, ⟨206 + 2 * s.val, by have := s.isLt; omega⟩)) =
        some (octets (rawP ⟨204 + 2 * s.val, by have := s.isLt; omega⟩) ++ [2]) := by
      rw [Online.next, ite_eq_left hneed]; unfold Online.transcript; dsimp only
      rw [dite_eq_right (by omega), hop]
      have hidx : (⟨parentAt (Online.stops e₀ rawP) (206 + 2 * s.val),
          (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by have := s.isLt; omega)⟩ : Fin 245) =
          ⟨204 + 2 * s.val, by have := s.isLt; omega⟩ := Fin.ext hpar
      rw [hidx]
    subst hL
    obtain ⟨hrep, _⟩ := replies_logOf_eq H a t actOf hv W i ⟨206 + 2 * s.val, by have := s.isLt; omega⟩ _ hnext
    change block (H (octets (value (block (rawP ⟨204 + 2 * s.val, _⟩))) ++ [2])) = _
    rw [roundtrip, ← hrep]
  have hscan_card : ∀ (n : ℕ) (xs acc : List U32),
      acc.Nodup → acc.length ≤ 21 → n = xs.length →
      (scanList n xs acc).Nodup ∧
      (scanList n xs acc).length = min 21 (acc.toFinset ∪ xs.toFinset).card ∧
      (scanList n xs acc).toFinset ⊆ acc.toFinset ∪ xs.toFinset := by
    intro n; induction n with
    | zero =>
      intro xs acc hnd hle hlen
      cases xs with
      | nil =>
        simp only [scanList, List.toFinset_nil, Finset.union_empty, List.toFinset_card_of_nodup hnd,
          Nat.min_eq_right hle, hnd, Finset.Subset.refl, and_self]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs acc hnd hle hlen
      cases xs with
      | nil => simp at hlen
      | cons c rest =>
        simp only [List.length_cons] at hlen
        rw [scanList, List.toFinset_cons]
        by_cases h21 : acc.length = 21
        · rw [ite_eq_left h21]
          have hca : acc.toFinset.card = 21 := by rw [List.toFinset_card_of_nodup hnd, h21]
          have hge : 21 ≤ (acc.toFinset ∪ insert c rest.toFinset).card := by
            rw [← hca]; exact Finset.card_le_card Finset.subset_union_left
          exact ⟨hnd, by rw [h21, Nat.min_eq_left hge], Finset.subset_union_left⟩
        · rw [ite_eq_right h21]
          by_cases hmem : c ∈ acc
          · rw [ite_eq_left hmem]
            have hun : acc.toFinset ∪ insert c rest.toFinset = acc.toFinset ∪ rest.toFinset := by
              rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hmem))]
            rw [hun]; exact ih rest acc hnd hle (by omega)
          · rw [ite_eq_right hmem]
            have hnd' : (acc ++ [c]).Nodup := by
              rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton _, fun x hx y hy => by
                simp only [List.mem_singleton] at hy; subst hy; intro h; exact hmem (h ▸ hx)⟩
            have hun : (acc ++ [c]).toFinset ∪ rest.toFinset = acc.toFinset ∪ insert c rest.toFinset := by
              ext x; simp [or_left_comm]
            have hrec := ih rest (acc ++ [c]) hnd' (by simp; omega) (by omega)
            rwa [hun] at hrec
  have hblocks : ∀ (rem : ℕ) (k : Usize) (hk : k.val + rem = s.val + 1) (hrem_pos : 0 < rem)
      (a_q : Array U32 21#usize) (n_q draws_q : Usize) (buf : Array U8 33#usize) (old : Block),
      QueriesGood a_q n_q →
      draws_q.val = 8 * k.val →
      (seenQueries a_q n_q).toFinset =
        ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * k.val)).image (challenges rawP).1.2).image toU32 →
      (∀ b : Fin 8, b.val < k.val →
        ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * b.val + 7)).image (challenges rawP).1.2).card < 21) →
      ∃ u v,
        TranscriptF5.queries_loop0 inst hash a_q n_q draws_q buf old (queryAfterBlocks O k.val d_q) k =
          Result.ok (u, v, queryAfterBlocks O (s.val + 1) d_q) ∧
        QueriesGood u v ∧
        seenQueries u v = scanList (8 * rem) (queryOutputs O rem (queryAfterBlocks O k.val d_q)) (seenQueries a_q n_q) := by
    intro rem
    induction rem with
    | zero => intro _ _ hrem_pos; exact False.elim (Nat.lt_irrefl 0 hrem_pos)
    | succ rem ih =>
      intro k hk _ a_q n_q draws_q buf old hok_q hdraws_q hseen_fin hlt_prev
      have hk_le_s : k.val ≤ s.val := by omega
      have hk8 : k.val < 8 := by have := s.isLt; omega
      have hd_lt : draws_q.val + 8 ≤ 64 := by omega
      obtain ⟨slot, back, ea, ca, ra⟩ := prefix_copy buf (by decide) (queryAfterBlocks O k.val d_q)
      let x := back (Array.to_slice (queryAfterBlocks O k.val d_q))
      obtain ⟨y, ey, ry⟩ := set_byte x 32#usize 1#u8 (by decide)
      obtain ⟨z, ez, rz⟩ := set_byte y 32#usize 2#u8 (by decide)
      have hdrop1 : (buf.val.drop 32).length = 1 := by simp [buf.property]
      obtain ⟨b0, hb0⟩ : ∃ b0, buf.val.drop 32 = [b0] := by
        match h : buf.val.drop 32 with
        | [b0] => exact ⟨b0, rfl⟩
        | [] | _ :: _ :: _ => simp [h] at hdrop1
      have hx_val : x.val = (queryAfterBlocks O k.val d_q).val ++ [b0] := by
        change (back (Array.to_slice _)).val = _; rw [ra, hb0]
      have hy_bytes : ProverRefine2.bytes y.val = octets (value (queryAfterBlocks O k.val d_q)) ++ [1] := by
        rw [ry, hx_val, List.set_append, ite_eq_right (by change ¬ 32 < (queryAfterBlocks O k.val d_q).val.length; rw [blk_len]; decide)]
        rw [show (32#usize).val - (queryAfterBlocks O k.val d_q).val.length = 0 by rw [blk_len]; decide]
        simp only [List.set, bytes_append, octets_value]; rfl
      have hz_bytes : ProverRefine2.bytes z.val = octets (value (queryAfterBlocks O k.val d_q)) ++ [2] := by
        rw [rz, ry, List.set_set, hx_val, List.set_append, ite_eq_right (by change ¬ 32 < (queryAfterBlocks O k.val d_q).val.length; rw [blk_len]; decide)]
        rw [show (32#usize).val - (queryAfterBlocks O k.val d_q).val.length = 0 by rw [blk_len]; decide]
        simp only [List.set, bytes_append, octets_value]; rfl
      let blk1 := O (octets (value (queryAfterBlocks O k.val d_q)) ++ [1])
      let st1 := O (octets (value (queryAfterBlocks O k.val d_q)) ++ [2])
      have hst1_eq : st1 = queryAfterBlocks O (k.val + 1) d_q := by
        have hsp : ∀ (m : ℕ) (x : Block), queryAfterBlocks O (m + 1) x = O (octets (value (queryAfterBlocks O m x)) ++ [2]) := by
          intro m; induction m with | zero => intro x; rfl | succ m ihm => intro x; exact ihm _
        exact (hsp k.val d_q).symm
      obtain ⟨u, v, w, stop, hrun, hg, hpost, hscan, hiff⟩ :=
        qwords_stop_iff blk1 a_q n_q draws_q 0#usize 8 hok_q hd_lt (by decide)
      have hqw_eq : queryWords blk1 0#usize 8 =
          List.ofFn (fun j : Fin 8 => toU32 ((challenges rawP).1.2 (finProdFinEquiv (m := 8) (n := 8) (⟨k.val, hk8⟩, j)))) :=
        (hq_all k.val hk_le_s).2 hk8
      have hqw_take7 : ((queryWords blk1 0#usize 8).take 7).toFinset =
          ((Finset.univ.filter (fun j : Fin 64 => 8 * k.val ≤ j.val ∧ j.val < 8 * k.val + 7)).image
            (challenges rawP).1.2).image toU32 := by
        rw [hqw_eq]
        ext c; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hc
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
          have hlt7 : idx < 7 := by simp at hidx; exact hidx
          rw [List.getElem_take, List.getElem_ofFn]
          refine ⟨(challenges rawP).1.2 ⟨8 * k.val + idx, by omega⟩, ⟨⟨8 * k.val + idx, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩, ?_⟩
          apply congrArg (fun x => toU32 ((challenges rawP).1.2 x))
          apply Fin.ext; simp [finProdFinEquiv]; omega
        · rintro ⟨_, ⟨j, ⟨hj1, hj2⟩, rfl⟩, rfl⟩
          have hidx : j.val - 8 * k.val < ((List.ofFn fun j_1 : Fin 8 => toU32 ((challenges rawP).1.2 (finProdFinEquiv (⟨k.val, hk8⟩, j_1)))).take 7).length := by
            simp; omega
          have hget : ((List.ofFn fun j_1 : Fin 8 => toU32 ((challenges rawP).1.2 (finProdFinEquiv (⟨k.val, hk8⟩, j_1)))).take 7)[j.val - 8 * k.val]'hidx =
              toU32 ((challenges rawP).1.2 j) := by
            rw [List.getElem_take, List.getElem_ofFn]
            apply congrArg (fun x => toU32 ((challenges rawP).1.2 x))
            apply Fin.ext; simp [finProdFinEquiv]; omega
          rw [← hget]; exact List.getElem_mem hidx
      have hunion7 : (seenQueries a_q n_q).toFinset ∪ ((queryWords blk1 0#usize 8).take 7).toFinset =
          ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * k.val + 7)).image (challenges rawP).1.2).image toU32 := by
        rw [hseen_fin, hqw_take7, ← Finset.image_union, ← Finset.image_union]
        congr 2; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hcard7 : ((seenQueries a_q n_q).toFinset ∪ ((queryWords blk1 0#usize 8).take 7).toFinset).card =
          ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * k.val + 7)).image (challenges rawP).1.2).card := by
        rw [hunion7, Finset.card_image_of_injective _ htoU32_inj]
      have hstep_body : TranscriptF5.queries_loop0.body inst hash a_q n_q draws_q buf old (queryAfterBlocks O k.val d_q) k =
          Result.ok (if stop then ControlFlow.done (u, v, st1)
                     else ControlFlow.cont (u, v, w, z, blk1, st1, Usize.wrapping_add k 1#usize)) := by
        unfold TranscriptF5.queries_loop0.body
        dsimp only [x] at ey
        have hrun' : TranscriptF5.queries_loop0_loop0 a_q n_q draws_q
            (block (H (octets (value (queryAfterBlocks (block ∘ H) k.val d_q)) ++ [1]))) 0#usize = Result.ok (u, v, w, stop) := hrun
        simp only [show k < 8#usize from hk8, ↓reduceIte, ea, ca, ey, ez,
          Aeneas.Std.uncurry, bind_ok, bind_lift, hO.2, key_one, Array.val_to_slice,
          hy_bytes, hz_bytes, hrun']
        cases stop <;> simp [blk1, st1, O, hrun']
      cases rem with
      | zero =>
        have hks : k.val = s.val := by omega
        by_cases hstop : stop = true
        · refine ⟨u, v, ?_, hg, ?_⟩
          · unfold TranscriptF5.queries_loop0; rw [loop]; dsimp only
            rw [hstep_body, hstop]; simp only [↓reduceIte, bind_ok, hst1_eq, hks]
          · rw [hscan, show 8 * 1 = 8 by decide, queryOutputs, queryOutputs, List.append_nil]
        · have hsf : stop = false := Bool.eq_false_iff.mpr hstop
          have hlt7 : ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * s.val + 7)).image (challenges rawP).1.2).card < 21 := by
            rw [← hks, ← hcard7]; by_contra hge
            exact hstop (hiff.mpr ⟨by decide, Nat.le_of_not_lt hge⟩)
          have hs7 : s.val = 7 := by
            by_contra hne
            have hp := earliest_prop (fun m : Fin 8 =>
              21 ≤ ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * m.val + 7)).image (challenges rawP).1.2).card) hne
            change 21 ≤ ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * s.val + 7)).image (challenges rawP).1.2).card at hp
            omega
          have hk1 : Usize.wrapping_add k 1#usize = 8#usize :=
            UScalar.val_eq_imp _ _ (by rw [usize_add_wrap_eq k 1#usize (by change k.val + 1 ≤ 2 ^ 30; omega)]; change k.val + 1 = 8; omega)
          refine ⟨u, v, ?_, hg, ?_⟩
          · unfold TranscriptF5.queries_loop0; rw [loop]; dsimp only
            rw [hstep_body, hsf]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hk1]
            rw [loop]; dsimp only
            simp only [TranscriptF5.queries_loop0.body, lt_self_iff_false, ↓reduceIte, bind_ok, hst1_eq, hks]
          · rw [hscan, show 8 * 1 = 8 by decide, queryOutputs, queryOutputs, List.append_nil]
      | succ rem' =>
        have hk_lt_s : k.val < s.val := by omega
        have hlt7 : ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * k.val + 7)).image (challenges rawP).1.2).card < 21 := by
          by_contra hge
          have hle_s := earliest_le (fun m : Fin 8 =>
            21 ≤ ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * m.val + 7)).image (challenges rawP).1.2).card)
            ⟨k.val, hk8⟩ (Nat.le_of_not_lt hge)
          change s.val ≤ k.val at hle_s
          omega
        have hsf : stop = false := by
          by_contra hne
          have hst : stop = true := by cases stop <;> simp_all
          have h21 := (hiff.mp hst).2
          rw [hcard7] at h21; omega
        have hw_val : w.val = 8 * (k.val + 1) := by
          rw [hsf] at hpost; simp only [Bool.false_eq_true, ↓reduceIte] at hpost; omega
        have hk1_val : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
          usize_add_wrap_eq k 1#usize (by change k.val + 1 ≤ 2 ^ 30; omega)
        have hqw_all : (queryWords blk1 0#usize 8).toFinset =
            ((Finset.univ.filter (fun j : Fin 64 => 8 * k.val ≤ j.val ∧ j.val < 8 * (k.val + 1))).image
              (challenges rawP).1.2).image toU32 := by
          rw [hqw_eq]
          ext c; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hc
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
            have hlt8 : idx < 8 := by simp at hidx; exact hidx
            rw [List.getElem_ofFn]
            refine ⟨(challenges rawP).1.2 ⟨8 * k.val + idx, by omega⟩, ⟨⟨8 * k.val + idx, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩, ?_⟩
            apply congrArg (fun x => toU32 ((challenges rawP).1.2 x))
            apply Fin.ext; simp [finProdFinEquiv]; omega
          · rintro ⟨_, ⟨j, ⟨hj1, hj2⟩, rfl⟩, rfl⟩
            have hidx : j.val - 8 * k.val < (List.ofFn fun j_1 : Fin 8 => toU32 ((challenges rawP).1.2 (finProdFinEquiv (⟨k.val, hk8⟩, j_1)))).length := by
              simp; omega
            have hget : (List.ofFn fun j_1 : Fin 8 => toU32 ((challenges rawP).1.2 (finProdFinEquiv (⟨k.val, hk8⟩, j_1))))[j.val - 8 * k.val]'hidx =
                toU32 ((challenges rawP).1.2 j) := by
              rw [List.getElem_ofFn]
              apply congrArg (fun x => toU32 ((challenges rawP).1.2 x))
              apply Fin.ext; simp [finProdFinEquiv]; omega
            rw [← hget]; exact List.getElem_mem hidx
        have hunion8 : (seenQueries a_q n_q).toFinset ∪ (queryWords blk1 0#usize 8).toFinset =
            ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * (k.val + 1))).image (challenges rawP).1.2).image toU32 := by
          rw [hseen_fin, hqw_all, ← Finset.image_union, ← Finset.image_union]
          congr 2; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hseen_u_fin : (seenQueries u v).toFinset =
            ((Finset.univ.filter (fun j : Fin 64 => j.val < 8 * (k.val + 1))).image (challenges rawP).1.2).image toU32 := by
          rw [hscan]
          have hlen8 : (queryWords blk1 0#usize 8).length = 8 := by rw [hqw_eq]; simp
          have hcard_le : ((seenQueries a_q n_q).toFinset ∪ (queryWords blk1 0#usize 8).toFinset).card ≤ 21 := by
            have hsub7 : (queryWords blk1 0#usize 8).toFinset ⊆
                ((queryWords blk1 0#usize 8).take 7).toFinset ∪ {(queryWords blk1 0#usize 8)[7]'(by omega)} := by
              intro c hc
              rw [List.mem_toFinset] at hc
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
              by_cases h7 : idx < 7
              · apply Finset.mem_union_left; rw [List.mem_toFinset]
                have hgt : ((queryWords blk1 0#usize 8).take 7)[idx]'(by simp [hlen8]; exact h7) = (queryWords blk1 0#usize 8)[idx]'hidx := by
                  rw [List.getElem_take]
                rw [← hgt]; exact List.getElem_mem _
              · apply Finset.mem_union_right; rw [Finset.mem_singleton]
                have hi7 : idx = 7 := by omega
                subst hi7; rfl
            have hle_u := Finset.card_le_card (Finset.union_subset_union_right (s := (seenQueries a_q n_q).toFinset) hsub7)
            rw [← Finset.union_assoc] at hle_u
            have hadd1 := Finset.card_union_le ((seenQueries a_q n_q).toFinset ∪ ((queryWords blk1 0#usize 8).take 7).toFinset)
              {(queryWords blk1 0#usize 8)[7]'(by omega)}
            rw [Finset.card_singleton, hcard7] at hadd1
            omega
          have hsc := hscan_card 8 (queryWords blk1 0#usize 8) (seenQueries a_q n_q) hok_q.2.1
            (by rw [seenQueries, List.length_take, arr21_len, Nat.min_eq_left hok_q.1]; exact hok_q.1) hlen8.symm
          have hcard_eq : (scanList 8 (queryWords blk1 0#usize 8) (seenQueries a_q n_q)).toFinset.card =
              ((seenQueries a_q n_q).toFinset ∪ (queryWords blk1 0#usize 8).toFinset).card := by
            rw [List.toFinset_card_of_nodup hsc.1, hsc.2.1, Nat.min_eq_right hcard_le]
          rw [Finset.eq_of_subset_of_card_le hsc.2.2 (le_of_eq hcard_eq.symm), hunion8]
        obtain ⟨u', v', hrest, hg', hscan'⟩ := ih (Usize.wrapping_add k 1#usize) (by omega) (Nat.zero_lt_succ _) u v w z blk1 hg
          (by rw [hk1_val]; exact hw_val) (by rw [hk1_val]; exact hseen_u_fin)
          (fun b hb => by
            by_cases hbk : b.val < k.val
            · exact hlt_prev b hbk
            · have hbe : b.val = k.val := by omega
              rw [hbe]; exact hlt7)
        rw [hk1_val, ← hst1_eq] at hrest hscan'
        refine ⟨u', v', ?_, hg', ?_⟩
        · unfold TranscriptF5.queries_loop0; rw [loop]; dsimp only
          rw [hstep_body, hsf]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          exact hrest
        · rw [hscan', hscan, show 8 * (rem' + 1 + 1) = 8 + 8 * (rem' + 1) by omega]
          conv_rhs => rw [queryOutputs]
          rw [scanList_append_local 8 (8 * (rem' + 1)) _ _ _ (by rw [hqw_eq]; simp)]
  obtain ⟨u_q, v_q, hloop_ok, hgood_q, hscan_s⟩ := hblocks (s.val + 1) 0#usize (by simp) (Nat.zero_lt_succ _)
    (Array.repeat 21#usize 0#u32) 0#usize 0#usize (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8)
    (by simp [QueriesGood, seenQueries]) rfl
    (by simp [seenQueries]) (fun b hb => by simp at hb)
  obtain ⟨u_q', v_q', last', hq_ref, hgood_q', _, _, hscan8'⟩ :=
    transcript_queries_refines inst O { state := block (rawP 203), hash } hO 34#u8 fm_b (by omega)
  have hq_run : TranscriptF5.queries inst { state := block (rawP 203), hash } 34#u8 fm_b =
      Result.ok (queryResult u_q v_q, { state := block (rawP ⟨206 + 2 * s.val, by have := s.isLt; omega⟩), hash }) := by
    unfold TranscriptF5.queries
    rw [transcript_absorb_refines inst O { state := block (rawP 203), hash } hO 34#u8 fm_b (by omega), bind_ok]
    dsimp only
    rw [show O (transcriptAbsorbKey (block (rawP 203)) 34#u8 fm_b) = d_q from hfm_key]
    change TranscriptF5.queries_loop0 inst hash _ _ _ _ _ d_q 0#usize = _ at hloop_ok
    rw [hloop_ok, bind_ok, hs_next]
    unfold queryResult QUERIES
    by_cases hv : v_q = 21#usize <;> simp [hv]
  have hres_eq : queryResult u_q v_q = queryResult u_q' v_q' := by
    have h := hq_run.symm.trans hq_ref
    have h' : (queryResult u_q v_q, ({ state := block (rawP ⟨206 + 2 * s.val, by have := s.isLt; omega⟩), hash } : TranscriptF5 H_t)) =
        (queryResult u_q' v_q', { state := queryAfterBlocks O (last'.val + 1) (O (transcriptAbsorbKey (block (rawP 203)) 34#u8 fm_b)), hash }) := by
      simpa using h
    exact congrArg Prod.fst h'
  obtain ⟨hslen, hscan_idx⟩ := hscan_ok
  have hseen_len' : (seenQueries u_q' v_q').length = v_q'.val := by
    rw [seenQueries, List.length_take, arr21_len, Nat.min_eq_left hgood_q'.1]
  have hv_eq' : v_q'.val = 21 := by
    rw [← hseen_len', hscan8', show O (transcriptAbsorbKey (block (rawP 203)) 34#u8 fm_b) = block (rawP 204) from hfm_key]
    exact hslen
  have hqr' : queryResult u_q' v_q' = core.result.Result.Ok u_q' := by
    unfold queryResult; rw [ite_eq_left (UScalar.val_eq_imp v_q' 21#usize hv_eq')]
  rw [hqr'] at hres_eq
  have hq_ok_final : TranscriptF5.queries inst { state := block (rawP 203), hash } 34#u8 fm_b =
      Result.ok (core.result.Result.Ok u_q', { state := block (rawP ⟨206 + 2 * s.val, by have := s.isLt; omega⟩), hash }) := by
    rw [hq_run, hres_eq]
  have huq_val : ∀ j : Fin 21,
      (u_q'.val[j.val]'(by rw [u_q'.property]; exact j.isLt)).val = (Exchange.line (Wire.indices L i j)).val := fun j => by
    have h1 : u_q'.val[j.val]'(by rw [u_q'.property]; exact j.isLt) =
        (seenQueries u_q' v_q')[j.val]'(by rw [hseen_len', hv_eq']; exact j.isLt) := by
      simp [seenQueries]
    have hlist : seenQueries u_q' v_q' = scanList 64 (queryOutputs O 8 (block (rawP 204))) [] := by
      rw [hscan8', show O (transcriptAbsorbKey (block (rawP 203)) 34#u8 fm_b) = block (rawP 204) from hfm_key]
    have h2 : (seenQueries u_q' v_q')[j.val]'(by rw [hseen_len', hv_eq']; exact j.isLt) =
        (scanList 64 (queryOutputs O 8 (block (rawP 204))) [])[j.val]'(by rw [hslen]; exact j.isLt) := by
      simp only [hlist]
    rw [h1, h2]
    exact hscan_idx j
  let t5 : TranscriptF5 H_t := { state := block (rawP ⟨206 + 2 * s.val, by have := s.isLt; omega⟩), hash }
  obtain ⟨rho, hrho_ok, hrho_c, hrho_a⟩ :=
    transcript_scalar_f_refines inst O t5 hO 35#u8 (Array.to_slice (Std.Array.empty U8))
      (by simp [Array.val_to_slice, Std.Array.empty])
  have hscan_ne : chooseSet (challenges (replies L i)).1.2 ≠ none := by rw [hq_samp]; exact Option.some_ne_none _
  have hkey35 : transcriptAbsorbKey t5.state 35#u8 (Array.to_slice (Std.Array.empty U8)) =
      octets (rawP ⟨206 + 2 * s.val, by have := s.isLt; omega⟩) ++ [0, (160 + 35).toUInt8] ++ le32 0 := by
    unfold transcriptAbsorbKey transcriptFrame
    simp only [t5, roundtrip, Array.val_to_slice, Std.Array.empty, List.length_nil,
      ProverRefine2.bytes, List.map_nil, List.append_nil, List.append_assoc]
    rfl
  have hnext221 : Online.next e₀ ⟨a.bytes, realArith e₀ a t actOf⟩ W L (.inr (i, ⟨221, by decide⟩)) =
      some (octets (rawP ⟨206 + 2 * s.val, by have := s.isLt; omega⟩) ++ [0, (160 + 35).toUInt8] ++ le32 0) := by
    rw [Online.next, ite_eq_left (needed_lt_224 W L i hlive hcirc hscan_ne 221 (by decide))]
    unfold Online.transcript; dsimp only
    have hop : operation (Online.stops e₀ rawP) 221 = .absorb 35 := by unfold operation; simp [tripleAt]
    have hpar : parentAt (Online.stops e₀ rawP) 221 = 206 + 2 * s.val := by
      unfold parentAt endAt; simp [s]
    have hsh : Exchange.shape 35 = some ([], 0) := by unfold Exchange.shape; simp
    have hbd : Online.body ⟨a.bytes, realArith e₀ a t actOf⟩ W L i 35 0 = [] := by
      unfold Online.body Online.words; simp
    rw [dite_eq_right (by decide), hop]; dsimp only
    rw [hsh, Option.map_some, hbd]
    have hidx : (⟨parentAt (Online.stops e₀ rawP) 221,
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by decide)).trans (by decide)⟩ : Fin 245) =
        ⟨206 + 2 * s.val, by have := s.isLt; omega⟩ := Fin.ext hpar
    rw [hidx]; simp [List.append_assoc]; rfl
  have hnext222 : Online.next e₀ ⟨a.bytes, realArith e₀ a t actOf⟩ W L (.inr (i, ⟨222, by decide⟩)) =
      some (octets (rawP 221) ++ [1]) := by
    rw [Online.next, ite_eq_left (needed_lt_224 W L i hlive hcirc hscan_ne 222 (by decide))]
    unfold Online.transcript; dsimp only
    have hop : operation (Online.stops e₀ rawP) 222 = .readAt [1] := by unfold operation; simp [tripleAt]
    have hpar : parentAt (Online.stops e₀ rawP) 222 = 221 := by unfold parentAt endAt; simp
    rw [dite_eq_right (by decide), hop]
    have hidx : (⟨parentAt (Online.stops e₀ rawP) 222,
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by decide)).trans (by decide)⟩ : Fin 245) = 221 := Fin.ext hpar
    rw [hidx]
  have hnext223 : Online.next e₀ ⟨a.bytes, realArith e₀ a t actOf⟩ W L (.inr (i, ⟨223, by decide⟩)) =
      some (octets (rawP 221) ++ [2]) := by
    rw [Online.next, ite_eq_left (needed_lt_224 W L i hlive hcirc hscan_ne 223 (by decide))]
    unfold Online.transcript; dsimp only
    have hop : operation (Online.stops e₀ rawP) 223 = .readAt [2] := by unfold operation; simp [tripleAt]
    have hpar : parentAt (Online.stops e₀ rawP) 223 = 221 := by unfold parentAt endAt; simp
    rw [dite_eq_right (by decide), hop]
    have hidx : (⟨parentAt (Online.stops e₀ rawP) 223,
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by decide)).trans (by decide)⟩ : Fin 245) = 221 := Fin.ext hpar
    rw [hidx]
  subst hL
  obtain ⟨hrep221, _⟩ := replies_logOf_eq H a t actOf hv W i ⟨221, by decide⟩ _ hnext221
  obtain ⟨hrep222, _⟩ := replies_logOf_eq H a t actOf hv W i ⟨222, by decide⟩ _ hnext222
  obtain ⟨hrep223, _⟩ := replies_logOf_eq H a t actOf hv W i ⟨223, by decide⟩ _ hnext223
  have hd221 : O (transcriptAbsorbKey t5.state 35#u8 (Array.to_slice (Std.Array.empty U8))) = block (rawP 221) := by
    rw [hkey35]; exact congrArg block hrep221.symm
  have hst223 : O (octets (value (O (transcriptAbsorbKey t5.state 35#u8 (Array.to_slice (Std.Array.empty U8))))) ++ [2]) = block (rawP 223) := by
    rw [hd221, roundtrip]; exact congrArg block hrep223.symm
  have hrho_v : absF rho = Online.Wire.scalar e₀ rawP 222 := by
    rw [hrho_a, hd221, roundtrip]
    change RO.reduce sampleBasis (value (block (H (octets (rawP 221) ++ [1])))) = _
    rw [roundtrip, ← hrep222, reduce_sampleBasis_eq_e0]; rfl
  refine ⟨u_q', t5, { t5 with state := block (rawP 223) }, rho, hq_ok_final, rfl, rfl, huq_val, ?_, hrho_c, hrho_v, rfl⟩
  rw [← hst223]; exact hrho_ok

/-! ### 2. Inactive zero slice and batched claim `batch_claim_eq_dot_dualWeight` -/

private theorem payload_word_le32_flatten {N : ℕ} (w : Fin N → M) (k : Fin N) :
    Payload.word (List.ofFn fun m : Fin N => le32 (w m).val).flatten (4 * k.val) = (w k).val := by
  have h4 : ∀ j < 4, ((List.ofFn fun m : Fin N => le32 (w m).val).flatten)[4 * k.val + j]? =
      (le32 (w k).val)[j]? := fun j hj => by
    have hflat : ∀ (L : List Bytes), (∀ xs ∈ L, xs.length = 4) → ∀ a b, a < L.length → b < 4 →
        L.flatten[4 * a + b]? = (L[a]?.getD [])[b]? := by
      intro L hL a
      induction L generalizing a with
      | nil => intro b ha; simp at ha
      | cons x xs ih =>
        intro b ha hb
        have hx : x.length = 4 := hL x List.mem_cons_self
        cases a with
        | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getElem?_cons_zero, Option.getD_some]
          rw [List.getElem?_append_left (by omega)]
        | succ a' =>
          simp only [List.flatten_cons, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega), show 4 * (a' + 1) + b - x.length = 4 * a' + b by omega]
          exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) a' b (by simp at ha; omega) hb
    have hres := hflat (List.ofFn fun m : Fin N => le32 (w m).val)
      (fun xs hxs => by obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hxs; rfl) k.val j (by simp) hj
    rw [hres, List.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]
  unfold Payload.word
  have h40 := h4 0 (by decide); simp only [Nat.add_zero] at h40
  rw [h40, h4 1 (by decide), h4 2 (by decide), h4 3 (by decide)]
  have hv : (w k).val < 2147483647 := (w k).val_lt
  unfold le32
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Nat.toUInt8, UInt8.toNat_ofNat']
  omega

private theorem len_le32_flatten {N : ℕ} (w : Fin N → M) :
    (List.ofFn fun m : Fin N => le32 (w m).val).flatten.length = 4 * N := by
  have h : ∀ (L : List Bytes), (∀ xs ∈ L, xs.length = 4) → L.flatten.length = 4 * L.length := by
    intro L hL; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        hL x List.mem_cons_self, ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]
      omega
  rw [h _ (fun xs hxs => by obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hxs; rfl), List.length_ofFn]

theorem wordsOK_words_q {n : ℕ} (w : Fin (5 * n) → M) :
    wordsOK (List.ofFn fun k : Fin (5 * n) => le32 (w k).val).flatten (20 * n) := by
  refine ⟨by rw [len_le32_flatten]; omega, fun k hk => ?_⟩
  have hk' : k < 5 * n := by omega
  rw [payload_word_le32_flatten w ⟨k, hk'⟩]
  exact (w ⟨k, hk'⟩).val_lt

theorem readF_of_encF_words_q {n : ℕ} (f : Fin n → F) (idx : Fin n) :
    readF (List.ofFn fun k : Fin (5 * n) =>
      le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 k.val) (f ⟨k.val / 5, by omega⟩)).val).flatten idx.val =
      f idx := by
  unfold readF
  apply Payload.quinticBasis.injective
  rw [Equiv.apply_symm_apply]
  funext j
  let k : Fin (5 * n) := ⟨5 * idx.val + j.val, by omega⟩
  have hk_idx : 20 * idx.val + 4 * j.val = 4 * k.val := by dsimp [k]; omega
  rw [hk_idx, payload_word_le32_flatten (fun m : Fin (5 * n) =>
    Concrete.Fibre.Base.proj (Fin.ofNat 5 m.val) (f ⟨m.val / 5, by omega⟩)) k]
  have hdiv : (⟨k.val / 5, by omega⟩ : Fin n) = idx := Fin.ext (by dsimp [k]; omega)
  have hmod : Fin.ofNat 5 k.val = j := Fin.ext (by simp [Fin.ofNat, k])
  rw [hdiv, hmod, ZMod.natCast_zmod_val]
  rfl

theorem decic_from_le_bytes_zero (s : Slice U8) (hs : s.val = List.replicate 40 0#u8) :
    ∃ v : Decic,
      Decic.from_le_bytes s = Result.ok (some v) ∧ CanonG v ∧ absG v = 0 := by
  have hlen : s.val.length = 40 := by rw [hs]; rfl
  let s0 : Slice U8 := Slice.from (s.val.take 20) (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) s.property)
  let s1 : Slice U8 := Slice.from (s.val.slice 20 40) (by
    rw [List.slice, List.length_take, List.length_drop]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.sub_le _ _) s.property))
  have hs0_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := 20#usize } = Result.ok s0 := by
    simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, hlen, s0]
  have hs1_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := 20#usize, «end» := 40#usize } = Result.ok s1 := by
    simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.length, hlen, s1]
  have hs0_val : s0.val = List.replicate 20 0#u8 := by simp [s0, hs]
  have hs1_val : s1.val = List.replicate 20 0#u8 := by simp [s1, hs, List.slice]
  have hrep20 : ProverRefine2.bytes (List.replicate 20 0#u8) = (List.ofFn fun _ : Fin 5 => le32 (0 : M).val).flatten := by
    unfold ProverRefine2.bytes le32; rfl
  have hwok0 : wordsOK (ProverRefine2.bytes (List.replicate 20 0#u8)) 20 := by
    rw [hrep20]; exact wordsOK_words_q (n := 1) (fun _ => (0 : M))
  have hread0 : readF (ProverRefine2.bytes (List.replicate 20 0#u8)) 0 = 0 := by
    have h0 := readF_of_encF_words_q (n := 1) (fun _ => (0 : F)) 0
    have heq : (List.ofFn fun k : Fin (5 * 1) => le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 k.val) (0 : F)).val).flatten =
        ProverRefine2.bytes (List.replicate 20 0#u8) := by
      rw [hrep20]; apply congrArg List.flatten; apply congrArg List.ofFn; funext k; simp
    simpa only [Fin.val_zero, heq] using h0
  have hcq0 : CanonF (Replay.unpack s0) := (Replay.unpack_ok s0).mpr (by rw [hs0_val]; exact hwok0.2)
  have hcq1 : CanonF (Replay.unpack s1) := (Replay.unpack_ok s1).mpr (by rw [hs1_val]; exact hwok0.2)
  have haq0 : absF (Replay.unpack s0) = 0 := by rw [Replay.unpack_value s0, hs0_val, hread0]
  have haq1 : absF (Replay.unpack s1) = 0 := by rw [Replay.unpack_value s1, hs1_val, hread0]
  have hp0 : Quintic.from_le_bytes s0 = Result.ok (some (Replay.unpack s0)) := by
    rw [f_parse s0 (by rw [hs0_val]; rfl), ite_eq_left hcq0]
  have hp1 : Quintic.from_le_bytes s1 = Result.ok (some (Replay.unpack s1)) := by
    rw [f_parse s1 (by rw [hs1_val]; rfl), ite_eq_left hcq1]
  refine ⟨{ lo := Replay.unpack s0, hi := Replay.unpack s1 }, ?_, ⟨hcq0, hcq1⟩, ?_⟩
  · unfold Decic.from_le_bytes
    have hne : (Slice.len s != 40#usize) = false := by
      have : Slice.len s = 40#usize := UScalar.val_eq_imp _ _ (by simp [Slice.len, hlen])
      simp [this]
    dsimp only
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hs0_idx, bind_ok, hp0,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or_some,
      core.result.Result.Insts.CoreOpsTry.branch, hs1_idx, hp1]
  · unfold absG; rw [haq0, haq1, map_zero, mul_zero, add_zero]

private theorem horner7_eq_sum (a : Fin 7 → F) (t : F) :
    t * ((((((a 6 * t + a 5) * t + a 4) * t + a 3) * t + a 2) * t + a 1) * t + a 0) =
      ∑ r : Fin 7, a r * t ^ (r.val + 1) := by
  have h1 : (Fin.succ (0 : Fin 6) : Fin 7) = 1 := rfl
  have h2 : (Fin.succ (1 : Fin 6) : Fin 7) = 2 := rfl
  have h3 : (Fin.succ (2 : Fin 6) : Fin 7) = 3 := rfl
  have h4 : (Fin.succ (3 : Fin 6) : Fin 7) = 4 := rfl
  have h5 : (Fin.succ (4 : Fin 6) : Fin 7) = 5 := rfl
  have h6 : (Fin.succ (5 : Fin 6) : Fin 7) = 6 := rfl
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.val_zero, Fin.val_succ, add_zero]
  change t * ((((((a 6 * t + a 5) * t + a 4) * t + a 3) * t + a 2) * t + a 1) * t + a 0) =
    a 0 * t ^ (0 + 1) + (a 1 * t ^ (0 + 1 + 1) + (a 2 * t ^ (0 + 1 + 1 + 1) +
    (a 3 * t ^ (0 + 1 + 1 + 1 + 1) + (a 4 * t ^ (0 + 1 + 1 + 1 + 1 + 1) +
    (a 5 * t ^ (0 + 1 + 1 + 1 + 1 + 1 + 1) + a 6 * t ^ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1))))))
  ring

theorem batch_claim_eq_dot_dualWeight
    (a : Online.Input) (t : IOP.Witness M) (ht : normal t) (actOf : ActiveFn)
    (W : Coins) (L : Online.Log) (i : Fin 8)
    (data27 ood_bytes : Slice U8) (vals : alloc.vec.Vec Quintic)
    (hdec : Decoded data27 120 vals)
    (hdata27_b : ProverRefine2.bytes data27.val = Online.body ⟨a.bytes, realArith e₀ a t actOf⟩ W L i 27 2400)
    (hood_b : ProverRefine2.bytes ood_bytes.val = Online.body ⟨a.bytes, realArith e₀ a t actOf⟩ W L i 30 1800)
    (g1 : Array Decic 30#usize) (inactive : Decic) (kappa : Quintic)
    (cg1 : ∀ x ∈ g1.val, CanonG x) (ci : CanonG inactive) (ck : CanonF kappa)
    (hi0 : absG inactive = 0)
    (hκ : absF kappa = (Wire.points e₀ (challenges (replies L i))).kappa)
    (hg0 : absG (g1.val[0]'(by rw [g1.property]; decide)) = 1)
    (hg27 : ∀ k : Fin 27, absG (g1.val[k.val]'(by rw [g1.property]; change k.val < 30; omega)) =
      mixers e₀ (replies L i) k)
    (hg3 : ∀ k : Fin 3, absG (g1.val[27 + k.val]'(by rw [g1.property]; change 27 + k.val < 30; omega)) =
      (Wire.points e₀ (challenges (replies L i))).g k) :
    let rawP := replies L i
    let pts := Wire.points e₀ (challenges rawP)
    let d := W.expansion i
    let act := actOf (X d) (copyCh e₀ rawP)
    let batch : V G 1024 := batchRest pts (jointVec e₀ d act) + batchBase (mixers e₀ rawP) (freeMap (X d) + t)
    ∃ claim,
      batch_parts_and_horner_g_commuted g1 (alloc.vec.Vec.deref vals) ood_bytes inactive kappa = Result.ok claim ∧
      CanonG claim ∧
      absG claim = ∑ j : Fin 1024, batch j * dualWeight pts j := by
  intro rawP pts d act batch
  let b := Concrete.full pts (freeMap (X d) + t)
  let y1 := (jointMatrix pts).mulVecLin (jointVec e₀ d act)
  have hdata27_enc : ProverRefine2.bytes data27.val =
      (List.ofFn fun j : Fin (5 * 120) =>
        le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val)
          (answerAt b y1 ((j.val / 5) / 30) (Fin.ofNat 30 (j.val / 5)))).val).flatten := by
    rw [hdata27_b]; unfold Online.body Online.words
    rw [ite_eq_right (by decide : 27 ≠ 4), ite_eq_right (by decide : 27 ≠ 31), ite_eq_right (by decide : 27 ≠ 33)]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext j
    unfold realArith; dsimp only
    rw [ite_eq_left (by decide : 27 ≤ 30), ite_eq_right (by decide : 27 ≠ 16),
        ite_eq_right (by decide : ¬ 27 < 27), ite_eq_right (by decide : 27 ≠ 30), zero_add]
  have hood_enc : ProverRefine2.bytes ood_bytes.val =
      (List.ofFn fun j : Fin (5 * 90) =>
        le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val)
          (answerAt b y1 (4 + (j.val / 5) / 30) (Fin.ofNat 30 (j.val / 5)))).val).flatten := by
    rw [hood_b]; unfold Online.body Online.words
    rw [ite_eq_right (by decide : 30 ≠ 4), ite_eq_right (by decide : 30 ≠ 31), ite_eq_right (by decide : 30 ≠ 33)]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext j
    unfold realArith; dsimp only
    rw [ite_eq_left (by decide : 30 ≤ 30), ite_eq_right (by decide : 30 ≠ 16),
        ite_eq_right (by decide : ¬ 30 < 27), ite_eq_left rfl]
  have hgood_ood : wordsOK (ProverRefine2.bytes ood_bytes.val) 1800 := by
    rw [hood_enc]
    exact wordsOK_words_q (fun j : Fin (5 * 90) =>
      Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val)
        (answerAt b y1 (4 + (j.val / 5) / 30) (Fin.ofNat 30 (j.val / 5))))
  let gAll : Fin 30 → G := fun c =>
    if hc : c.val < 27 then mixers e₀ rawP ⟨c.val, hc⟩ else pts.g ⟨c.val - 27, by omega⟩
  have hgAll_eq : ∀ c : Fin 30, absG (g1.val[c.val]'(by rw [g1.property]; exact c.isLt)) = gAll c := fun c => by
    unfold gAll
    by_cases hc : c.val < 27
    · rw [dite_eq_left hc]; exact hg27 ⟨c.val, hc⟩
    · rw [dite_eq_right hc]
      have h := hg3 ⟨c.val - 27, by omega⟩
      have h27 : 27 + (c.val - 27) = c.val := by omega
      simpa only [h27] using h
  have hgAll0 : gAll 0 = 1 := by rw [← hgAll_eq 0]; exact hg0
  have hgVal : ∀ j : Fin 29, ∃ gv, g1.val[j.val + 1]? = some gv ∧ CanonG gv ∧ gAll ⟨j.val + 1, by omega⟩ = absG gv := fun j => by
    have hlt : j.val + 1 < g1.val.length := by rw [g1.property]; change j.val + 1 < 30; omega
    refine ⟨g1.val[j.val + 1]'hlt, List.getElem?_eq_getElem hlt, cg1 _ (List.getElem_mem hlt), ?_⟩
    exact (hgAll_eq ⟨j.val + 1, by omega⟩).symm
  obtain ⟨claim, hcl_ok, hcl_c, hcl_abs⟩ :=
    batch_parts_value hdec hgood_ood cg1 ck ci (fun j => gAll ⟨j.val + 1, by omega⟩) hgVal
  refine ⟨claim, hcl_ok, hcl_c, ?_⟩
  rw [hcl_abs, hi0, zero_add, hκ]
  have hread_d : ∀ (r : Fin 4) (c : Fin 30),
      readF (ProverRefine2.bytes data27.val) (30 * r.val + c.val) = answerAt b y1 r.val c := fun r c => by
    rw [hdata27_enc]
    have h := readF_of_encF_words_q (fun k : Fin 120 => answerAt b y1 (k.val / 30) (Fin.ofNat 30 k.val))
      ⟨30 * r.val + c.val, by omega⟩
    have hdiv : (30 * r.val + c.val) / 30 = r.val := by omega
    have hmod : Fin.ofNat 30 (30 * r.val + c.val) = c := Fin.ext (by simp [Fin.ofNat])
    simpa only [hdiv, hmod] using h
  have hread_o : ∀ (r : Fin 3) (c : Fin 30),
      readF (ProverRefine2.bytes ood_bytes.val) (30 * r.val + c.val) = answerAt b y1 (4 + r.val) c := fun r c => by
    rw [hood_enc]
    have h := readF_of_encF_words_q (fun k : Fin 90 => answerAt b y1 (4 + k.val / 30) (Fin.ofNat 30 k.val))
      ⟨30 * r.val + c.val, by omega⟩
    have hdiv : (30 * r.val + c.val) / 30 = r.val := by omega
    have hmod : Fin.ofNat 30 (30 * r.val + c.val) = c := Fin.ext (by simp [Fin.ofNat])
    simpa only [hdiv, hmod] using h
  have hcol_val : ∀ c : Fin 30,
      pts.kappa * columnValue (ProverRefine2.bytes data27.val) (ProverRefine2.bytes ood_bytes.val) pts.kappa c.val =
        ∑ r : Fin 7, answerAt b y1 r.val c * pts.kappa ^ (r.val + 1) := fun c => by
    unfold columnValue
    have d0 := hread_d 0 c; have d1 := hread_d 1 c; have d2 := hread_d 2 c; have d3 := hread_d 3 c
    have o0 := hread_o 0 c; have o1 := hread_o 1 c; have o2 := hread_o 2 c
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      mul_zero, mul_one, zero_add] at d0 d1 d2 d3 o0 o1 o2
    rw [show 60 + c.val = 30 * 2 + c.val by omega, show 90 + c.val = 30 * 3 + c.val by omega]
    rw [d0, d1, d2, d3, o0, o1, o2]
    exact horner7_eq_sum (fun r : Fin 7 => answerAt b y1 r.val c) pts.kappa
  have hsum30 :
      algebraMap F G pts.kappa *
        (algebraMap F G (columnValue (ProverRefine2.bytes data27.val) (ProverRefine2.bytes ood_bytes.val) pts.kappa 0) +
         ∑ j : Fin 29, gAll ⟨j.val + 1, by omega⟩ *
           algebraMap F G (columnValue (ProverRefine2.bytes data27.val) (ProverRefine2.bytes ood_bytes.val) pts.kappa (j.val + 1))) =
      ∑ c : Fin 30, gAll c *
        algebraMap F G (∑ r : Fin 7, answerAt b y1 r.val c * pts.kappa ^ (r.val + 1)) := by
    rw [Fin.sum_univ_succ (n := 29), hgAll0, one_mul, mul_add, Finset.mul_sum]
    congr 1
    · have h0 := hcol_val 0; rw [Fin.val_zero] at h0; rw [← map_mul, h0]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hsucc : j.succ = ⟨j.val + 1, by omega⟩ := rfl
      rw [hsucc, ← hcol_val ⟨j.val + 1, by omega⟩, map_mul]; ring
  rw [hsum30]
  have hexp : ∀ c : Fin 30,
      gAll c * algebraMap F G (∑ r : Fin 7, answerAt b y1 r.val c * pts.kappa ^ (r.val + 1)) =
        ∑ j : Fin 1024,
          (gAll c * algebraMap F G
            (if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X d) + t) ⟨c.val, hc⟩ j)
             else jointVec e₀ d act (atCol ⟨c.val - 27, by omega⟩ j))) *
          algebraMap F G (∑ r : Fin 7, Concrete.weights pts r.val j.val * pts.kappa ^ (r.val + 1)) := fun c => by
    have h1 : (∑ r : Fin 7, answerAt b y1 r.val c * pts.kappa ^ (r.val + 1)) =
        ∑ j : Fin 1024,
          (if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X d) + t) ⟨c.val, hc⟩ j)
           else jointVec e₀ d act (atCol ⟨c.val - 27, by omega⟩ j)) *
          ∑ r : Fin 7, Concrete.weights pts r.val j.val * pts.kappa ^ (r.val + 1) := by
      have hrew : ∀ r : Fin 7, answerAt b y1 r.val c * pts.kappa ^ (r.val + 1) =
          ∑ j : Fin 1024,
            (if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X d) + t) ⟨c.val, hc⟩ j)
             else jointVec e₀ d act (atCol ⟨c.val - 27, by omega⟩ j)) *
            (Concrete.weights pts r.val j.val * pts.kappa ^ (r.val + 1)) := fun r => by
        rw [answerAt_eq_weights_sum pts (freeMap (X d) + t) (jointVec e₀ d act) r.val r.isLt c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    rw [h1, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hbatch_j : ∀ j : Fin 1024,
      (∑ c : Fin 30, gAll c * algebraMap F G
        (if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X d) + t) ⟨c.val, hc⟩ j)
         else jointVec e₀ d act (atCol ⟨c.val - 27, by omega⟩ j))) = batch j := fun j => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin 30 => c.val < 27)]
    have hbase : (∑ c ∈ Finset.univ.filter (fun c : Fin 30 => c.val < 27),
        gAll c * algebraMap F G
          (if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X d) + t) ⟨c.val, hc⟩ j)
           else jointVec e₀ d act (atCol ⟨c.val - 27, by omega⟩ j))) =
        batchBase (mixers e₀ rawP) (freeMap (X d) + t) j := by
      unfold batchBase
      refine Finset.sum_bij (fun (c : Fin 30) hc => (⟨c.val, (Finset.mem_filter.mp hc).2⟩ : Fin 27)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
      · intro c hc
        have hlt : c.val < 27 := (Finset.mem_filter.mp hc).2
        simp only [gAll, dite_eq_left hlt]
    have hrest : (∑ c ∈ Finset.univ.filter (fun c : Fin 30 => ¬ c.val < 27),
        gAll c * algebraMap F G
          (if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X d) + t) ⟨c.val, hc⟩ j)
           else jointVec e₀ d act (atCol ⟨c.val - 27, by omega⟩ j))) =
        batchRest pts (jointVec e₀ d act) j := by
      have hset : Finset.univ.filter (fun c : Fin 30 => ¬ c.val < 27) = {27, 28, 29} := by
        ext c; fin_cases c <;> simp
      rw [hset]
      have hbr : ∀ k : Fin 3,
          (∑ r : Fin 1024,
            jointVec e₀ d act (finProdFinEquiv (m := 3) (n := 1024) (k, r)) •
              (pts.g (groupOf (finProdFinEquiv (m := 3) (n := 1024) (k, r))) *
                Pi.single (M := fun _ => G) (withinCol (finProdFinEquiv (m := 3) (n := 1024) (k, r))) (1 : G) j)) =
            pts.g k * algebraMap F G (jointVec e₀ d act (atCol k j)) := fun k => by
        rw [Finset.sum_eq_single j]
        · have hat : finProdFinEquiv (m := 3) (n := 1024) (k, j) = atCol k j := by
            apply Fin.ext; simp [finProdFinEquiv, atCol]; omega
          have hgr : groupOf (atCol k j) = k := by apply Fin.ext; simp [groupOf, atCol]; omega
          have hwc : withinCol (atCol k j) = j := by apply Fin.ext; simp [withinCol, atCol]
          rw [hat, hgr, hwc, Pi.single_eq_same, mul_one, Algebra.smul_def, mul_comm]
        · intro r _ hne
          have hwc : withinCol (finProdFinEquiv (m := 3) (n := 1024) (k, r)) = r := by
            apply Fin.ext; simp [withinCol, finProdFinEquiv]
          rw [hwc, Pi.single_eq_of_ne (Ne.symm hne), mul_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hbr_tot : batchRest pts (jointVec e₀ d act) j =
          pts.g 0 * algebraMap F G (jointVec e₀ d act (atCol 0 j)) +
          (pts.g 1 * algebraMap F G (jointVec e₀ d act (atCol 1 j)) +
           pts.g 2 * algebraMap F G (jointVec e₀ d act (atCol 2 j))) := by
        unfold batchRest
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 1024)), Fintype.sum_prod_type,
            Fin.sum_univ_three, hbr 0, hbr 1, hbr 2, add_assoc]
      rw [hbr_tot]
      simp [gAll]
    rw [hbase, hrest]
    change batchBase (mixers e₀ rawP) (freeMap (X d) + t) j + batchRest pts (jointVec e₀ d act) j =
      batchRest pts (jointVec e₀ d act) j + batchBase (mixers e₀ rawP) (freeMap (X d) + t) j
    rw [add_comm]
  have hsum_j :
      (∑ j : Fin 1024, ∑ c : Fin 30,
        (gAll c * algebraMap F G
          (if hc : c.val < 27 then algebraMap M F (coeffs (freeMap (X d) + t) ⟨c.val, hc⟩ j)
           else jointVec e₀ d act (atCol ⟨c.val - 27, by omega⟩ j))) *
        algebraMap F G (∑ r : Fin 7, Concrete.weights pts r.val j.val * pts.kappa ^ (r.val + 1))) =
      ∑ j : Fin 1024, batch j *
        algebraMap F G (∑ r : Fin 7, Concrete.weights pts r.val j.val * pts.kappa ^ (r.val + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hbatch_j j]
  rw [hsum_j]
  have hdw : ∀ j : Fin 1024,
      dualWeight pts j =
        (if Concrete.inactive j.val then (1 : G) else 0) +
          algebraMap F G (∑ r : Fin 7, Concrete.weights pts r.val j.val * pts.kappa ^ (r.val + 1)) := fun j => by
    unfold dualWeight
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ (n := 7), map_add]
    congr 1
    · unfold Concrete.W
      simp only [Fin.val_zero, ↓reduceIte, pow_zero, one_mul]
      split_ifs <;> simp
    · apply congrArg (algebraMap F G)
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold Concrete.W
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show r.val + 1 < 8 by omega, Nat.add_sub_cancel, mul_comm]
  have hinact0 : (∑ j : Fin 1024, if Concrete.inactive j.val then batch j else 0) = 0 := by
    have h := inactive_sum_batch_eq_zero pts t ht d act (mixers e₀ rawP)
    convert h using 2 with j
    rw [s2InactiveBit_eq_inactive j.val j.isLt]
  have hsplit_dw :
      (∑ j : Fin 1024, batch j * dualWeight pts j) =
        (∑ j : Fin 1024, if Concrete.inactive j.val then batch j else 0) +
        (∑ j : Fin 1024, batch j *
          algebraMap F G (∑ r : Fin 7, Concrete.weights pts r.val j.val * pts.kappa ^ (r.val + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdw j, mul_add]
    congr 1; split_ifs <;> ring
  rw [hsplit_dw, hinact0, zero_add]

#print axioms queries_stop_and_row35_eq_log
#print axioms decic_from_le_bytes_zero
#print axioms batch_claim_eq_dot_dualWeight
end V2.Coupling.Fifteen.Arith
