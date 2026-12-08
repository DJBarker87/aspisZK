import RSupQClassVerify

/-!
# RSupQCoinBase — Distinct-Query Combinators, Query-Class Disjointness, Byte-Layout & `WideExact` Round-Trip

Family-free extension of `RSupQClassVerify` (imports ONLY `RSupQClassVerify` and below;
ZERO `FixQuick*`, `FixWrapTheorem`, `MsFinal*`, `R2LPAll*`, `PvFinal*`, `MultiStart*`,
`WireMulti*`).

Provides:
1. `progDistinctQueries H C p`: exact count of DISTINCT query inputs in `progReadPairs H p`
   satisfying predicate `C`, with `dedup` equivalence, `≤ progCountQueries`, and the
   prefix-replay invariance lemma `progDistinctQueries_progBind_of_prefix_append_disjoint`.
2. `isPrepareQuery pub q` (`TInit ∨ TCoreChained ∨ SqueezeAdvance`), its embedding into
   `PackQueryClass`, and syntactic disjointness `isPrepareQuery ⊥ isClassD`,
   `isClassD ⊥ isMerkleQuery`, and `Squeeze/Advance ⊥ (isClassD ∪ isMerkleQuery)`.
3. Aeneas `Slice`/`Vec`/`Array` byte-preservation lemmas (`slice_index_range_eq_of_slice_eq`,
   `vec_extend_from_slice_val`, `vec_resize_val`, `vec_overwrite_prefix_val`) and offset
   monotonicity for `compact.OFF_*` / `one_tx.format.*`.
4. `WideExactCanonical` preservation through `WideExact.ZERO`, `WideExact.mul`, `WideExact.add`,
   and `WideExact.mul_m31`, and the round-trip theorem
   `wideExact_from_le_bytes_of_to_le_bytes`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Fix32Core

open Aeneas Aeneas.Std Result ProverAspis Classical
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.R2L PTOP.R2L.Asm

/-! ## 1. Distinct Query Inputs & Prefix-Replay Lemmas -/

/-- Number of distinct query inputs in `progReadPairs H p` satisfying predicate `C`. -/
noncomputable def progDistinctQueries {Q A α : Type} [DecidableEq Q]
    (H : Q → A) (C : Q → Prop) (p : Program Q A α) : Nat :=
  (((progReadPairs H p).map Prod.fst).toFinset.filter (fun q => decide (C q))).card

theorem progDistinctQueries_done {Q A α : Type} [DecidableEq Q]
    (H : Q → A) (C : Q → Prop) (a : α) :
    progDistinctQueries H C (.done a) = 0 := by
  simp [progDistinctQueries, progReadPairs]

theorem progCountQueries_eq_filter_length {Q A α : Type}
    (H : Q → A) (C : Q → Prop) (p : Program Q A α) :
    progCountQueries H C p = ((progReadPairs H p).filter (fun pr => decide (C pr.1))).length := by
  induction p with
  | done _ =>
    simp [progCountQueries, progReadPairs]
  | ask q next ih =>
    simp only [progCountQueries, progReadPairs, List.filter_cons]
    by_cases hC : C q
    · simp [hC, ih (H q)]; omega
    · simp [hC, ih (H q)]

theorem progDistinctQueries_eq_dedup_length {Q A α : Type} [DecidableEq Q]
    (H : Q → A) (C : Q → Prop) (p : Program Q A α) :
    progDistinctQueries H C p =
      (((progReadPairs H p).map Prod.fst).filter (fun q => decide (C q))).dedup.length := by
  unfold progDistinctQueries
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  congr 1
  ext q
  simp [List.mem_dedup]

theorem progDistinctQueries_le_count {Q A α : Type} [DecidableEq Q]
    (H : Q → A) (C : Q → Prop) (p : Program Q A α) :
    progDistinctQueries H C p ≤ progCountQueries H C p := by
  rw [progDistinctQueries_eq_dedup_length, progCountQueries_eq_filter_length]
  have hlen : (((progReadPairs H p).map Prod.fst).filter (fun q => decide (C q))).length =
      ((progReadPairs H p).filter (fun pr => decide (C pr.1))).length := by
    rw [List.filter_map, List.length_map]
    rfl
  calc
    (((progReadPairs H p).map Prod.fst).filter (fun q => decide (C q))).dedup.length
      ≤ (((progReadPairs H p).map Prod.fst).filter (fun q => decide (C q))).length :=
        (List.dedup_sublist _).length_le
    _ = ((progReadPairs H p).filter (fun pr => decide (C pr.1))).length := hlen

theorem progDistinctQueries_le_queries {Q A α : Type} [DecidableEq Q]
    (H : Q → A) (C : Q → Prop) (p : Program Q A α) :
    progDistinctQueries H C p ≤ queries H p :=
  (progDistinctQueries_le_count H C p).trans (progCountQueries_le_queries H C p)

theorem progDistinctQueries_mono_pred {Q A α : Type} [DecidableEq Q]
    (H : Q → A) {C1 C2 : Q → Prop} (himp : ∀ q, C1 q → C2 q) (p : Program Q A α) :
    progDistinctQueries H C1 p ≤ progDistinctQueries H C2 p := by
  unfold progDistinctQueries
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hq ⊢
  exact ⟨hq.1, himp q hq.2⟩

theorem progDistinctQueries_progBind_of_subset {Q A α β : Type} [DecidableEq Q]
    (H : Q → A) (C : Q → Prop) (p : Program Q A α) (k : α → Program Q A β)
    (hsub : ∀ q ∈ (progReadPairs H (k (evalProgram H p))).map Prod.fst,
      C q → q ∈ (progReadPairs H p).map Prod.fst) :
    progDistinctQueries H C (progBind p k) = progDistinctQueries H C p := by
  unfold progDistinctQueries
  congr 1
  ext q
  simp only [progReadPairs_progBind, List.map_append, List.toFinset_append, Finset.mem_filter,
    Finset.mem_union, List.mem_toFinset, decide_eq_true_eq]
  constructor
  · rintro ⟨hp | hk, hC⟩
    · exact ⟨hp, hC⟩
    · exact ⟨hsub q hk hC, hC⟩
  · rintro ⟨hp, hC⟩
    exact ⟨Or.inl hp, hC⟩

theorem progDistinctQueries_progBind_of_prefix_append_disjoint {Q A α β : Type} [DecidableEq Q]
    (H : Q → A) (C : Q → Prop) (p : Program Q A α) (k : α → Program Q A β)
    (L1 L2 : List (Q × A))
    (hsplit : progReadPairs H (k (evalProgram H p)) = L1 ++ L2)
    (hpref : L1 <+: progReadPairs H p)
    (hdisj : ∀ pr ∈ L2, ¬ C pr.1) :
    progDistinctQueries H C (progBind p k) = progDistinctQueries H C p := by
  apply progDistinctQueries_progBind_of_subset
  intro q hq hC
  rw [hsplit, List.map_append, List.mem_append] at hq
  rcases hq with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨pr, hpr, rfl⟩
    exact List.mem_map.mpr ⟨pr, hpref.subset hpr, rfl⟩
  · rcases List.mem_map.mp h2 with ⟨pr, hpr, rfl⟩
    exact False.elim (hdisj pr hpr hC)

theorem progReadPairs_filter_eq_nil_of_disjoint {Q A α : Type}
    (H : Q → A) {P C : Q → Prop} (hdisj : ∀ q, P q → ¬ C q) (p : Program Q A α)
    (hp : progAllQueries H P p) :
    (progReadPairs H p).filter (fun pr => decide (C pr.1)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro pr hpr
  have hP : P pr.1 := (progAllQueries_iff_mem_reads H P p).mp hp pr.1
    (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
  simp [hdisj pr.1 hP]

/-! ## 2. Prepare Query Class & Syntactic Disjointness -/

/-- All non-duplex queries of `prepare_packed` (`T-pure` init, `T-chained` rows `0..32` & reseed,
and `Sq/Adv`). Strictly disjoint from `isClassD` (rows `33..39`). -/
def isPrepareQuery (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (x : Bytes) : Prop :=
  isClassTInit pub x ∨ isClassTCoreChained x ∨ isClassSqueezeAdvance x

theorem isPrepareQuery_to_packClass
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {w : Slice U8} {x : Bytes} (h : isPrepareQuery pub x) :
    PackQueryClass pub w x := by
  rcases h with ht | hc | hs
  · rcases ht with ⟨pb, c1, hpb, rfl⟩
    exact .coreTranscriptInit pb c1 hpb
  · rcases hc with ⟨st, row, framed, hrow, rfl⟩ | ⟨tag, semSt, htag, rfl⟩ | ⟨st, row, payload, hrow, rfl⟩
    · exact .coreSemanticAbsorb st row hrow framed (.prevSemanticInitOrAdvance row) rfl
    · exact .coreOpeningReseed tag htag semSt .prevRow26Advance rfl
    · exact .coreOpeningAbsorb st row hrow payload (.prevReseedOrOpeningAdvance row) rfl
  · rcases hs with ⟨st, rfl⟩ | ⟨st, rfl⟩
    · exact .duplexSqueeze st .prevAbsorbOrQueryAdvance rfl
    · exact .duplexAdvance st .prevAbsorbOrQueryAdvance rfl

theorem isClassD_length {x : Bytes} (h : isClassD x) : x.length = 102 := by
  rcases h with ⟨st, row, payload, _, hlen, rfl⟩
  have hql : (qLengthBytes payload.length).length = 4 := by
    unfold qLengthBytes; rfl
  unfold qOpeningAbsorbAddress
  rw [List.length_append, List.length_append, List.length_append,
    List.length_cons, List.length_cons, List.length_nil, bytes_length, hql, hlen]

theorem isClassD_getElem32 {x : Bytes} (h : isClassD x) :
    x[32]? = some ⟨0, by decide⟩ := by
  rcases h with ⟨st, row, payload, _, _, rfl⟩
  unfold qOpeningAbsorbAddress
  rw [List.append_assoc, List.getElem?_append_right (by rw [bytes_length])]
  simp [bytes_length]

theorem isClassD_getElem33 {x : Bytes} (h : isClassD x) :
    ∃ row : Nat, 33 ≤ row ∧ row ≤ 39 ∧ x[33]? = some (qRowLabel row) := by
  rcases h with ⟨st, row, payload, hrow, _, rfl⟩
  refine ⟨row, hrow.1, hrow.2, ?_⟩
  unfold qOpeningAbsorbAddress
  rw [List.append_assoc, List.getElem?_append_right (by rw [bytes_length]; omega)]
  simp [bytes_length]

theorem isClassD_of_row_range (st : State) (row : U8) (payload : Slice U8)
    (hrow : 33 ≤ row.val ∧ row.val ≤ 39) (hlen : payload.val.length = 64) :
    isClassD (qOpeningAbsorbAddress st row.val (payload.val.map Asm.sourceByte)) :=
  ⟨st, row.val, payload.val.map Asm.sourceByte, hrow, by simp [hlen], rfl⟩

theorem qChallengeInput_not_isClassD (st : State) : ¬ isClassD (qChallengeInput st) := by
  intro h
  have h1 := isClassD_length h
  rw [qChallengeInput_length] at h1
  omega

theorem qAdvanceInput_not_isClassD (st : State) : ¬ isClassD (qAdvanceInput st) := by
  intro h
  have h1 := isClassD_length h
  rw [qAdvanceInput_length] at h1
  omega

theorem qChallengeInput_not_isMerkleQuery (st : State) : ¬ isMerkleQuery (qChallengeInput st) := by
  rintro (⟨tag, payload, salt, _, h⟩ | ⟨l, r, h⟩)
  · exact qSaltedLeafAddress_ne_qChallengeInput tag payload salt st h.symm
  · exact qNodeAddress_ne_qChallengeInput l r st h.symm

theorem qAdvanceInput_not_isMerkleQuery (st : State) : ¬ isMerkleQuery (qAdvanceInput st) := by
  rintro (⟨tag, payload, salt, _, h⟩ | ⟨l, r, h⟩)
  · exact qSaltedLeafAddress_ne_qAdvanceInput tag payload salt st h.symm
  · exact qNodeAddress_ne_qAdvanceInput l r st h.symm

theorem isClassD_disjoint_isMerkleQuery {x : Bytes} (hd : isClassD x) : ¬ isMerkleQuery x := by
  have hlen := isClassD_length hd
  rintro (⟨tag, payload, salt, htag, rfl⟩ | ⟨l, r, rfl⟩)
  · rw [qSaltedLeafAddress_length] at hlen
    rcases htag with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ <;> omega
  · rw [qNodeAddress_length] at hlen; omega

theorem isPrepareQuery_disjoint_isClassD
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {x : Bytes} (hp : isPrepareQuery pub x) : ¬ isClassD x := by
  intro hd
  rcases hp with ht | hc | hs
  · rcases ht with ⟨pb, c1, _, rfl⟩
    have h32 := isClassD_getElem32 hd
    have hdom32 : (qSemanticInitAddress pb c1)[32]? = some ⟨84, by decide⟩ := by
      unfold qSemanticInitAddress qSemanticDomainV2
      simp
    rw [hdom32] at h32
    cases h32
  · rcases hc with ⟨st, row, framed, hrow, rfl⟩ | ⟨tag, semSt, _, rfl⟩ | ⟨st, row, payload, hrow, rfl⟩
    · rcases isClassD_getElem33 hd with ⟨row', h33, h39, h33eq⟩
      have hsem33 : (qSemanticAbsorbAddress st row framed)[33]? = some (qRowLabel row) := by
        unfold qSemanticAbsorbAddress
        rw [List.append_assoc, List.getElem?_append_right (by rw [bytes_length]; omega)]
        simp [bytes_length]
      rw [hsem33] at h33eq
      have hval := congrArg Fin.val (Option.some.inj h33eq)
      rw [qRowLabel_val row (by omega), qRowLabel_val row' (by omega)] at hval
      omega
    · have hlen := isClassD_length hd
      have hrlen : (qOpeningReseedAddress tag semSt).length = 62 := by
        unfold qOpeningReseedAddress qOpeningDomainP3
        simp only [List.length_append, List.length_cons, List.length_nil, bytes_length]
      omega
    · rcases isClassD_getElem33 hd with ⟨row', h33, h39, h33eq⟩
      have hop33 : (qOpeningAbsorbAddress st row payload)[33]? = some (qRowLabel row) := by
        unfold qOpeningAbsorbAddress
        rw [List.append_assoc, List.getElem?_append_right (by rw [bytes_length]; omega)]
        simp [bytes_length]
      rw [hop33] at h33eq
      have hval := congrArg Fin.val (Option.some.inj h33eq)
      rw [qRowLabel_val row (by omega), qRowLabel_val row' (by omega)] at hval
      omega
  · rcases hs with ⟨st, rfl⟩ | ⟨st, rfl⟩
    · exact qChallengeInput_not_isClassD st hd
    · exact qAdvanceInput_not_isClassD st hd

/-! ## 3. Aeneas `Slice` / `Vec` / `Array` Byte-Preservation Lemmas -/

theorem slice_index_range_val (src s : Slice U8) (a b : Usize)
    (hidx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      src { start := a, «end» := b } = ok s) :
    a.val ≤ b.val ∧ b.val ≤ src.val.length ∧ s.val = src.val.slice a.val b.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hidx
  split at hidx
  · rename_i hcond
    have hs := (res_ok_inj hidx).symm
    subst hs
    exact ⟨hcond.1, hcond.2, by simp⟩
  · simp at hidx

theorem slice_index_range_ok_of_bounds (src : Slice U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ src.val.length) :
    ∃ s : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        src { start := a, «end» := b } = ok s ∧
      s.val = src.val.slice a.val b.val := by
  have hcond : a ≤ b ∧ b.val ≤ src.length := ⟨hab, hb⟩
  have hlen : (src.val.slice a.val b.val).length ≤ Usize.max := by
    have hl : (src.val.slice a.val b.val).length = b.val - a.val := by simp [List.slice]; omega
    have hmax : src.val.length ≤ Usize.max := src.property
    omega
  refine ⟨Slice.from (src.val.slice a.val b.val) hlen, ?_, by simp⟩
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [if_pos hcond]

theorem slice_index_rangeTo_val (src s : Slice U8) (b : Usize)
    (hidx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      src { «end» := b } = ok s) :
    b.val ≤ src.val.length ∧ s.val = src.val.take b.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at hidx
  split at hidx
  · rename_i hcond
    have hs := (res_ok_inj hidx).symm
    subst hs
    exact ⟨hcond, by simp [List.slice]⟩
  · simp at hidx

theorem slice_index_rangeFrom_val (src s : Slice U8) (a : Usize)
    (hidx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      src { start := a } = ok s) :
    a.val ≤ src.val.length ∧ s.val = src.val.drop a.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hidx
  split at hidx
  · rename_i hcond
    have hs := (res_ok_inj hidx).symm
    subst hs
    exact ⟨hcond, by simp [Slice.drop]⟩
  · simp at hidx

theorem vec_index_range_val (v : alloc.vec.Vec U8) (s : Slice U8) (a b : Usize)
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      v { start := a, «end» := b } = ok s) :
    a.val ≤ b.val ∧ b.val ≤ v.val.length ∧ s.val = v.val.slice a.val b.val := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hidx
  split at hidx
  · rename_i hcond
    have hs := (res_ok_inj hidx).symm
    subst hs
    exact ⟨hcond.1, hcond.2, by simp [alloc.vec.Vec.val]⟩
  · simp at hidx

theorem list_slice_subslice {α : Type _} (l : List α) {lo hi a b : Nat}
    (hlo : lo ≤ a) (hab : a ≤ b) (hhi : b ≤ hi) :
    l.slice a b = (l.slice lo hi).slice (a - lo) (b - lo) := by
  simp only [List.slice]
  rw [List.drop_take, List.drop_drop, List.take_take]
  have h1 : lo + (a - lo) = a := by omega
  have h2 : min (b - lo - (a - lo)) (hi - lo - (a - lo)) = b - a := by omega
  rw [h1, h2]

theorem slice_index_range_eq_of_slice_eq (s1 s2 : Slice U8) {lo hi : Nat} (a b : Usize)
    (hlo : lo ≤ a.val) (hab : a.val ≤ b.val) (hhi : b.val ≤ hi)
    (hl1 : hi ≤ s1.val.length) (hl2 : hi ≤ s2.val.length)
    (heq : s1.val.slice lo hi = s2.val.slice lo hi) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      s1 { start := a, «end» := b } =
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      s2 { start := a, «end» := b } := by
  obtain ⟨r1, hr1, hv1⟩ := slice_index_range_ok_of_bounds s1 a b hab (by omega)
  obtain ⟨r2, hr2, hv2⟩ := slice_index_range_ok_of_bounds s2 a b hab (by omega)
  rw [hr1, hr2]
  congr 1
  rw [Slice.eq_iff]
  rw [hv1, hv2, list_slice_subslice s1.val hlo hab hhi,
    list_slice_subslice s2.val hlo hab hhi, heq]

theorem slice_index_usize_eq_of_slice_eq (s1 s2 : Slice U8) {lo hi : Nat} (i : Usize)
    (hlo : lo ≤ i.val) (hhi : i.val < hi)
    (hl1 : hi ≤ s1.val.length) (hl2 : hi ≤ s2.val.length)
    (heq : s1.val.slice lo hi = s2.val.slice lo hi) :
    Slice.index_usize s1 i = Slice.index_usize s2 i := by
  have hget : s1.val[i.val]? = s2.val[i.val]? := by
    have hlt : i.val - lo < hi - lo := by omega
    have h1 : (s1.val.slice lo hi)[i.val - lo]? = s1.val[i.val]? := by
      simp only [List.slice, List.getElem?_take_of_lt hlt, List.getElem?_drop,
        show lo + (i.val - lo) = i.val by omega]
    have h2 : (s2.val.slice lo hi)[i.val - lo]? = s2.val[i.val]? := by
      simp only [List.slice, List.getElem?_take_of_lt hlt, List.getElem?_drop,
        show lo + (i.val - lo) = i.val by omega]
    rw [← h1, ← h2, heq]
  have hi1 : i.val < s1.val.length := by omega
  have hi2 : i.val < s2.val.length := by omega
  have he : s1.val[i.val] = s2.val[i.val] := by
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget
    exact Option.some.inj hget
  unfold Slice.index_usize
  simp [hi1, hi2, he]

theorem list_clone_u8 (l : List U8) :
    List.clone core.clone.CloneU8.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.clone, core.clone.CloneU8, core.clone.impls.CloneU8.clone,
      List.mapM_with_length, liftFun1, bind_tc_eq, bind_ok] at ih ⊢
    rw [ih]
    simp [bind_tc_eq, bind_ok, pure]

theorem vec_extend_from_slice_val (v : alloc.vec.Vec U8) (s : Slice U8) (v' : alloc.vec.Vec U8)
    (hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v') :
    v'.val = v.val ++ s.val := by
  simp only [alloc.vec.Vec.extend_from_slice] at hext
  split at hext
  · rw [list_clone_u8] at hext
    simp only [bind_tc_eq, bind_ok] at hext
    have hv := (res_ok_inj hext).symm
    subst hv
    simp
  · simp at hext

theorem vec_resize_val (v : alloc.vec.Vec U8) (new_len : Usize) (val : U8) (v' : alloc.vec.Vec U8)
    (hres : alloc.vec.Vec.resize core.clone.CloneU8 v new_len val = ok v') :
    v'.val = v.val.resize new_len.val val := by
  simp only [alloc.vec.Vec.resize] at hres
  split at hres
  · have hv := (res_ok_inj hres).symm; subst hv; simp
  · simp only [core.clone.CloneU8, core.clone.impls.CloneU8.clone, bind_tc_eq, bind_ok] at hres
    have hv := (res_ok_inj hres).symm; subst hv; simp

theorem list_resize_of_le {α : Type _} (l : List α) (n : Nat) (x : α) (hle : l.length ≤ n) :
    l.resize n x = l ++ List.replicate (n - l.length) x := by
  simp [List.resize, List.take_of_length_le hle]

theorem vec_resize_of_le (v : alloc.vec.Vec U8) (new_len : Usize) (val : U8) (v' : alloc.vec.Vec U8)
    (hle : v.val.length ≤ new_len.val)
    (hres : alloc.vec.Vec.resize core.clone.CloneU8 v new_len val = ok v') :
    v'.val.length = new_len.val ∧ v'.val.take v.val.length = v.val := by
  have hv := vec_resize_val v new_len val v' hres
  rw [list_resize_of_le v.val new_len.val val hle] at hv
  constructor
  · rw [hv, List.length_append, List.length_replicate]; omega
  · rw [hv, List.take_left]

theorem slice_copy_from_slice_val (dst src out : Slice U8)
    (h : core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = ok out) :
    dst.val.length = src.val.length ∧ out = src := by
  simp only [core.slice.Slice.copy_from_slice] at h
  split at h
  · rename_i hlen
    have hout := (res_ok_inj h).symm
    have hlen' : dst.val.length = src.val.length := by
      have hv := congrArg UScalar.val hlen
      simpa [Slice.len] using hv
    exact ⟨hlen', hout⟩
  · simp at h

theorem list_setSlice_of_le {α : Type _} (s s' : List α) (i : Nat)
    (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  unfold List.setSlice!
  have hm : min s'.length (s.length - i) = s'.length := Nat.min_eq_left (by omega)
  simp only [hm, List.take_length]

theorem vec_overwrite_prefix_val (v : alloc.vec.Vec U8) (k : Usize) (src : Slice U8)
    (s1 s3 : Slice U8) (back : Slice U8 → alloc.vec.Vec U8)
    (hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      v { «end» := k } = ok (s1, back))
    (hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 src = ok s3) :
    k.val ≤ v.val.length ∧
    src.val.length = k.val ∧
    (back s3).val.length = v.val.length ∧
    (back s3).val.take k.val = src.val ∧
    (back s3).val.drop k.val = v.val.drop k.val := by
  obtain ⟨hslen, rfl⟩ := slice_copy_from_slice_val s1 src s3 hcopy
  simp only [alloc.vec.Vec.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at hidx
  split at hidx
  · rename_i hle
    simp only [bind_tc_eq, bind_ok, pure] at hidx
    have hpair := (res_ok_inj hidx).symm
    rcases Prod.mk.inj hpair with ⟨hs1eq, hbackeq⟩
    subst hs1eq; subst hbackeq
    have hkle : k.val ≤ v.val.length := hle
    have hsrclen : s3.val.length = k.val := by
      have hlen_sl : (v.slice.val.slice 0 k.val).length = k.val := by
        simp only [List.slice, List.drop_zero, List.length_take]
        have : k.val ≤ v.slice.val.length := hle
        omega
      have : (v.slice.val.slice 0 k.val).length = s3.val.length := by simpa using hslen
      omega
    have hkle' : k.val ≤ v.slice.val.length := hle
    have hset : v.slice.val.setSlice! 0 s3.val = s3.val ++ v.slice.val.drop k.val := by
      rw [list_setSlice_of_le v.slice.val s3.val 0 (by omega)]
      simp [hsrclen]
    refine ⟨hkle, hsrclen, ?_, ?_, ?_⟩
    · simp only [alloc.vec.Vec.val, Slice.from_val]
      rw [hset, List.length_append, List.length_drop, hsrclen]
      have : k.val ≤ v.slice.val.length := hle; omega
    · simp only [alloc.vec.Vec.val, Slice.from_val]
      rw [hset, ← hsrclen, List.take_left]
    · simp only [alloc.vec.Vec.val, Slice.from_val]
      rw [hset, ← hsrclen, List.drop_left]
  · simp [bind_tc_eq] at hidx

/-! ## 4. Offset Arithmetic & Monotonicity (`compact.OFF_*` and `one_tx.format.*`) -/

theorem usize_add_eq_ok_val {a b c : Usize} (h : a + b = ok c) :
    c.val = a.val + b.val := by
  simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt] at h
  split at h
  · have hc := (res_ok_inj h).symm; subst hc
    exact Usize.ofNatCore_val_eq _
  · simp at h

theorem usize_mul_eq_ok_val {a b c : Usize} (h : a * b = ok c) :
    c.val = a.val * b.val := by
  simp only [HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt] at h
  split at h
  · have hc := (res_ok_inj h).symm; subst hc
    exact Usize.ofNatCore_val_eq _
  · simp at h

theorem usize_sub_eq_ok_val {a b c : Usize} (h : a - b = ok c) :
    b.val ≤ a.val ∧ c.val = a.val - b.val := by
  simp only [HSub.hSub, UScalar.sub] at h
  split at h
  · simp at h
  · rename_i hge
    have hc := (res_ok_inj h).symm; subst hc
    have hba : b.val ≤ a.val := by omega
    refine ⟨hba, ?_⟩
    change (BitVec.ofNat System.Platform.numBits (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    have ha : a.val < 2 ^ System.Platform.numBits := a.hBounds
    exact Nat.mod_eq_of_lt (by omega)

theorem pv_lt_two_pow_usize_numBits (n : Nat) (hn : n < 1000000) :
    n < 2 ^ UScalarTy.Usize.numBits := by
  have h32 : 32 ≤ UScalarTy.Usize.numBits := PlatformWord.usize_numBits_ge_32
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) h32
  have hsmall : 1000000 < 2 ^ 32 := by norm_num
  omega

theorem usize_add_ok_of_lt (platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 1000000) :
    ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  have hlt : a.val + b.val < 2 ^ UScalarTy.Usize.numBits := pv_lt_two_pow_usize_numBits _ h
  have hcb : UScalar.check_bounds UScalarTy.Usize (Add.add a.val b.val) = true := by
    simp only [UScalar.check_bounds, Add.add, decide_eq_true_eq]
    exact hlt
  refine ⟨UScalar.ofNatCore (a.val + b.val) hlt, ?_, Usize.ofNatCore_val_eq _⟩
  simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, ofOption]

theorem usize_mul_ok_of_lt (platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 1000000) :
    ∃ c : Usize, a * b = ok c ∧ c.val = a.val * b.val := by
  have hlt : a.val * b.val < 2 ^ UScalarTy.Usize.numBits := pv_lt_two_pow_usize_numBits _ h
  have hcb : UScalar.check_bounds UScalarTy.Usize (Mul.mul a.val b.val) = true := by
    simp only [UScalar.check_bounds, Mul.mul, decide_eq_true_eq]
    exact hlt
  refine ⟨UScalar.ofNatCore (a.val * b.val) hlt, ?_, Usize.ofNatCore_val_eq _⟩
  simp only [HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, ofOption]

theorem compact_off_semantic_val : compact.OFF_SEMANTIC.val = 16 := by
  unfold compact.OFF_SEMANTIC compact.HEADER
  decide

theorem compact_opening_val (platform : I1.PlatformWord64) :
    ∃ op : Usize, compact.OPENING = ok op ∧ op.val = 832 := by
  unfold compact.OPENING
  obtain ⟨i, hi, hiv⟩ := usize_add_ok_of_lt platform 480#usize 128#usize (by decide)
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok_of_lt platform i 32#usize (by simp [hiv])
  obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok_of_lt platform i1 32#usize (by simp [hi1v, hiv])
  obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok_of_lt platform i2 128#usize (by simp [hi2v, hi1v, hiv])
  obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok_of_lt platform i3 32#usize (by simp [hi3v, hi2v, hi1v, hiv])
  refine ⟨i4, ?_, by simp [hi4v, hi3v, hi2v, hi1v, hiv]⟩
  simp only [hi, hi1, hi2, hi3, hi4, bind_tc_eq, bind_ok]

theorem one_tx_certificate_bytes_val (platform : I1.PlatformWord64) :
    ∃ cb : Usize, verifier.candidate.one_tx.CERTIFICATE_BYTES = ok cb ∧ cb.val = 384 := by
  unfold verifier.candidate.one_tx.CERTIFICATE_BYTES
  obtain ⟨i, hi, hiv⟩ := usize_mul_ok_of_lt platform 6#usize 2#usize (by decide)
  obtain ⟨i1, hi1, hi1v⟩ := usize_mul_ok_of_lt platform i 32#usize (by simp [hiv])
  refine ⟨i1, ?_, by simp [hi1v, hiv]⟩
  simp only [hi, hi1, bind_tc_eq, bind_ok]

theorem compact_offsets_mono
    {offY1 offInact offR0 offFR offR1 offFin offOp offNodes : Usize}
    (hY1 : compact.OFF_Y1 = ok offY1)
    (hInact : compact.OFF_INACTIVE = ok offInact)
    (hR0 : compact.OFF_ROUND0 = ok offR0)
    (hFR : compact.OFF_FOLDED_ROOT = ok offFR)
    (hR1 : compact.OFF_ROUND1 = ok offR1)
    (hFin : compact.OFF_FINAL = ok offFin)
    (hOp : compact.OFF_OPENINGS = ok offOp)
    (hNodes : compact.OFF_NODES = ok offNodes) :
    16 ≤ offY1.val ∧
    offY1.val ≤ offInact.val ∧
    offInact.val + 32 = offR0.val ∧
    offR0.val + 224 = offFR.val ∧
    offFR.val + 32 = offR1.val ∧
    offR1.val + 224 = offFin.val ∧
    offFin.val ≤ offOp.val ∧
    offOp.val + 22 * 832 = offNodes.val := by
  have hsem : compact.OFF_SEMANTIC.val = 16 := compact_off_semantic_val
  have h1 : 16 ≤ offY1.val := by
    unfold compact.OFF_Y1 at hY1
    obtain ⟨cs, _, hadd⟩ := res_bind_eq_ok hY1
    have hv := usize_add_eq_ok_val hadd
    omega
  have h2 : offY1.val ≤ offInact.val := by
    unfold compact.OFF_INACTIVE at hInact
    obtain ⟨y1, hy1, hrest⟩ := res_bind_eq_ok hInact
    rw [hY1] at hy1; have := res_ok_inj hy1; subst this
    obtain ⟨cy1, _, hadd⟩ := res_bind_eq_ok hrest
    have hv := usize_add_eq_ok_val hadd
    omega
  have h3 : offInact.val + 32 = offR0.val := by
    unfold compact.OFF_ROUND0 at hR0
    obtain ⟨x, hx, hadd⟩ := res_bind_eq_ok hR0
    rw [hInact] at hx; have := res_ok_inj hx; subst this
    have hv := usize_add_eq_ok_val hadd
    simpa using hv.symm
  have h4 : offR0.val + 224 = offFR.val := by
    unfold compact.OFF_FOLDED_ROOT at hFR
    obtain ⟨x, hx, hadd⟩ := res_bind_eq_ok hFR
    rw [hR0] at hx; have := res_ok_inj hx; subst this
    have hv := usize_add_eq_ok_val hadd
    simpa using hv.symm
  have h5 : offFR.val + 32 = offR1.val := by
    unfold compact.OFF_ROUND1 at hR1
    obtain ⟨x, hx, hadd⟩ := res_bind_eq_ok hR1
    rw [hFR] at hx; have := res_ok_inj hx; subst this
    have hv := usize_add_eq_ok_val hadd
    simpa using hv.symm
  have h6 : offR1.val + 224 = offFin.val := by
    unfold compact.OFF_FINAL at hFin
    obtain ⟨x, hx, hadd⟩ := res_bind_eq_ok hFin
    rw [hR1] at hx; have := res_ok_inj hx; subst this
    have hv := usize_add_eq_ok_val hadd
    simpa using hv.symm
  have h7 : offFin.val ≤ offOp.val := by
    unfold compact.OFF_OPENINGS at hOp
    obtain ⟨x, _, hrest⟩ := res_bind_eq_ok hOp
    obtain ⟨f, hf, hadd⟩ := res_bind_eq_ok hrest
    rw [hFin] at hf; have := res_ok_inj hf; subst this
    have hv := usize_add_eq_ok_val hadd
    omega
  have h8 : offOp.val + 22 * 832 = offNodes.val := by
    obtain ⟨op, hop, hopv⟩ := compact_opening_val platformWord_holds
    unfold compact.OFF_NODES at hNodes
    obtain ⟨x, hx, hrest⟩ := res_bind_eq_ok hNodes
    rw [hop] at hx; have := res_ok_inj hx; subst this
    obtain ⟨qop, hqop, hrest2⟩ := res_bind_eq_ok hrest
    have hqopv := usize_mul_eq_ok_val hqop
    have hqv : compact.QUERIES.val = 22 := by unfold compact.QUERIES; decide
    obtain ⟨oo, hoo, hadd⟩ := res_bind_eq_ok hrest2
    rw [hOp] at hoo; have := res_ok_inj hoo; subst this
    have hv := usize_add_eq_ok_val hadd
    rw [hqopv, hqv, hopv] at hv
    omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem one_tx_slot_offset_vals (platform : I1.PlatformWord64)
    {offNodes : Usize} (hNodes : compact.OFF_NODES = ok offNodes)
    (hsmall : offNodes.val < 500000) :
    (verifier.candidate.one_tx.format.slot_offset 0#usize = ok offNodes) ∧
    (∃ s1 : Usize, verifier.candidate.one_tx.format.slot_offset 1#usize = ok s1 ∧
      s1.val = offNodes.val + 32 * 296) ∧
    (∃ s2 : Usize, verifier.candidate.one_tx.format.slot_offset 2#usize = ok s2 ∧
      s2.val = offNodes.val + 32 * 296 + 32 * 296) ∧
    (∃ s3 : Usize, verifier.candidate.one_tx.format.slot_offset 3#usize = ok s3 ∧
      s3.val = offNodes.val + 32 * 296 + 32 * 296 + 32 * 254) := by
  have hof : verifier.candidate.one_tx.format.OFF_NODES = ok offNodes := by
    unfold verifier.candidate.one_tx.format.OFF_NODES; exact hNodes
  have hsn0 : Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES 0#usize = ok 296#usize := by
    simp [verifier.candidate.one_tx.format.SLOT_NODES, Array.index_usize, Array.make]
  have hsn1 : Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES 1#usize = ok 296#usize := by
    simp [verifier.candidate.one_tx.format.SLOT_NODES, Array.index_usize, Array.make]
  have hsn2 : Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES 2#usize = ok 254#usize := by
    simp [verifier.candidate.one_tx.format.SLOT_NODES, Array.index_usize, Array.make]
  have hmul296 : (Std.Usize.wrapping_mul 32#usize 296#usize).val = 32 * 296 :=
    PlatformWord.usize_wrapping_mul_val 32#usize 296#usize (by decide)
  have hmul254 : (Std.Usize.wrapping_mul 32#usize 254#usize).val = 32 * 254 :=
    PlatformWord.usize_wrapping_mul_val 32#usize 254#usize (by decide)
  have h01 : (Std.Usize.wrapping_add 0#usize 1#usize) = 1#usize := by
    apply UScalar.eq_of_val_eq; rw [pv_usize_wrapping_add_val platform _ _ (by decide)]; decide
  have h12 : (Std.Usize.wrapping_add 1#usize 1#usize) = 2#usize := by
    apply UScalar.eq_of_val_eq; rw [pv_usize_wrapping_add_val platform _ _ (by decide)]; decide
  have h23 : (Std.Usize.wrapping_add 2#usize 1#usize) = 3#usize := by
    apply UScalar.eq_of_val_eq; rw [pv_usize_wrapping_add_val platform _ _ (by decide)]; decide
  have hlt01 : (0#usize : Usize) < 1#usize := by change (0#usize).val < (1#usize).val; decide
  have hlt02 : (0#usize : Usize) < 2#usize := by change (0#usize).val < (2#usize).val; decide
  have hlt12 : (1#usize : Usize) < 2#usize := by change (1#usize).val < (2#usize).val; decide
  have hlt03 : (0#usize : Usize) < 3#usize := by change (0#usize).val < (3#usize).val; decide
  have hlt13 : (1#usize : Usize) < 3#usize := by change (1#usize).val < (3#usize).val; decide
  have hlt23 : (2#usize : Usize) < 3#usize := by change (2#usize).val < (3#usize).val; decide
  have hstep : ∀ (slot «at» i n : Usize),
      i < slot →
      Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES i = ok n →
      verifier.candidate.one_tx.format.slot_offset_loop slot «at» i =
        verifier.candidate.one_tx.format.slot_offset_loop slot
          (Std.Usize.wrapping_add «at» (Std.Usize.wrapping_mul 32#usize n))
          (Std.Usize.wrapping_add i 1#usize) := by
    intro slot «at» i n hlt hsn
    unfold verifier.candidate.one_tx.format.slot_offset_loop
    rw [loop_step_2]
    unfold verifier.candidate.one_tx.format.slot_offset_loop.body
    simp only [hlt, ↓reduceIte, hsn, Aeneas.Std.lift, bind_tc_eq, bind_ok]
  have hdone : ∀ (slot «at» i : Usize), ¬ (i < slot) →
      verifier.candidate.one_tx.format.slot_offset_loop slot «at» i = ok «at» := by
    intro slot «at» i hge
    unfold verifier.candidate.one_tx.format.slot_offset_loop
    rw [loop_step_2]
    unfold verifier.candidate.one_tx.format.slot_offset_loop.body
    simp only [hge, ↓reduceIte, bind_tc_eq, bind_ok]
  have h0 : verifier.candidate.one_tx.format.slot_offset 0#usize = ok offNodes := by
    unfold verifier.candidate.one_tx.format.slot_offset
    rw [hof]; simp only [bind_tc_eq, bind_ok]
    exact hdone 0#usize offNodes 0#usize (by change ¬ ((0#usize).val < (0#usize).val); decide)
  let a1 := Std.Usize.wrapping_add offNodes (Std.Usize.wrapping_mul 32#usize 296#usize)
  have ha1v : a1.val = offNodes.val + 32 * 296 := by
    rw [pv_usize_wrapping_add_val platform _ _ (by omega), hmul296]
  let a2 := Std.Usize.wrapping_add a1 (Std.Usize.wrapping_mul 32#usize 296#usize)
  have ha2v : a2.val = offNodes.val + 32 * 296 + 32 * 296 := by
    rw [pv_usize_wrapping_add_val platform _ _ (by omega), ha1v, hmul296]
  let a3 := Std.Usize.wrapping_add a2 (Std.Usize.wrapping_mul 32#usize 254#usize)
  have ha3v : a3.val = offNodes.val + 32 * 296 + 32 * 296 + 32 * 254 := by
    rw [pv_usize_wrapping_add_val platform _ _ (by omega), ha2v, hmul254]
  have h1 : verifier.candidate.one_tx.format.slot_offset 1#usize = ok a1 := by
    unfold verifier.candidate.one_tx.format.slot_offset
    rw [hof]; simp only [bind_tc_eq, bind_ok]
    rw [hstep 1#usize offNodes 0#usize 296#usize hlt01 hsn0, h01]
    exact hdone 1#usize a1 1#usize (by change ¬ ((1#usize).val < (1#usize).val); decide)
  have h2 : verifier.candidate.one_tx.format.slot_offset 2#usize = ok a2 := by
    unfold verifier.candidate.one_tx.format.slot_offset
    rw [hof]; simp only [bind_tc_eq, bind_ok]
    rw [hstep 2#usize offNodes 0#usize 296#usize hlt02 hsn0, h01,
      hstep 2#usize a1 1#usize 296#usize hlt12 hsn1, h12]
    exact hdone 2#usize a2 2#usize (by change ¬ ((2#usize).val < (2#usize).val); decide)
  have h3 : verifier.candidate.one_tx.format.slot_offset 3#usize = ok a3 := by
    unfold verifier.candidate.one_tx.format.slot_offset
    rw [hof]; simp only [bind_tc_eq, bind_ok]
    rw [hstep 3#usize offNodes 0#usize 296#usize hlt03 hsn0, h01,
      hstep 3#usize a1 1#usize 296#usize hlt13 hsn1, h12,
      hstep 3#usize a2 2#usize 254#usize hlt23 hsn2, h23]
    exact hdone 3#usize a3 3#usize (by change ¬ ((3#usize).val < (3#usize).val); decide)
  exact ⟨h0, ⟨a1, h1, ha1v⟩, ⟨a2, h2, ha2v⟩, ⟨a3, h3, ha3v⟩⟩

/-! ## 5. `WideExact` Canonicality & `from_le_bytes (to_le_bytes x)` Round-Trip -/

/-- A `CM31` element is canonical when both M31 limbs are `< P = 2^31 - 1`. -/
def CM31Canonical (x : aspis_core.field.CM31) : Prop :=
  x.a.val < aspis_core.field.P.val ∧ x.b.val < aspis_core.field.P.val

/-- A `QM31` element is canonical when all 4 M31 limbs are `< P = 2^31 - 1`. -/
def QM31Canonical (x : aspis_core.field.QM31) : Prop :=
  CM31Canonical x.c0 ∧ CM31Canonical x.c1

/-- A `WideExact` element is canonical when all 8 M31 limbs are `< P = 2^31 - 1`. -/
def WideExactCanonical (x : aspis_core.field.wide_exact.WideExact) : Prop :=
  QM31Canonical x.c0 ∧ QM31Canonical x.c1

theorem field_P_val : aspis_core.field.P.val = 2147483647 := by
  unfold aspis_core.field.P; decide

theorem u32_wrapping_sub_of_le (a b : U32) (h : b.val ≤ a.val) :
    (Std.U32.wrapping_sub a b).val = a.val - b.val := by
  change (a.bv - b.bv).toNat = a.bv.toNat - b.bv.toNat
  exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem u32_wrapping_add_of_lt (a b : U32) (h : a.val + b.val < 4294967296) :
    (Std.U32.wrapping_add a b).val = a.val + b.val := by
  change (a.bv + b.bv).toNat = a.bv.toNat + b.bv.toNat
  rw [BitVec.toNat_add]
  have hpow : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  rw [hpow]
  exact Nat.mod_eq_of_lt h

theorem u64_wrapping_add_of_lt (a b : U64) (h : a.val + b.val < 18446744073709551616) :
    (Std.U64.wrapping_add a b).val = a.val + b.val := by
  change (a.bv + b.bv).toNat = a.bv.toNat + b.bv.toNat
  rw [BitVec.toNat_add]
  have hpow : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [hpow]
  exact Nat.mod_eq_of_lt h

theorem u64_and_le_right (a b : U64) : (a &&& b).val ≤ b.val := by
  change (a.bv &&& b.bv).toNat ≤ b.bv.toNat
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

theorem u64_shr31_val (x : U64) : (Std.U64.wrapping_shr x 31#u32).val = x.val / 2147483648 := by
  change (x.bv >>> ((31#u32).val % 64)).toNat = x.bv.toNat / 2147483648
  rw [BitVec.toNat_ushiftRight]
  have hmod : (31#u32 : U32).val % 64 = 31 := by decide
  have hpow : (2 : Nat) ^ 31 = 2147483648 := by norm_num
  rw [hmod, Nat.shiftRight_eq_div_pow, hpow]

theorem reduce_u64_lt_P (x : U64) {r : U32}
    (h : aspis_core.field.reduce_u64 x = ok r) :
    r.val < aspis_core.field.P.val := by
  unfold aspis_core.field.reduce_u64 at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  have hP : aspis_core.field.P.val = 2147483647 := field_P_val
  have hcastP : (UScalar.cast .U64 aspis_core.field.P).val = 2147483647 := by
    change (aspis_core.field.P.bv.setWidth 64).toNat = 2147483647
    rw [BitVec.toNat_setWidth, show aspis_core.field.P.bv.toNat = 2147483647 from hP]
  have hx : x.val < 18446744073709551616 := by
    have hb : x.val < 2 ^ 64 := x.hBounds
    have hpow : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    omega
  set i := UScalar.cast .U64 aspis_core.field.P
  set i1 := x &&& i
  set i2 := Std.U64.wrapping_shr x 31#u32
  set x1 := Std.U64.wrapping_add i1 i2
  set i4 := x1 &&& i
  set i5 := Std.U64.wrapping_shr x1 31#u32
  set x2 := Std.U64.wrapping_add i4 i5
  set x3 := UScalar.cast .U32 x2
  have hi1_le : i1.val ≤ i.val := u64_and_le_right x i
  have hi1 : i1.val ≤ 2147483647 := by omega
  have hi2_eq : i2.val = x.val / 2147483648 := u64_shr31_val x
  have hi2 : i2.val < 8589934592 := by omega
  have hx1 : x1.val = i1.val + i2.val := u64_wrapping_add_of_lt i1 i2 (by omega)
  have hi4_le : i4.val ≤ i.val := u64_and_le_right x1 i
  have hi4 : i4.val ≤ 2147483647 := by omega
  have hi5_eq : i5.val = x1.val / 2147483648 := u64_shr31_val x1
  have hi5 : i5.val < 5 := by omega
  have hx2 : x2.val = i4.val + i5.val := u64_wrapping_add_of_lt i4 i5 (by omega)
  have hx3 : x3.val = x2.val := by
    change (x2.bv.setWidth 32).toNat = x2.bv.toNat
    rw [BitVec.toNat_setWidth]
    have hpow : (2 : Nat) ^ 32 = 4294967296 := by norm_num
    rw [hpow]
    exact Nat.mod_eq_of_lt (by have : x2.bv.toNat = x2.val := rfl; omega)
  split at h
  · rename_i hge
    have hr := (res_ok_inj h).symm; subst hr
    have hge' : aspis_core.field.P.val ≤ x3.val := hge
    rw [u32_wrapping_sub_of_le x3 aspis_core.field.P hge']; omega
  · rename_i hlt
    have hr := (res_ok_inj h).symm; subst hr
    have : ¬ (aspis_core.field.P.val ≤ x3.val) := hlt
    omega

theorem m31_mul_lt_P (a b : aspis_core.field.M31) {r : aspis_core.field.M31}
    (h : aspis_core.field.M31.mul a b = ok r) :
    r.val < aspis_core.field.P.val := by
  unfold aspis_core.field.M31.mul at h
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at h
  obtain ⟨r', hr', hok⟩ := res_bind_eq_ok h
  have := res_ok_inj hok; subst this
  exact reduce_u64_lt_P _ hr'

theorem m31_reduce_u64_lt_P (x : U64) {r : aspis_core.field.M31}
    (h : aspis_core.field.M31.reduce_u64 x = ok r) :
    r.val < aspis_core.field.P.val := by
  unfold aspis_core.field.M31.reduce_u64 at h
  obtain ⟨r', hr', hok⟩ := res_bind_eq_ok h
  have := res_ok_inj hok; subst this
  exact reduce_u64_lt_P x hr'

theorem m31_add_lt_P {a b r : aspis_core.field.M31}
    (ha : a.val < aspis_core.field.P.val) (hb : b.val < aspis_core.field.P.val)
    (h : aspis_core.field.M31.add a b = ok r) :
    r.val < aspis_core.field.P.val := by
  unfold aspis_core.field.M31.add at h
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at h
  have hP := field_P_val
  set s := Std.U32.wrapping_add a b
  have hsv : s.val = a.val + b.val := u32_wrapping_add_of_lt a b (by omega)
  split at h
  · rename_i hge
    have hr := (res_ok_inj h).symm; subst hr
    have hge' : aspis_core.field.P.val ≤ s.val := hge
    rw [u32_wrapping_sub_of_le s aspis_core.field.P hge']; omega
  · rename_i hlt
    have hr := (res_ok_inj h).symm; subst hr
    have : ¬ (aspis_core.field.P.val ≤ s.val) := hlt
    omega

theorem m31_sub_lt_P {a b r : aspis_core.field.M31}
    (ha : a.val < aspis_core.field.P.val) (hb : b.val < aspis_core.field.P.val)
    (h : aspis_core.field.M31.sub a b = ok r) :
    r.val < aspis_core.field.P.val := by
  unfold aspis_core.field.M31.sub at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  have hP := field_P_val
  set i := Std.U32.wrapping_add a aspis_core.field.P
  have hiv : i.val = a.val + aspis_core.field.P.val := u32_wrapping_add_of_lt a aspis_core.field.P (by omega)
  set s := Std.U32.wrapping_sub i b
  have hsv : s.val = i.val - b.val := u32_wrapping_sub_of_le i b (by omega)
  split at h
  · rename_i hge
    have hr := (res_ok_inj h).symm; subst hr
    have hge' : aspis_core.field.P.val ≤ s.val := hge
    rw [u32_wrapping_sub_of_le s aspis_core.field.P hge']; omega
  · rename_i hlt
    have hr := (res_ok_inj h).symm; subst hr
    have : ¬ (aspis_core.field.P.val ≤ s.val) := hlt
    omega

theorem m31_double_lt_P {a r : aspis_core.field.M31}
    (ha : a.val < aspis_core.field.P.val) (h : aspis_core.field.M31.double a = ok r) :
    r.val < aspis_core.field.P.val :=
  m31_add_lt_P ha ha h

theorem cm31_add_canonical {x y r : aspis_core.field.CM31}
    (hx : CM31Canonical x) (hy : CM31Canonical y)
    (h : aspis_core.field.CM31.add x y = ok r) : CM31Canonical r := by
  unfold aspis_core.field.CM31.add at h
  obtain ⟨m, hm, h1⟩ := res_bind_eq_ok h
  obtain ⟨m1, hm1, h2⟩ := res_bind_eq_ok h1
  have hr := (res_ok_inj h2).symm; subst hr
  exact ⟨m31_add_lt_P hx.1 hy.1 hm, m31_add_lt_P hx.2 hy.2 hm1⟩

theorem cm31_sub_canonical {x y r : aspis_core.field.CM31}
    (hx : CM31Canonical x) (hy : CM31Canonical y)
    (h : aspis_core.field.CM31.sub x y = ok r) : CM31Canonical r := by
  unfold aspis_core.field.CM31.sub at h
  obtain ⟨m, hm, h1⟩ := res_bind_eq_ok h
  obtain ⟨m1, hm1, h2⟩ := res_bind_eq_ok h1
  have hr := (res_ok_inj h2).symm; subst hr
  exact ⟨m31_sub_lt_P hx.1 hy.1 hm, m31_sub_lt_P hx.2 hy.2 hm1⟩

theorem cm31_mul_canonical (x y : aspis_core.field.CM31) {r : aspis_core.field.CM31}
    (h : aspis_core.field.CM31.mul x y = ok r) : CM31Canonical r := by
  unfold aspis_core.field.CM31.mul at h
  obtain ⟨m0, hm0, h1⟩ := res_bind_eq_ok h
  obtain ⟨m1, hm1, h2⟩ := res_bind_eq_ok h1
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at h2
  obtain ⟨m2, hm2, h3⟩ := res_bind_eq_ok h2
  obtain ⟨m, hm, h4⟩ := res_bind_eq_ok h3
  obtain ⟨m3, hm3, h5⟩ := res_bind_eq_ok h4
  obtain ⟨m4, hm4, h6⟩ := res_bind_eq_ok h5
  have hr := (res_ok_inj h6).symm; subst hr
  have h0 := m31_mul_lt_P _ _ hm0
  have h1' := m31_mul_lt_P _ _ hm1
  have h2' := m31_reduce_u64_lt_P _ hm2
  exact ⟨m31_sub_lt_P h0 h1' hm, m31_sub_lt_P (m31_sub_lt_P h2' h0 hm3) h1' hm4⟩

theorem mul_by_r_canonical {x r : aspis_core.field.CM31}
    (hx : CM31Canonical x) (h : aspis_core.field.mul_by_r x = ok r) : CM31Canonical r := by
  unfold aspis_core.field.mul_by_r at h
  obtain ⟨m, hm, h1⟩ := res_bind_eq_ok h
  obtain ⟨m1, hm1, h2⟩ := res_bind_eq_ok h1
  obtain ⟨m2, hm2, h3⟩ := res_bind_eq_ok h2
  obtain ⟨m3, hm3, h4⟩ := res_bind_eq_ok h3
  have hr := (res_ok_inj h4).symm; subst hr
  exact ⟨m31_sub_lt_P (m31_double_lt_P hx.1 hm) hx.2 hm1,
    m31_add_lt_P hx.1 (m31_double_lt_P hx.2 hm2) hm3⟩

theorem qm31_add_canonical {x y r : aspis_core.field.QM31}
    (hx : QM31Canonical x) (hy : QM31Canonical y)
    (h : aspis_core.field.QM31.add x y = ok r) : QM31Canonical r := by
  unfold aspis_core.field.QM31.add at h
  obtain ⟨c, hc, h1⟩ := res_bind_eq_ok h
  obtain ⟨c1, hc1, h2⟩ := res_bind_eq_ok h1
  have hr := (res_ok_inj h2).symm; subst hr
  exact ⟨cm31_add_canonical hx.1 hy.1 hc, cm31_add_canonical hx.2 hy.2 hc1⟩

theorem qm31_sub_canonical {x y r : aspis_core.field.QM31}
    (hx : QM31Canonical x) (hy : QM31Canonical y)
    (h : aspis_core.field.QM31.sub x y = ok r) : QM31Canonical r := by
  unfold aspis_core.field.QM31.sub at h
  obtain ⟨c, hc, h1⟩ := res_bind_eq_ok h
  obtain ⟨c1, hc1, h2⟩ := res_bind_eq_ok h1
  have hr := (res_ok_inj h2).symm; subst hr
  exact ⟨cm31_sub_canonical hx.1 hy.1 hc, cm31_sub_canonical hx.2 hy.2 hc1⟩

theorem qm31_mul_canonical (x y : aspis_core.field.QM31) {r : aspis_core.field.QM31}
    (h : aspis_core.field.QM31.mul x y = ok r) : QM31Canonical r := by
  unfold aspis_core.field.QM31.mul at h
  obtain ⟨m0, hm0, h1⟩ := res_bind_eq_ok h
  obtain ⟨m1, hm1, h2⟩ := res_bind_eq_ok h1
  obtain ⟨c, _, h3⟩ := res_bind_eq_ok h2
  obtain ⟨c1, _, h4⟩ := res_bind_eq_ok h3
  obtain ⟨m2, hm2, h5⟩ := res_bind_eq_ok h4
  obtain ⟨c2, hc2, h6⟩ := res_bind_eq_ok h5
  obtain ⟨c3, hc3, h7⟩ := res_bind_eq_ok h6
  obtain ⟨c4, hc4, h8⟩ := res_bind_eq_ok h7
  obtain ⟨c5, hc5, h9⟩ := res_bind_eq_ok h8
  have hr := (res_ok_inj h9).symm; subst hr
  have h0 := cm31_mul_canonical _ _ hm0
  have h1' := cm31_mul_canonical _ _ hm1
  have h2' := cm31_mul_canonical _ _ hm2
  exact ⟨cm31_add_canonical h0 (mul_by_r_canonical h1' hc2) hc3,
    cm31_sub_canonical (cm31_sub_canonical h2' h0 hc4) h1' hc5⟩

theorem wideExact_zero_canonical : WideExactCanonical aspis_core.field.wide_exact.WideExact.ZERO := by
  unfold WideExactCanonical QM31Canonical CM31Canonical
    aspis_core.field.wide_exact.WideExact.ZERO aspis_core.field.QM31.ZERO aspis_core.field.P
  decide

theorem wideExact_add_canonical {x y r : aspis_core.field.wide_exact.WideExact}
    (hx : WideExactCanonical x) (hy : WideExactCanonical y)
    (h : aspis_core.field.wide_exact.WideExact.add x y = ok r) : WideExactCanonical r := by
  unfold aspis_core.field.wide_exact.WideExact.add at h
  obtain ⟨q, hq, h1⟩ := res_bind_eq_ok h
  obtain ⟨q1, hq1, h2⟩ := res_bind_eq_ok h1
  have hr := (res_ok_inj h2).symm; subst hr
  exact ⟨qm31_add_canonical hx.1 hy.1 hq, qm31_add_canonical hx.2 hy.2 hq1⟩

theorem wideExact_mul_canonical (x y : aspis_core.field.wide_exact.WideExact)
    {r : aspis_core.field.wide_exact.WideExact}
    (h : aspis_core.field.wide_exact.WideExact.mul x y = ok r) : WideExactCanonical r := by
  unfold aspis_core.field.wide_exact.WideExact.mul at h
  obtain ⟨ac, hac, h1⟩ := res_bind_eq_ok h
  obtain ⟨bd, hbd, h2⟩ := res_bind_eq_ok h1
  obtain ⟨q, _, h3⟩ := res_bind_eq_ok h2
  obtain ⟨q1, _, h4⟩ := res_bind_eq_ok h3
  obtain ⟨cross, hcross, h5⟩ := res_bind_eq_ok h4
  obtain ⟨q2, hq2, h6⟩ := res_bind_eq_ok h5
  obtain ⟨q3, hq3, h7⟩ := res_bind_eq_ok h6
  obtain ⟨q4, hq4, h8⟩ := res_bind_eq_ok h7
  obtain ⟨q5, hq5, h9⟩ := res_bind_eq_ok h8
  have hr := (res_ok_inj h9).symm; subst hr
  have hac' := qm31_mul_canonical _ _ hac
  have hbd' := qm31_mul_canonical _ _ hbd
  have hcr' := qm31_mul_canonical _ _ hcross
  have hq2' : QM31Canonical q2 := by
    unfold aspis_core.field.wide_exact.mul_u at hq2
    obtain ⟨c, hc, hok⟩ := res_bind_eq_ok hq2
    have := (res_ok_inj hok).symm; subst this
    exact ⟨mul_by_r_canonical hbd'.2 hc, hbd'.1⟩
  exact ⟨qm31_add_canonical hac' hq2' hq3,
    qm31_sub_canonical (qm31_sub_canonical hcr' hac' hq4) hbd' hq5⟩

theorem wideExact_mul_m31_canonical (x : aspis_core.field.wide_exact.WideExact)
    (rhs : aspis_core.field.M31) {r : aspis_core.field.wide_exact.WideExact}
    (h : aspis_core.field.wide_exact.WideExact.mul_m31 x rhs = ok r) : WideExactCanonical r := by
  unfold aspis_core.field.wide_exact.WideExact.mul_m31 at h
  obtain ⟨i, _, h1⟩ := res_bind_eq_ok h
  obtain ⟨q, hq, h2⟩ := res_bind_eq_ok h1
  obtain ⟨q1, hq1, h3⟩ := res_bind_eq_ok h2
  have hr := (res_ok_inj h3).symm; subst hr
  have hqm : ∀ (z : aspis_core.field.QM31) (w : aspis_core.field.QM31),
      aspis_core.field.QM31.mul_m31 z i = ok w → QM31Canonical w := by
    intro z w hw
    unfold aspis_core.field.QM31.mul_m31 at hw
    obtain ⟨c, hc, h4⟩ := res_bind_eq_ok hw
    obtain ⟨c1, hc1, h5⟩ := res_bind_eq_ok h4
    have := (res_ok_inj h5).symm; subst this
    have hcm : ∀ (u v : aspis_core.field.CM31),
        aspis_core.field.CM31.mul_m31 u i = ok v → CM31Canonical v := by
      intro u v hv
      unfold aspis_core.field.CM31.mul_m31 at hv
      obtain ⟨m, hm, h6⟩ := res_bind_eq_ok hv
      obtain ⟨m1, hm1, h7⟩ := res_bind_eq_ok h6
      have := (res_ok_inj h7).symm; subst this
      exact ⟨m31_mul_lt_P _ _ hm, m31_mul_lt_P _ _ hm1⟩
    exact ⟨hcm _ _ hc, hcm _ _ hc1⟩
  exact ⟨hqm _ _ hq, hqm _ _ hq1⟩

theorem u32_from_le_bytes_to_le_bytes (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  have hval : (core.num.U32.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp [core.num.U32.to_le_bytes]
  apply UScalar.eq_of_val_eq
  unfold core.num.U32.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast]
  rw [hval, List.map_map]
  have hmap : List.map (U8.bv ∘ @UScalar.mk UScalarTy.U8) x.bv.toLEBytes = x.bv.toLEBytes := by
    simp [Function.comp]
  rw [hmap]
  have h := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (by decide) x.bv)
  simpa [BitVec.toNat_cast] using h

theorem wideExact_from_le_bytes_of_to_le_bytes
    {x : aspis_core.field.wide_exact.WideExact}
    (hx : WideExactCanonical x)
    {a : Array U8 32#usize}
    (hto : aspis_core.field.wide_exact.WideExact.to_le_bytes x = ok a)
    {s : Slice U8} (hs : s.val = a.val) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes s = ok (some x) := by
  unfold aspis_core.field.wide_exact.WideExact.to_le_bytes at hto
  unfold aspis_core.field.wide_exact.WideExact.to_limbs at hto
  simp only [bind_tc_eq, bind_ok] at hto
  set limbs : Array U32 8#usize := Array.make 8#usize
    [x.c0.c0.a, x.c0.c0.b, x.c0.c1.a, x.c0.c1.b,
     x.c1.c0.a, x.c1.c0.b, x.c1.c1.a, x.c1.c1.b]
  have hloop : ∀ (rem : Nat) (k : Usize) (buf res : Array U8 32#usize),
      k.val + rem = 8 →
      aspis_core.field.wide_exact.WideExact.to_le_bytes_loop limbs buf k = ok res →
      (∀ i < 4 * k.val, res.val[i]? = buf.val[i]?) ∧
      (∀ j, k.val ≤ j → j < 8 →
        ∀ t < 4, res.val[4 * j + t]? =
          ((core.num.U32.to_le_bytes (limbs.val[j]!)).val)[t]?) := by
    intro rem
    induction rem with
    | zero =>
      intro k buf res hk hrun
      unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop at hrun
      rw [loop_step_2] at hrun
      unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body at hrun
      have hlc : aspis_core.field.wide_exact.WideExact.LIMB_COUNT.val = 8 := by
        unfold aspis_core.field.wide_exact.WideExact.LIMB_COUNT; decide
      have hnotlt : ¬ (k < aspis_core.field.wide_exact.WideExact.LIMB_COUNT) := by
        change ¬ (k.val < aspis_core.field.wide_exact.WideExact.LIMB_COUNT.val); omega
      simp only [hnotlt, ↓reduceIte, bind_tc_eq, bind_ok] at hrun
      have heq := (res_ok_inj hrun).symm; subst heq
      exact ⟨fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
    | succ m ih =>
      intro k buf res hk hrun
      unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop at hrun
      rw [loop_step_2] at hrun
      obtain ⟨cf, hbody, hcont⟩ := res_bind_eq_ok hrun
      unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body at hbody
      have hlc : aspis_core.field.wide_exact.WideExact.LIMB_COUNT.val = 8 := by
        unfold aspis_core.field.wide_exact.WideExact.LIMB_COUNT; decide
      have hlt : k < aspis_core.field.wide_exact.WideExact.LIMB_COUNT := by
        change k.val < aspis_core.field.wide_exact.WideExact.LIMB_COUNT.val; omega
      simp only [hlt, ↓reduceIte, Aeneas.Std.lift, bind_tc_eq, bind_ok] at hbody
      have h4u : (4#usize : Usize).val = 4 := by decide
      have h1u : (1#usize : Usize).val = 1 := by decide
      have hmul : (Std.Usize.wrapping_mul 4#usize k).val = 4 * k.val := by
        have hlt32 : (4#usize : Usize).val * k.val < 2 ^ 32 := by rw [h4u]; omega
        rw [PlatformWord.usize_wrapping_mul_val 4#usize k hlt32, h4u]
      have hadd : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize k) 4#usize).val =
          4 * k.val + 4 := by
        rw [pv_usize_wrapping_add_val platformWord_holds _ 4#usize (by omega), hmul, h4u]
      have hk1v : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        pv_usize_wrapping_add_val platformWord_holds k 1#usize (by omega)
      obtain ⟨p_im, him, hrest1⟩ := res_bind_eq_ok hbody
      rcases p_im with ⟨s_dst, back⟩
      obtain ⟨limb_k, hlimb, hrest2⟩ := res_bind_eq_ok hrest1
      obtain ⟨s_cp, hcp, hrest3⟩ := res_bind_eq_ok hrest2
      have hcf := (res_ok_inj hrest3).symm; subst hcf
      have hrest4 : aspis_core.field.wide_exact.WideExact.to_le_bytes_loop limbs
          (back s_cp) (Std.Usize.wrapping_add k 1#usize) = ok res := hcont
      have hlimb_eq : limb_k = limbs.val[k.val]! := by
        have hkl : k.val < limbs.val.length := by simp [limbs]; omega
        simp only [Array.index_usize, Array.getElem?_Usize_eq] at hlimb
        rw [List.getElem?_eq_getElem hkl] at hlimb
        have h1 := (res_ok_inj hlimb).symm
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
        exact h1
      subst hlimb_eq
      obtain ⟨_, rfl⟩ := slice_copy_from_slice_val s_dst _ s_cp hcp
      have hback_val : (back (Array.to_slice (core.num.U32.to_le_bytes (limbs.val[k.val]!)))).val =
          buf.val.setSlice! (4 * k.val) (core.num.U32.to_le_bytes (limbs.val[k.val]!)).val := by
        simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
          core.slice.index.Slice.index_mut,
          core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at him
        split at him
        · simp only [bind_tc_eq, bind_ok, pure] at him
          have hp := (res_ok_inj him).symm
          rcases Prod.mk.inj hp with ⟨_, hbeq⟩
          subst hbeq
          simp [hmul, Array.to_slice]
        · simp [bind_tc_eq] at him
      obtain ⟨hpre, hpost⟩ := ih (Std.Usize.wrapping_add k 1#usize)
        (back (Array.to_slice (core.num.U32.to_le_bytes (limbs.val[k.val]!)))) res
        (by omega) hrest4
      have hset_eq : ∀ i,
          (buf.val.setSlice! (4 * k.val) (core.num.U32.to_le_bytes (limbs.val[k.val]!)).val)[i]? =
          if 4 * k.val ≤ i ∧ i < 4 * k.val + 4 then
            (core.num.U32.to_le_bytes (limbs.val[k.val]!)).val[i - 4 * k.val]?
          else buf.val[i]? := by
        intro i
        have hbl : buf.val.length = 32 := by simpa using buf.property
        have htl : (core.num.U32.to_le_bytes (limbs.val[k.val]!)).val.length = 4 := by
          simpa using (core.num.U32.to_le_bytes (limbs.val[k.val]!)).property
        have hss : buf.val.setSlice! (4 * k.val) (core.num.U32.to_le_bytes (limbs.val[k.val]!)).val =
            buf.val.take (4 * k.val) ++ (core.num.U32.to_le_bytes (limbs.val[k.val]!)).val ++
            buf.val.drop (4 * k.val + 4) := by
          rw [list_setSlice_of_le buf.val _ (4 * k.val) (by omega), htl]
        rw [hss]
        by_cases hlt1 : i < 4 * k.val
        · have hnot : ¬ (4 * k.val ≤ i ∧ i < 4 * k.val + 4) := by omega
          rw [if_neg hnot, List.append_assoc, List.getElem?_append_left (by simp [hbl]; omega),
            List.getElem?_take_of_lt hlt1]
        · by_cases hlt2 : i < 4 * k.val + 4
          · have hyes : 4 * k.val ≤ i ∧ i < 4 * k.val + 4 := by omega
            rw [if_pos hyes, List.getElem?_append_left (by simp [hbl, htl]; omega),
              List.getElem?_append_right (by simp [hbl]; omega)]
            simp [hbl, show min (4 * k.val) 32 = 4 * k.val by omega]
          · have hnot : ¬ (4 * k.val ≤ i ∧ i < 4 * k.val + 4) := by omega
            rw [if_neg hnot, List.getElem?_append_right (by simp [hbl, htl]; omega)]
            simp [hbl, htl, List.getElem?_drop,
              show min (4 * k.val) 32 = 4 * k.val by omega,
              show 4 * k.val + 4 + (i - (4 * k.val + 4)) = i by omega]
      constructor
      · intro i hi
        rw [hpre i (by omega), hback_val, hset_eq i, if_neg (by omega)]
      · intro j hj1 hj2 t ht
        by_cases hjk : j = k.val
        · subst hjk
          rw [hpre (4 * k.val + t) (by omega), hback_val, hset_eq (4 * k.val + t),
            if_pos (by omega)]
          simp
        · exact hpost j (by omega) hj2 t ht
  obtain ⟨_, hbytes⟩ := hloop 8 0#usize (Array.repeat 32#usize 0#u8) a (by simp) hto
  have hbyte_at : ∀ (k : Usize) (j : Nat) (hj : j < 8) (t : Nat) (ht : t < 4),
      k.val = 4 * j + t →
      Slice.index_usize s k =
      ok ((core.num.U32.to_le_bytes (limbs.val[j]!)).val[t]!) := by
    intro k j hj t ht hkv
    have htl : t < (core.num.U32.to_le_bytes (limbs.val[j]!)).val.length := by
      have h4 : (core.num.U32.to_le_bytes (limbs.val[j]!)).val.length = 4 := by
        simpa using (core.num.U32.to_le_bytes (limbs.val[j]!)).property
      omega
    have hget := hbytes j (Nat.zero_le j) hj t ht
    rw [← hs] at hget
    have hidx : 4 * j + t < s.val.length := by
      have ha32 : a.val.length = 32 := by simpa using a.property
      have hs32 : s.val.length = 32 := by rw [hs]; exact ha32
      omega
    have hget' : s.val[4 * j + t] = (core.num.U32.to_le_bytes (limbs.val[j]!)).val[t]! := by
      rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem htl] at hget
      have h1 := Option.some.inj hget
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem htl, Option.getD_some]
      exact h1
    unfold Slice.index_usize
    simp only [Slice.getElem?_Usize_eq, hkv, List.getElem?_eq_getElem hidx, hget']
  have hchunk : ∀ (v : U32),
      core.num.U32.from_le_bytes (Array.make 4#usize
        [(core.num.U32.to_le_bytes v).val[0]!,
         (core.num.U32.to_le_bytes v).val[1]!,
         (core.num.U32.to_le_bytes v).val[2]!,
         (core.num.U32.to_le_bytes v).val[3]!]) = v := by
    intro v
    have h4 : (core.num.U32.to_le_bytes v).val.length = 4 := by
      simpa using (core.num.U32.to_le_bytes v).property
    have heq : Array.make 4#usize
        [(core.num.U32.to_le_bytes v).val[0]!,
         (core.num.U32.to_le_bytes v).val[1]!,
         (core.num.U32.to_le_bytes v).val[2]!,
         (core.num.U32.to_le_bytes v).val[3]!] = core.num.U32.to_le_bytes v := by
      rw [Array.eq_iff]
      simp only [Array.make, Array.from_val]
      rcases hc : (core.num.U32.to_le_bytes v).val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
        simp_all
    rw [heq, u32_from_le_bytes_to_le_bytes]
  unfold aspis_core.field.wide_exact.WideExact.from_le_bytes
  have hslen : Slice.len s = aspis_core.field.wide_exact.WideExact.BYTE_LEN := by
    apply UScalar.eq_of_val_eq
    have : a.val.length = 32 := by simpa using a.property
    have : aspis_core.field.wide_exact.WideExact.BYTE_LEN.val = 32 := by
      unfold aspis_core.field.wide_exact.WideExact.BYTE_LEN; decide
    simp [Slice.len, hs, *]
  simp only [hslen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hb := hbyte_at
  simp only [
    hb 0#usize 0 (by decide) 0 (by decide) (by decide), hb 1#usize 0 (by decide) 1 (by decide) (by decide),
    hb 2#usize 0 (by decide) 2 (by decide) (by decide), hb 3#usize 0 (by decide) 3 (by decide) (by decide),
    hb 4#usize 1 (by decide) 0 (by decide) (by decide), hb 5#usize 1 (by decide) 1 (by decide) (by decide),
    hb 6#usize 1 (by decide) 2 (by decide) (by decide), hb 7#usize 1 (by decide) 3 (by decide) (by decide),
    hb 8#usize 2 (by decide) 0 (by decide) (by decide), hb 9#usize 2 (by decide) 1 (by decide) (by decide),
    hb 10#usize 2 (by decide) 2 (by decide) (by decide), hb 11#usize 2 (by decide) 3 (by decide) (by decide),
    hb 12#usize 3 (by decide) 0 (by decide) (by decide), hb 13#usize 3 (by decide) 1 (by decide) (by decide),
    hb 14#usize 3 (by decide) 2 (by decide) (by decide), hb 15#usize 3 (by decide) 3 (by decide) (by decide),
    hb 16#usize 4 (by decide) 0 (by decide) (by decide), hb 17#usize 4 (by decide) 1 (by decide) (by decide),
    hb 18#usize 4 (by decide) 2 (by decide) (by decide), hb 19#usize 4 (by decide) 3 (by decide) (by decide),
    hb 20#usize 5 (by decide) 0 (by decide) (by decide), hb 21#usize 5 (by decide) 1 (by decide) (by decide),
    hb 22#usize 5 (by decide) 2 (by decide) (by decide), hb 23#usize 5 (by decide) 3 (by decide) (by decide),
    hb 24#usize 6 (by decide) 0 (by decide) (by decide), hb 25#usize 6 (by decide) 1 (by decide) (by decide),
    hb 26#usize 6 (by decide) 2 (by decide) (by decide), hb 27#usize 6 (by decide) 3 (by decide) (by decide),
    hb 28#usize 7 (by decide) 0 (by decide) (by decide), hb 29#usize 7 (by decide) 1 (by decide) (by decide),
    hb 30#usize 7 (by decide) 2 (by decide) (by decide), hb 31#usize 7 (by decide) 3 (by decide) (by decide),
    bind_tc_eq, bind_ok, Aeneas.Std.lift, hchunk]
  simp only [limbs, Array.make, List.getElem!_cons_zero, List.getElem!_cons_succ]
  unfold aspis_core.field.wide_exact.WideExact.from_limbs
  rcases hx with ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨⟨h4, h5⟩, ⟨h6, h7⟩⟩⟩
  have hng0 : ¬ (aspis_core.field.P.val ≤ x.c0.c0.a.val) := by omega
  have hng1 : ¬ (aspis_core.field.P.val ≤ x.c0.c0.b.val) := by omega
  have hng2 : ¬ (aspis_core.field.P.val ≤ x.c0.c1.a.val) := by omega
  have hng3 : ¬ (aspis_core.field.P.val ≤ x.c0.c1.b.val) := by omega
  have hng4 : ¬ (aspis_core.field.P.val ≤ x.c1.c0.a.val) := by omega
  have hng5 : ¬ (aspis_core.field.P.val ≤ x.c1.c0.b.val) := by omega
  have hng6 : ¬ (aspis_core.field.P.val ≤ x.c1.c1.a.val) := by omega
  have hng7 : ¬ (aspis_core.field.P.val ≤ x.c1.c1.b.val) := by omega
  simp [Array.index_usize, Array.make, bind_tc_eq, bind_ok,
    hng0, hng1, hng2, hng3, hng4, hng5, hng6, hng7]

end PTOP.R2L.Fix32Core
end
