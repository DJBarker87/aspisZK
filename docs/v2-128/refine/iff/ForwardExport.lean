import iff.InterfaceBridge
import rev.TopReverse

/-!
# Forward Export of `NodesOrd`, `StopsMinimal`, `StatementValid`, and `InputBytesMatch`

Exports the four predicates required by the reverse completeness theorem (`rev.TopReverse`) directly
from the translated verifier's acceptance (`verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())`),
for ANY clean oracle trace `CleanTrace Q t` (without modifying `fwd8/` or `rev/`):

1. `forward_exports_statementValid`: acceptance implies `StatementValid pub`.
2. `forward_exports_inputBytesMatch`: acceptance and `PublicMatch pub o data` imply
   `InputBytesMatch pub o data`.
3. `forward_exports_stopsMinimal`: the verifier's `TranscriptF5.queries` loop stopping behavior
   implies `StopsMinimal v2EquivFDec t (script log_t) stops` (both `scanBefore` and `scanAt`).
4. `forward_exports_nodesOrd`: `Run.Nodes` together with `traceScanTuple = some r.lines` implies
   `NodesOrd v2Geometry t att ord (bytes b.val) c₁ c₂ v`.
5. `forward_exports_wireAcceptance` & `forward_exports_wireAcceptance_library4`: combines the
   forward verification refinement with the four exports to conclude the exact `Rev.WireAcceptance`
   predicate (at `basisF`, `v2Geometry`, `v2Packing v2Geometry`, `v2Layout`) on any clean trace `t`
   containing the verifier's SHA-256 calls.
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
open aspis_statement.pool_v1.f5w24_terminal
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-! ### 1. Exporting `StatementValid` and `InputBytesMatch` from verifier acceptance -/

/-- Acceptance of `verify_unobserved_with_slices` under `SHA H` implies `StatementValid pub`. -/
theorem forward_exports_statementValid {H : Bytes → Block} (h : SHA H)
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    StatementValid pub := by
  obtain ⟨ps, ev, _⟩ := (verifier_execution H h pub o b s _ (.ok (.Ok ()))).mpr ⟨ok, by simp, rfl⟩
  have valid := verifier_format pub o b s ok
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨p, g, _, _, _, _, _, _, _, _, pre, _, _, prep, _, _, _, _, _⟩ :=
    accepted_log H h pub o b s ps ev
  obtain ⟨_, _, _, _, _, _, _, ⟨hst⟩⟩ :=
    prep_has_state_terminal h pub o b s _ g p pre len prep
  rcases hst with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hterm_st, _, _, _, _, _⟩
  exact statementValid_of_terminal hterm_st

/-- Acceptance of `verify_unobserved_with_slices` together with `PublicMatch pub o data` implies
`InputBytesMatch pub o data`. -/
theorem forward_exports_inputBytesMatch {H : Bytes → Block} (h : SHA H)
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {data : Bytes}
    (inputs : PublicMatch pub o data)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    InputBytesMatch pub o data :=
  (inputBytesMatch_iff_publicMatch_of_valid (forward_exports_statementValid h ok) o data).mpr inputs

/-! ### 2. Exporting `StopsMinimal` from `TranscriptF5.queries` -/

private theorem words_take_7 (b : Block) :
    (words b 0#usize 8).take 7 = words b 0#usize 7 := by
  simp only [words, List.take_succ_cons, List.take_zero]

private theorem readWords_take {k : ℕ} (xs : List U32) (s : Finset U32) :
    readWords k xs s = readWords k (xs.take k) s := by
  unfold readWords
  congr 1; funext i
  exact (List.getElem?_take_of_lt i.isLt).symm

private theorem partial_scan_prefix_map {k : ℕ} (hk : k ≤ 64) (H : Bytes → Block) (p : ℕ)
    (d : Block) :
    readWords k (outputs H p d) ∅ =
      (Partial.scan k
        (fun i : Fin k => Partial.unpack (fun j : Fin 8 => probeBlock H p d j.val) ⟨i.val, by omega⟩)
        ∅).map (Finset.map lineIndex) := by
  have hm := scan_map lineIndex k
    (fun i : Fin k => Partial.unpack (fun j : Fin 8 => probeBlock H p d j.val) ⟨i.val, by omega⟩) ∅
  rw [Finset.map_empty] at hm
  rw [← hm, readWords]
  congr 1
  funext i
  exact unpack_position H p d ⟨i.val, by omega⟩

private theorem blocks_logged_exact (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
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
      rw [readWords_take, words_take_7]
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
          rw [readWords_take, List.take_append_of_le_length (by rw [word_length]; decide), words_take_7]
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

private theorem scanState_of_queryCalls {H : Bytes → Block} {t : Exchange.Trace}
    (hc : TraceConsistent t) :
    ∀ (p : ℕ) (d : Block),
      (∀ k ∈ queryCalls H p d, (k, value (H k)) ∈ t) →
      ∀ j ≤ p, scanState t (value d) j = value (afterBlocks H j d)
  | 0, d, _, j, hj => by
    obtain rfl : j = 0 := by omega
    rfl
  | p + 1, d, hmem, 0, _ => rfl
  | p + 1, d, hmem, j + 1, hj => by
    have hmem2 : (suffix d 2, value (H (suffix d 2))) ∈ t :=
      hmem (suffix d 2) (by simp [queryCalls])
    have hadv : advance t (value d) [2] = some (value (H (suffix d 2))) := by
      unfold advance
      have hkey : octets (value d) ++ [2] = suffix d 2 := by unfold suffix; rw [octets_value]
      rw [hkey]
      exact lookup_eq_some_of_mem_consistent hc hmem2
    have hshift : ∀ n, scanState t (value d) (n + 1) = scanState t (value (H (suffix d 2))) n := by
      intro n
      induction n with
      | zero => simp [scanState, hadv]
      | succ n ihn =>
        change (advance t (scanState t (value d) (n + 1)) [2]).getD 0 =
          (advance t (scanState t (value (H (suffix d 2))) n) [2]).getD 0
        rw [ihn]
    rw [hshift j, afterBlocks]
    exact scanState_of_queryCalls hc p (H (suffix d 2))
      (fun k hk => hmem k (by simp [queryCalls, hk])) j (by omega)

private theorem truncated_eq_probeBlock_of_queryCalls {H : Bytes → Block} {t : Exchange.Trace}
    (hc : TraceConsistent t) {d : Block} {last : Fin 8}
    (hmem : ∀ k ∈ queryCalls H (last.val + 1) d, (k, value (H k)) ∈ t) :
    OnlineProof.truncated t (value d) last =
      fun j : Fin 8 => probeBlock H (last.val + 1) d j.val := by
  funext j
  unfold OnlineProof.truncated probeBlock
  have hle_iff : (j ≤ last) ↔ (j.val < last.val + 1) := by
    change j.val ≤ last.val ↔ j.val < last.val + 1; omega
  by_cases hj : j ≤ last
  · rw [ite_eq_left hj, ite_eq_left (hle_iff.mp hj)]
    unfold scanWord
    rw [scanState_of_queryCalls hc (last.val + 1) d hmem j.val (by omega)]
    have hmem_at : ∀ n (d' : Block), (∀ k ∈ queryCalls H n d', (k, value (H k)) ∈ t) →
        ∀ i < n, (suffix (afterBlocks H i d') 1, value (H (suffix (afterBlocks H i d') 1))) ∈ t := by
      intro n
      induction n with
      | zero => intro _ _ i hi; omega
      | succ n ih =>
        intro d' hm i hi
        cases i with
        | zero => exact hm (suffix d' 1) (by simp [queryCalls])
        | succ i =>
          simpa [afterBlocks] using ih (H (suffix d' 2)) (fun k hk => hm k (by simp [queryCalls, hk])) i (by omega)
    have hkey : octets (value (afterBlocks H j.val d)) ++ [1] = suffix (afterBlocks H j.val d) 1 := by
      unfold suffix; rw [octets_value]
    rw [hkey]
    exact lookup_eq_some_of_mem_consistent hc (hmem_at (last.val + 1) d hmem j.val (hle_iff.mp hj))
  · rw [ite_eq_right hj, ite_eq_right (mt hle_iff.mpr hj)]

/-- Forward export of `StopsMinimal`: the verifier's `TranscriptF5.queries` loop stopping behavior
directly forces both `scanBefore` and `scanAt` in `StopsMinimal`. -/
theorem forward_exports_stopsMinimal {Q : ℕ} {H : Bytes → Block}
    {e : Fin orderF ≃ F} {t : Exchange.Trace} {b : Script Q} {stops : Stops}
    (h : SHA H) (hc : TraceConsistent t)
    (hvalid : StopsValid e t b stops)
    (st : State) (final_msg : Slice U8) (hlen_fm : final_msg.val.length < 2 ^ 32)
    (q : Keys) (t5 : State) (l34 : List Bytes)
    (r34 : Returns H (Observed.TranscriptF5_queries st 34#u8 final_msg) (.Ok q, t5) l34)
    (hlen34 : l34.length = width34 stops)
    (hab34 : absorbed t b 34 = value (H (absorbKey st 34#u8 final_msg)))
    (hcalls_in_t : ∀ k ∈ l34, (k, value (H k)) ∈ t) :
    StopsMinimal e t b stops := by
  let key := absorbKey st 34#u8 final_msg
  let d := H key
  let a0 := Array.repeat 21#usize 0#u32
  have ok0 : Good a0 0#usize := by simp [Good, seen]
  obtain ⟨u, v, p, ev_loop, _, le8, pos8, hbef, hat⟩ :=
    blocks_logged_exact H h st.hash a0 0#usize 0#usize 0#usize
      (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8) d 8 (by simp) (by simp) ok0
  have ev_full : Returns H (Observed.TranscriptF5_queries st 34#u8 final_msg)
      (queryResult u v, { st with state := afterBlocks H p d }) (key :: queryCalls H p d) := by
    unfold Observed.TranscriptF5_queries
    have hinit : Returns H (Observed.TranscriptF5_absorb st 34#u8 final_msg)
        { st with state := d } [key] :=
      ⟨by rw [Observed.back_TranscriptF5_absorb]; exact absorb H h _ _ _ hlen_fm,
        absorb_requests H _ _ _ hlen_fm⟩
    rw [← List.append_nil (queryCalls H p d)]
    change Returns _ _ _ ([key] ++ (queryCalls H p d ++ []))
    apply returns_seq h hinit
    apply returns_seq h ev_loop
    simp only [queryResult, QUERIES]
    split <;> simp [returns_pure]
  obtain ⟨_, hl34⟩ := r34.same ev_full
  have hp_eq : p = stops.scan.val + 1 := by
    have h1 := congrArg List.length hl34
    rw [hlen34, List.length_cons, query_count] at h1
    unfold width34 at h1
    omega
  have hmem_q : ∀ k ∈ queryCalls H (stops.scan.val + 1) d, (k, value (H k)) ∈ t :=
    fun k hk => hcalls_in_t k (hl34 ▸ List.mem_cons_of_mem _ (hp_eq ▸ hk))
  have htrunc := truncated_eq_probeBlock_of_queryCalls hc hmem_q
  refine ⟨hvalid, ?_, ?_⟩
  · intro j hj
    have hj_lt : j.val < p - 1 := by
      have : j.val < stops.scan.val := hj
      omega
    obtain ⟨S, hS, hScard⟩ := hbef j.val hj_lt
    simp only [seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at hS
    rw [hp_eq] at hS
    rw [partial_scan_prefix_map (k := 8 * j.val + 7) (by omega) H (stops.scan.val + 1) d] at hS
    obtain ⟨S', hS', hmap⟩ := Option.map_eq_some_iff.mp hS
    refine ⟨S', ?_, ?_⟩
    · rw [hab34, htrunc]; exact hS'
    · have hcard : S'.card = S.card := by rw [← hmap, Finset.card_map]
      omega
  · intro hlt7
    have hp_lt8 : p < 8 := by omega
    obtain ⟨S, hS, hScard⟩ := hat hp_lt8
    simp only [seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at hS
    rw [hp_eq, Nat.add_sub_cancel] at hS
    rw [partial_scan_prefix_map (k := 8 * stops.scan.val + 7) (by omega) H (stops.scan.val + 1) d] at hS
    obtain ⟨S', hS', hmap⟩ := Option.map_eq_some_iff.mp hS
    refine ⟨S', ?_, ?_⟩
    · rw [hab34, htrunc]; exact hS'
    · have hcard : S'.card = S.card := by rw [← hmap, Finset.card_map]
      omega

/-! ### 3. Exporting `NodesOrd` from `Run.Nodes` and `traceScanTuple` -/

theorem scanList_eq_partialScanOrdered {A : Type} [DecidableEq A] :
    ∀ (k : ℕ) (x : Fin k → Option A) (acc : List A),
      scanList k x acc = partialScanOrdered k x acc
  | 0, _, _ => rfl
  | k + 1, x, acc => by
    unfold scanList partialScanOrdered
    by_cases h : acc.length = 21
    · simp [h]
    · simp only [h, ↓reduceIte]
      cases x 0 with
      | none => simp
      | some a =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        by_cases hm : a ∈ acc
        · simp only [hm, ↓reduceIte]
          exact scanList_eq_partialScanOrdered k (Fin.tail x) acc
        · simp only [hm, ↓reduceIte]
          exact scanList_eq_partialScanOrdered k (Fin.tail x) (acc ++ [a])

/-- When `traceScanTuple e t (script log .queries 0).pos = some lines`, the scan-order bijection
`scanOrderOrDefault` agrees pointwise with `lines`. -/
theorem scanOrderOrDefault_eq_of_traceScanTuple {Q : ℕ} {e : Fin orderF ≃ F}
    {t : Exchange.Trace} {l : List (Fin Q)} {log : Recorded t e l}
    {q : Sample} {lines : Fin 21 → Line₁}
    (hq : Partial.scan 64 (Partial.unpack (probe e t (script log .queries 0).pos .queries (0 : Fin 1))) ∅ = some q.val)
    (htuple : traceScanTuple e t (script log .queries 0).pos = some lines) :
    ∀ k : Fin 21, (scanOrderOrDefault (probe e t (script log .queries 0).pos .queries (0 : Fin 1)) q k).val = lines k := by
  intro k
  obtain ⟨L, hscanL, hndL, hsetL⟩ :=
    partial_scan_implies_scanList 64 _ [] q.val List.nodup_nil hq
  have hlenL : L.length = 21 := by
    rw [← List.toFinset_card_of_nodup hndL, hsetL]
    exact sample_card q
  have hps : partialScanOrdered 64
      (Partial.unpack (probe e t (script log .queries 0).pos .queries (0 : Fin 1))) [] = some L := by
    rw [← scanList_eq_partialScanOrdered]; exact hscanL
  unfold traceScanTuple at htuple
  rw [hps] at htuple
  simp only [hlenL, ↓reduceDIte, Option.some.injEq] at htuple
  have hlist := scanOrderOrDefault_eq_list
    (probe e t (script log .queries 0).pos .queries (0 : Fin 1)) q L hscanL hsetL k
  rw [hlist, ← htuple]

/-- Forward export of `NodesOrd`: any `Run.Nodes` witness whose permutation aligns `IOP.index`
with `lines`, together with `traceScanTuple = some lines`, directly yields `NodesOrd`. -/
theorem forward_exports_nodesOrd {Q : ℕ} {e : Fin orderF ≃ F}
    {t : Exchange.Trace} {l : List (Fin Q)} {log : Recorded t e l}
    {pack : Packing (v2 e) (Game v2Geometry m)}
    {success : ∀ i, (Online.readCoins e v2Geometry pack t log i).isSome}
    {leaves : Leaves Bytes} {x : Bytes} {perm : Fin 21 ≃ Fin 21} {c₁ c₂ v : Layers}
    {lines : Fin 21 → Line₁}
    (att_nodes : Run.Nodes v2Geometry t (Online.attempt e v2Geometry pack t log success leaves) x perm c₁ c₂ v)
    (halign : ∀ j : Fin 21,
      IOP.index v2Geometry m (Online.attempt e v2Geometry pack t log success leaves).w j = lines (perm j))
    (hq : Partial.scan 64 (Partial.unpack (probe e t (script log .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some ((Online.attempt e v2Geometry pack t log success leaves).w .queries : Sample).val)
    (htuple : traceScanTuple e t (script log .queries 0).pos = some lines) :
    let att := Online.attempt e v2Geometry pack t log success leaves
    let ord := scanOrderOrDefault (probe e t (script log .queries 0).pos .queries (0 : Fin 1)) (att.w .queries)
    NodesOrd v2Geometry t att ord x c₁ c₂ v := by
  intro att ord
  apply (nodesOrd_iff_nodes_aligned v2Geometry t att ord x c₁ c₂ v).mpr
  refine ⟨perm, att_nodes, ?_⟩
  intro k
  unfold Run.rowIndex
  have h1 := halign (perm.symm k)
  rw [Equiv.apply_symm_apply] at h1
  exact h1.trans (scanOrderOrDefault_eq_of_traceScanTuple hq htuple k).symm

/-! ### 4. Complete forward export to `Rev.WireAcceptance` for any `CleanTrace Q t` -/

private theorem source_log_with_queries_iff {H : Bytes → Block} (h : SHA H)
    {pub o b s data} (inputs : PublicMatch pub o data)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧
      Source H pub o b s ks r ∧
      ∃ l log stops z, Reader H ks (bytes b.val) data r l log stops z ∧
        AbsorbedMatch H ks log b s r ∧
        ∃ (st34 : State) (final_msg : Slice U8) (t5 : State) (l34 : List Bytes),
          final_msg.val.length < 2 ^ 32 ∧
          Returns H (Observed.TranscriptF5_queries st34 34#u8 final_msg) (.Ok r.p.queries, t5) l34 ∧
          l34.length = width34 stops ∧
          absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 34 =
            value (H (absorbKey st34 34#u8 final_msg)) ∧
          (∀ k ∈ l34, k ∈ ks ∧ Pin3Wire.swapHeader k = k) := by
  obtain ⟨ps, ev, eq⟩ := (verifier_execution H h pub o b s _ (.ok (.Ok ()))).mpr ⟨ok, by simp, rfl⟩
  have valid := verifier_format pub o b s ok
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨p, g, msg, claim, rhs, geo, cert, w, root, lines, pre, mid, order, prep, sampled, rel, trees, ce, fin⟩ :=
    accepted_log H h pub o b s ps ev
  have phases := prep_phases H h pub o b s _ _ p _ len prep
  have coins := prepared_coins h phases len
  have cp := prepared_canonical H h pub o b s _ g p pre valid coins.1 prep
  have cr := relation_canonical coins rel
  obtain ⟨u, v, arr, folds, final⟩ := fin cp coins.2.2.1 cr
  obtain ⟨_, _, _, cc, _⟩ := two_folds valid rel cp coins.2.2.1
  obtain ⟨_, z, rfl, _, c₀, c₁, finish⟩ := final_positions final cc cr _ ce _ _ _ order
  let r : Values := ⟨p, g, msg, claim, rhs, geo, cert, w, root, lines, u, v⟩
  have src : Source H pub o b s (ps.map keyBytes) r :=
    ⟨valid, coins, sampled, rel, ⟨cp, cc, cr⟩, arr, folds, c₀, c₁, pre, mid, order, prep, final, trees⟩
  obtain ⟨sz, head⟩ := initial_match h inputs len prep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, nm, _⟩ := final
  obtain ⟨initial, vals, tail, last, seed, ood, inactive, first_s, second_s, final_msg,
    st0, t₁, t₂, t₃, t₄, t₅, t₆, u_p, v_p, win, eo, ed, ef, ec, el, ea, ps_eq,
    l27, seedCalls, l30, l31, l32, l33, l34, l35, r27, rseed, r30, r31, r32, r33, r34, r35, order_p⟩ := phases
  obtain ⟨init, tagged, _, rfl, size_t, chain, _, _, fr⟩ := win
  obtain ⟨out, o_seg, k27, h27, retry⟩ := outside_row h s last (fun c => (fr c).2) r27 rseed
  obtain ⟨lt_fm, ff⟩ := final_frame _ _ valid el
  have hlen_fm : final_msg.val.length < 2 ^ 32 := by rw [lt_fm]; decide
  obtain ⟨scan, q_seg, k34, h34, scanOk⟩ := scan_row h hlen_fm ff r34
  let stops : Stops := ⟨out, scan⟩
  have a_seg := one_affine h stops (short_section len (by decide) (by decide) eo) (frame30 _ _ valid eo) r30
  have d_seg := one_short h stops 31#u8 (by decide) (short_section len (by decide) (by decide) ed) (frame31 _ _ valid ed) r31
  have f_seg := one_pair_row h stops 32#u8 (by decide) (short_section len (by decide) (by decide) ef) (frame32 _ _ valid ef) r32
  have c_seg := one_pair_row h stops 33#u8 (by decide) (short_section len (by decide) (by decide) ec) (frame33 _ _ valid ec) r33
  have z_seg := one_short h stops 35#u8 (by decide) (by simp) (frame35 (bytes b.val)) r35
  have u27 := o_seg scan
  have u34 := q_seg out
  have all := u27.cons (a_seg.cons (d_seg.cons (f_seg.cons (c_seg.cons (u34.cons z_seg.last)))))
  obtain ⟨u0, v0, w0, ca, cb, cc, fa, fb, fc, diff, hpz, _, hl27⟩ := outside_run h s last tail r27
  obtain ⟨g0, ev30, hpref30⟩ := affine_run H h st0 ood (short_section len (by decide) (by decide) eo)
  obtain ⟨eq30, hl30⟩ := r30.same ev30
  have hg0 : g = g0 := (Prod.mk.inj eq30).1
  subst hg0
  obtain ⟨kap0, ev31, _, hkap0⟩ := scalar_log H h t₁ 31#u8 inactive (short_section len (by decide) (by decide) ed)
  obtain ⟨eq31, hl31⟩ := r31.same ev31
  have hkap1 : p.kappa = kap0 := (Prod.mk.inj eq31).1
  obtain ⟨u1, ev32⟩ := pair_run H h t₂ 32#u8 first_s (short_section len (by decide) (by decide) ef)
  obtain ⟨eq32, hl32⟩ := r32.same ev32
  obtain ⟨u2, ev32', _, hu2⟩ := fold_pair H h t₂ 32#u8 first_s (short_section len (by decide) (by decide) ef)
  have hu_eq : u_p = u2 := by
    have h1 := r32.1; rw [Observed.back_TranscriptF5_scalar_g] at h1
    rw [h1, Result.ok.injEq, Prod.mk.injEq] at ev32'; exact ev32'.1
  obtain ⟨v1, ev33⟩ := pair_run H h t₃ 33#u8 second_s (short_section len (by decide) (by decide) ec)
  obtain ⟨eq33, hl33⟩ := r33.same ev33
  obtain ⟨v2, ev33', _, hv2⟩ := fold_pair H h t₃ 33#u8 second_s (short_section len (by decide) (by decide) ec)
  have hv_eq : v_p = v2 := by
    have h1 := r33.1; rw [Observed.back_TranscriptF5_scalar_g] at h1
    rw [h1, Result.ok.injEq, Prod.mk.injEq] at ev33'; exact ev33'.1
  obtain ⟨rho0, ev35, _, hrho0⟩ := scalar_log H h t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)) (by simp)
  obtain ⟨eq35, hl35⟩ := r35.same ev35
  have hrho1 : p.rho = rho0 := (Prod.mk.inj eq35).1
  have hl34_head : l34.head? = some (absorbKey t₄ 34#u8 final_msg) := by
    obtain ⟨_, _, _, ev34, _, _, _⟩ := query_schedule_ordered H h t₄ final_msg hlen_fm
    obtain ⟨_, hl34_eq⟩ := r34.same ev34
    rw [hl34_eq]; rfl
  rw [← List.append_assoc l27 seedCalls] at order_p
  have np : pre.length = preparedSize stops := by
    rw [order_p, List.length_append, List.length_cons, size_t, List.length_append, u27.1]
    simp only [List.length_append, a_seg.1, d_seg.1, f_seg.1, c_seg.1, u34.1, z_seg.1, stops, preparedSize]
    omega
  have evStops : StopEvidence H pre stops p.queries := by
    intro post'
    rw [order_p]
    refine ⟨k27, k34, ?_, ?_, retry _ (fun key hk => by simp [hk]), scanOk _ (fun key hk => by simp [hk])⟩
    · simpa only [List.append_assoc] using at_head h27 (init :: tagged)
        (seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post') (n := 82)
        (by rw [List.length_cons, size_t])
    · simpa only [List.append_assoc] using at_head h34
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33) (l35 ++ post')
        (n := 82 + width27 stops + 71) (by
          rw [List.length_append, List.length_append, List.length_append, List.length_append,
            List.length_append, u27.1, List.length_cons, size_t, a_seg.1, d_seg.1, f_seg.1, c_seg.1])
  have pb : PrepBlocks H pre stops p g := by
    constructor
    · intro post'
      refine ⟨last, tail, u0, v0, w0, ca, cb, cc, ?_, fa, fb, fc, diff, hpz⟩
      rw [order_p]
      have hh27 : l27.head? = some (row27 last tail) := by rw [hl27]; rfl
      simpa only [List.append_assoc] using at_head hh27 (init :: tagged)
        (seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post') (n := 82)
        (by rw [List.length_cons, size_t])
    · intro post'
      refine ⟨absorbKey st0 30#u8 ood, ?_, hpref30⟩
      rw [order_p]
      have hh30 : l30.head? = some (absorbKey st0 30#u8 ood) := by rw [hl30]; rfl
      simpa only [List.append_assoc] using at_head hh30 ((init :: tagged) ++ (l27 ++ seedCalls))
        (l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post') (n := 82 + width27 stops)
        (by rw [List.length_append, List.length_cons, size_t, u27.1])
    · intro post'
      refine ⟨absorbKey t₁ 31#u8 inactive, ?_, hkap1 ▸ hkap0⟩
      rw [order_p]
      have hh31 : l31.head? = some (absorbKey t₁ 31#u8 inactive) := by rw [hl31]; rfl
      simpa only [List.append_assoc] using at_head hh31
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30)
        (l32 ++ l33 ++ l34 ++ l35 ++ post') (n := 82 + width27 stops + 60)
        (by rw [List.length_append, List.length_append, List.length_cons, size_t, u27.1, a_seg.1])
    · intro post'
      refine ⟨absorbKey t₂ 32#u8 first_s, u_p, v_p, ea, ?_, hu_eq ▸ hu2⟩
      rw [order_p]
      have hh32 : l32.head? = some (absorbKey t₂ 32#u8 first_s) := by rw [hl32]; rfl
      simpa only [List.append_assoc] using at_head hh32
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31)
        (l33 ++ l34 ++ l35 ++ post') (n := 82 + width27 stops + 63)
        (by rw [List.length_append, List.length_append, List.length_append,
              List.length_cons, size_t, u27.1, a_seg.1, d_seg.1])
    · intro post'
      refine ⟨absorbKey t₃ 33#u8 second_s, u_p, v_p, ea, ?_, hv_eq ▸ hv2⟩
      rw [order_p]
      have hh33 : l33.head? = some (absorbKey t₃ 33#u8 second_s) := by rw [hl33]; rfl
      simpa only [List.append_assoc] using at_head hh33
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32)
        (l34 ++ l35 ++ post') (n := 82 + width27 stops + 67)
        (by rw [List.length_append, List.length_append, List.length_append,
              List.length_append, List.length_cons, size_t, u27.1, a_seg.1, d_seg.1, f_seg.1])
    · intro post'
      refine ⟨absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)), ?_, hrho1 ▸ hrho0⟩
      rw [order_p]
      have hh35 : l35.head? = some (absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8))) := by
        rw [hl35]; rfl
      simpa only [List.append_assoc] using at_head hh35
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33 ++ l34) post'
        (n := 82 + width27 stops + 71 + width34 stops)
        (by rw [List.length_append, List.length_append, List.length_append,
              List.length_append, List.length_append, List.length_append,
              List.length_cons, size_t, u27.1, a_seg.1, d_seg.1, f_seg.1, c_seg.1, u34.1])
  let ks := ps.map keyBytes
  let post := callsOf (Observed.merged_merkle_f5 b p root s) H
  have size_ks : preparedSize stops + 21 ≤ ks.length := by
    change preparedSize stops + 21 ≤ (ps.map keyBytes).length
    rw [order, List.length_append, List.length_append, nm, np]; omega
  obtain ⟨j, pos, _⟩ := make_positions stops ks.reverse.length (by simpa using size_ks) (fun _ _ => (0, 0, []))
  have save := pos
  obtain ⟨start, early, slots, f_pos, r50⟩ := pos
  have head' : ks.head? = some init := by simp [ks, order, order_p]
  have rows₁ := chain.steps r.claims stops ks [init]
    ((l27 ++ seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35) ++ mid ++ post)
    (by simp [ks, order, order_p, post, List.append_assoc]) j (fun i _ hi => early i hi)
  have seg : Segment H (bytes b.val) stops last p.state
      (l27 ++ seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35) (windows stops) := by
    rw [ps_eq]
    have all' := all
    simp only [List.append_assoc] at all' ⊢
    exact all'
  have rows₂ := seg r.claims ks (init :: tagged) (mid ++ post)
    (by simp [ks, order, order_p, post, List.append_assoc]) j
    (by rw [List.length_cons, size_t]; exact slots)
  rw [← np] at f_pos r50
  have first_h : ks.head? = some (Pin3Wire.pin3Header ++ data ++ slice (bytes b.val) 16 32) := by
    simp [ks, order, List.head?_append, head]
  have parsed := parse_rows H (bytes b.val) r.claims ks stops j init last p.state z valid head'
    start rows₁ rows₂ (finish stops j f_pos r50) data sz (Option.some.inj (head'.symm.trans first_h))
  rw [Pin3Wire.pin3ParseProof_eq_parseProof, mapTrace_history] at parsed
  have hlenEq : ks.reverse.length = (pin3Ks ks).reverse.length := by simp [pin3Ks]
  let j' : Script (pin3Ks ks).reverse.length := castScript hlenEq j
  have parsed' : parseProof (Refine.history (pin3H H) (pin3Ks ks)) j'
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z := by
    rw [castScript_parseProof]; exact parsed
  obtain ⟨l, log, short, same, okParse⟩ := recorded_parse (e := basisF) parsed'
  let sk : Script (pin3Ks ks).reverse.length := script log
  let k0 : Script ks.reverse.length := castScript hlenEq.symm sk
  have same0 : ∀ q ∈ (.copy, 0) :: rows.map stageOf,
      input (Refine.history H ks) (k0 q.1 q.2).pos =
      input (Refine.history H ks) (j q.1 q.2).pos := by
    intro q hq
    have hq' : input (Refine.history (pin3H H) (pin3Ks ks)) (sk q.1 q.2).pos =
        input (Refine.history (pin3H H) (pin3Ks ks)) (j' q.1 q.2).pos := same q hq
    rw [← mapTrace_history, ← castScript_input hlenEq.symm _ sk,
        castScript_input hlenEq _ j] at hq'
    exact input_eq_of_mapTrace hq'
  obtain ⟨validStops0, scanTest0⟩ := stops_at evStops (order.trans (List.append_assoc ..)) save same0
  have validStops : StopsValid basisF (Refine.history (pin3H H) (pin3Ks ks)) sk stops := by
    rw [← mapTrace_history, ← castScript_stopsValid hlenEq.symm]
    exact stopsValid_mapTrace validStops0
  have scanTest : ScanTest (Refine.history (pin3H H) (pin3Ks ks))
      (absorbed (Refine.history (pin3H H) (pin3Ks ks)) sk 34) stops.scan p.queries := by
    rw [← mapTrace_history, ← castScript_absorbed hlenEq.symm, absorbed_mapTrace]
    exact scanTest_mapTrace scanTest0
  have ab := absorbed_at order np nm arr pb save same (r := r)
  have hab34 : absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 34 =
      value (H (absorbKey t₄ 34#u8 final_msg)) := by
    have hreq34 : RequestAt ks (82 + width27 stops + 71) (absorbKey t₄ 34#u8 final_msg) := by
      have hks_exp : ks = ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33) ++
          l34 ++ (l35 ++ (mid ++ post)) := by
        change ps.map keyBytes = _
        rw [order, order_p]; simp [post, List.append_assoc]
      rw [hks_exp]
      simpa only [List.append_assoc] using at_head hl34_head
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33)
        (l35 ++ (mid ++ post)) (n := 82 + width27 stops + 71) (by
          rw [List.length_append, List.length_append, List.length_append, List.length_append,
            List.length_append, u27.1, List.length_cons, size_t, a_seg.1, d_seg.1, f_seg.1, c_seg.1])
    obtain ⟨_, _, _, _, _, p34, _, _⟩ := slots
    have hs34 := same0 (stageOf 34) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨34, by decide, rfl⟩))
    have hout34 : output (Refine.history (pin3H H) (pin3Ks ks)) (sk (stageOf 34).1 (stageOf 34).2).pos =
        output (Refine.history H ks) (k0 (stageOf 34).1 (stageOf 34).2).pos := by
      rw [← mapTrace_history, ← castScript_output hlenEq.symm _ sk]
      exact Pin3Wire.mapTrace_output (Refine.history H ks) (k0 (stageOf 34).1 (stageOf 34).2).pos
    exact hout34.trans (request_value hreq34 p34 hs34)
  have hsub34 : ∀ k ∈ l34, k ∈ ks ∧ Pin3Wire.swapHeader k = k := by
    obtain ⟨_, _, p34, ev34, _, _, _⟩ := query_schedule_ordered H h t₄ final_msg hlen_fm
    obtain ⟨_, hl34_eq⟩ := r34.same ev34
    have hlen_qc : ∀ n (d' : Block) k, k ∈ queryCalls H n d' → k.length = 33 := by
      intro n; induction n with
      | zero => intro _ _ hk; simp [queryCalls] at hk
      | succ n ih =>
        intro d' k hk
        simp only [queryCalls, List.mem_cons] at hk
        rcases hk with rfl | rfl | hk
        · simp [suffix, octets]
        · simp [suffix, octets]
        · exact ih _ _ hk
    intro k hk
    refine ⟨?_, ?_⟩
    · change k ∈ ps.map keyBytes
      rw [order, order_p]
      simp [hk]
    · rw [hl34_eq, List.mem_cons] at hk
      rcases hk with rfl | hk
      · apply Pin3Wire.swapHeader_of_len_ne
        · simp [absorbKey, frame, octets, le32, bytes_length, lt_fm]
        · simp [absorbKey, frame, octets, le32, bytes_length, lt_fm]
      · have h33 := hlen_qc _ _ k hk
        exact Pin3Wire.swapHeader_of_len_ne (by omega) (by omega)
  exact ⟨ps, r, ev, eq, src, l, log, stops, z, ⟨short, okParse, validStops, scanTest⟩, ab,
    t₄, final_msg, t₅, l34, hlen_fm, r34, u34.1, hab34, hsub34⟩

private theorem openingsAt_swapMagic_iff (x : Bytes) (k : Fin 21) :
    openingsAt (Pin3Wire.swapMagic x) k = openingsAt x k := by
  unfold openingsAt
  dsimp only
  rw [Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega)]

private theorem area_swapMagic_iff {x : Bytes} {off cap : ℕ} (ho : 7 ≤ off) {xs : Bytes}
    (h : area x off cap xs) : area (Pin3Wire.swapMagic x) off cap xs := by
  unfold area at h ⊢
  rwa [Pin3Wire.swapMagic_slice_ge7 x off (32 * cap) ho]

private theorem payload_word_swapMagic_iff (x : Bytes) (off : ℕ) (ho : 7 ≤ off) :
    Payload.word (Pin3Wire.swapMagic x) off = Payload.word x off := by
  unfold Payload.word
  have hg (n : ℕ) (hn : 7 ≤ n) : (Pin3Wire.swapMagic x)[n]? = x[n]? := by
    have := congrArg List.head? (Pin3Wire.swapMagic_drop_ge7 x n hn)
    simpa [List.head?_drop] using this
  rw [hg off (by omega), hg (off + 1) (by omega), hg (off + 2) (by omega), hg (off + 3) (by omega)]

private theorem hints_swapMagic_iff {x : Bytes} {lines : Fin 21 → Line₁}
    (h : hints x lines) : hints (Pin3Wire.swapMagic x) lines := by
  intro k f
  have hk := h k f
  unfold hint at hk ⊢
  rwa [payload_word_swapMagic_iff x _ (by omega)]

private theorem supertrace_leaves_and_nodes_aligned {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {stops : Stops} {data : Bytes} {z : Digest} {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    (h : SHA H) (src : Source H pub o b s ks r)
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hLeaf : LeafInjective t) (hsub : TraceContains t (value ∘ pin3H H) (pin3Ks ks))
    (ok_t : parseProof t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (scan_t : ScanTest t (absorbed t (script log_t) 34) stops.scan r.p.queries)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome) :
    ∃ leaves : Leaves Bytes,
      LeavesAt (bytes b.val) r.lines leaves ∧
      ∃ perm c₁ c₂ wv,
        (∀ j : Fin 21,
          IOP.index v2Geometry m (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves).w j =
            r.lines (perm j)) ∧
        Run.Nodes v2Geometry t
          (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
          (Pin3Wire.swapMagic (bytes b.val)) perm c₁ c₂ wv := by
  obtain ⟨pre, mid, order, _, _, trees⟩ := src.phases
  have len := src.wire.1.1
  rw [bytes_length] at len
  rw [Observed.back_merged_merkle_f5] at trees
  obtain ⟨sorted, r0, r1, rf, _, _, _, _, _, _, merges₀⟩ :=
    exact_openings h s b (by omega) r.p r.root r.lines src.sample.1 trees (pre ++ mid)
  rw [← order] at merges₀
  obtain ⟨h0, h1, h2, m0, m1, mf, s0, s1, sf⟩ := merges₀
  have m0' := merge_mapTrace m0; rw [mapTrace_history] at m0'
  have m1' := merge_mapTrace m1; rw [mapTrace_history] at m1'
  have mf' := merge_mapTrace mf; rw [mapTrace_history] at mf'
  have hsub' : ∀ p ∈ Refine.history (pin3H H) (pin3Ks ks), p ∈ t := history_subtrace_of_contains hsub
  have merges_t : OpeningMerges t b r.p r.root r.lines sorted :=
    ⟨h0, h1, h2, merge_of_subtrace hsub' m0', merge_of_subtrace hsub' m1',
      merge_of_subtrace hsub' mf', s0, s1, sf⟩
  have halign : ∀ leaves : Leaves Bytes,
      let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
      ∃ perm : Rows, ∀ j, IOP.index v2Geometry m a.w j = r.lines (perm j) := by
    intro leaves a
    obtain ⟨set, hit, same⟩ := scan_t
    have hq := query_read ord uniq ok_t (q := set) hit
    have g := (Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves).groups
      .queries (by decide) (by decide)
    let pos := (script log_t .queries 0).pos
    let read := Partial.scan 64 (Partial.unpack (probe v2EquivFDec t pos .queries (0 : Fin 1))) ∅
    change read = some set.val at hq
    change read = some (((v2PackingDec .queries).symm (a.w .queries) (0 : Fin 1) : Sample).val) at g
    have hq_id : ((v2PackingDec .queries).symm (a.w .queries) (0 : Fin 1) : Sample) = a.w .queries := by
      have h1 := v2PackingDec_queries ((v2PackingDec .queries).symm (a.w .queries))
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hq_id] at g
    have hval : (a.w .queries : Sample).val = set.val := Option.some.inj (g.symm.trans hq)
    apply order_rows v2Geometry a.w r.p.queries r.lines src.sample.1
    rw [hval]
    exact same
  obtain ⟨perm0, align0⟩ := halign ⟨fun _ => [], fun _ => [], fun _ => []⟩
  obtain ⟨leaves, consistent⟩ := leaves_from_consistent
    (lines_injective v2Geometry _ r.lines perm0 align0)
    (folded_leaves_consistent (merge_of_subtrace hsub' mf') hLeaf)
  obtain ⟨perm, align⟩ := halign leaves
  have roots := wire_roots h src
  have geo := (source_geometry src).2
  have hrec := recorded_roots log_t ok_t
  have hrec' : octets (script log_t .copy 0).root = slice (bytes b.val) 16 32 ∧
      octets (script log_t .theta 0).root = slice (bytes b.val) 73 32 ∧
      octets (script log_t .fold₁ 0).root = slice (bytes b.val) 10120 32 := by
    refine ⟨?_, ?_, ?_⟩
    · have := hrec.1; rwa [Pin3Wire.swapMagic_slice_ge7 _ 16 32 (by decide)] at this
    · have := hrec.2.1; rwa [Pin3Wire.swapMagic_slice_ge7 _ 73 32 (by decide)] at this
    · have := hrec.2.2; rwa [Pin3Wire.swapMagic_slice_ge7 _ 10120 32 (by decide)] at this
  obtain ⟨c₁, c₂, wv, hnd⟩ :=
    node_match (att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
      merges_t hrec' roots.first roots.second roots.folded perm
      ⟨align, consistent⟩ geo
  have hnodes : Run.Nodes v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
      (Pin3Wire.swapMagic (bytes b.val)) perm c₁ c₂ wv := by
    refine ⟨fun j => (openingsAt_swapMagic_iff _ _).trans (hnd.bytes j), ?_, ?_, ?_, hrec, ?_,
      hints_swapMagic_iff hnd.geometry⟩
    · simpa only [openingsAt_swapMagic_iff] using hnd.first
    · simpa only [openingsAt_swapMagic_iff] using hnd.second
    · simpa only [openingsAt_swapMagic_iff] using hnd.fold
    · exact ⟨area_swapMagic_iff (by decide) hnd.slots.1,
             area_swapMagic_iff (by decide) hnd.slots.2.1,
             area_swapMagic_iff (by decide) hnd.slots.2.2⟩
  exact ⟨leaves, consistent, perm, c₁, c₂, wv, align, hnodes⟩

private theorem supertrace_semantic_running_iff {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l₀ : List (Fin (pin3Ks ks).reverse.length)}
    {log₀ : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes}
    (h : SHA H) (inputs : PublicMatch pub o data)
    (pay : Payment.Public)
    (hStmt : StatementMatch pub pay.toStatement)
    (hChunks : SliceAsChunks)
    (src : Source H pub o b s ks r)
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ pin3H H) (pin3Ks ks))
    (ok₀ : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log₀)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (ok_t : parseProof t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (hab_eq : ∀ row ∈ rows,
      absorbed t (script log_t) row = absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log₀) row) :
    let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
    let a := packet v2Geometry t att
    StatementValid pub ∧
    (∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (att.w .masked : Fin 10 → F) j) ∧
    IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
      (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total 10 =
      terminal v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w
        (scaledMessages v2Geometry v2ScaledLayout a).answers := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  let a := packet v2Geometry t att
  have exec := Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hred_eq (w : Digest) : RO.reduce v2EquivFDec w = RO.reduce sampleBasis w := by
    rw [← basisF_eq_v2EquivFDec]; exact reduce_basis w
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨pre, mid, order, prep, _, _⟩ := src.phases
  obtain ⟨_, hhead⟩ := initial_match h inputs len prep
  obtain ⟨sem_sl, initial, vals, last, tail_ks, esem, hpre_eq, ⟨hst⟩⟩ :=
    prep_has_state_terminal h pub o b s _ r.g r.p pre len prep
  rcases hst with ⟨init, pos, sum, wide, tail, data27, s4, s5, rem_s, claims_arr, termVal, mask,
    eta, qmul, qadd, hks_st, hrows_st, htail_st, hparse_st, hdec_st, hs4_st, hchunks_st, htry_st,
    hterm_st, hmask_st, heta_st, hmul_st, hadd_st, heq_st⟩
  have hValid : StatementValid pub := statementValid_of_terminal hterm_st
  obtain ⟨u_sem, eu_sem, sz_sem, eq_sem⟩ := region b 16#usize 8040#usize 8024 (by decide) (by simp; omega)
  unfold sectionAt at esem
  rw [esem, Result.ok.injEq] at eu_sem; subst u_sem
  have hinit_match : init = Pin3Wire.pin3Header ++ data ++ slice (bytes b.val) 16 32 := by
    have h1 : pre.head? = some init := by rw [hpre_eq, hks_st]; rfl
    exact Option.some.inj (h1.symm.trans hhead)
  obtain ⟨hpos_end, chain, hvals_rows⟩ := read_rows_samples h sem_sl sz_sem eq_sem s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  obtain ⟨csum, vsum⟩ := read_rows_running H h (bytes b.val) r.claims sem_sl sz_sem eq_sem s
    (H init) (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  have hks_eq : ks = (init :: callsOf (Observed.read_rows sem_sl s (H init)
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H) ++
      (tail_ks ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H) := by
    rw [order, hpre_eq, hks_st]; simp [List.append_assoc]
  have hab₀ := early_absorbed_match hks_eq chain.size chain hinit_match ok₀
  have hrow_coin : ∀ (row : ℕ) (hrow : row < 27),
      ∃ kr, (callsOf (Observed.read_rows sem_sl s (H init)
          (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H)[3 * row]? = some kr ∧
        absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log₀) row = value (H kr) ∧
        absorbed t (script log_t) row = value (H kr) := by
    intro row hrow
    obtain ⟨kr, hkr, habr⟩ := hab₀ row hrow
    have hmem : row ∈ rows := by simp [rows]; omega
    exact ⟨kr, hkr, habr, (hab_eq row hmem).trans habr⟩
  have halpha : ∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (att.w .masked : Fin 10 → F) j := by
    intro j
    obtain ⟨kr1, hkr1, _, ha1⟩ := hvals_rows (17 + j.val) (by omega)
    obtain ⟨q, hq, cq, vq⟩ := ha1 (by omega)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin (17 + j.val) (by omega)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.semanticWords j
    have hs : Single .masked := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .masked) hs j (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    refine ⟨q, by simpa [Nat.add_sub_cancel_left] using hq, cq, ?_⟩
    rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]
  have hwide_eq : ∀ j : Fin 10, ∃ q, wide.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (att.w .equality : Fin 10 → F) j := by
    intro j
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows (5 + j.val) (by omega)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by omega)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin (5 + j.val) (by omega)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    have hidx : wideSlot (5 + j.val) = j.val := by
      unfold wideSlot; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [hidx] at hq
    obtain ⟨y, hy, ry⟩ := exec.groups .equality (by decide) (by decide) j
    have hs : Single .equality := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .equality) hs j (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have hwide_mu : ∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = att.w .mu := by
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows 15 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by decide)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin 15 (by decide)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.groups .mu (by decide) (by decide) (0 : Fin 1)
    have hs : Single .mu := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .mu) hs (0 : Fin 1) (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have hwide_eta : ∃ q, wide.val[11]? = some q ∧ CanonF q ∧ absF q = att.w .eta := by
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows 16 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by decide)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin 16 (by decide)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.groups .eta (by decide) (by decide) (0 : Fin 1)
    have hs : Single .eta := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .eta) hs (0 : Fin 1) (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have hwide_theta : ∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = att.w .theta := by
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows 4 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by decide)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin 4 (by decide)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.groups .theta (by decide) (by decide) (0 : Fin 1)
    have hs : Single .theta := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .theta) hs (0 : Fin 1) (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have hwide_copy : ∀ k : Fin 4, ∃ q, wide.val[13 + k.val]? = some q ∧ CanonF q ∧
      absF q = ((v2PackingDec .copy).symm (att.w .copy) k) := by
    intro k
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows k.val (by omega)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by omega)
    obtain ⟨kr2, hkr2, habj₀, habj_t⟩ := hrow_coin k.val (by omega)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    have hidx : wideSlot k.val = 13 + k.val := by unfold wideSlot; rw [ite_eq_left (by omega)]
    rw [hidx] at hq
    obtain ⟨y, hy, ry⟩ := exec.groups .copy (by decide) (by decide) k
    have hs : Single .copy := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .copy) hs k (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have htail_bytes : bytes tail.val = rowRecord (bytes b.val) 27#u8 := by
    have hle : pos.val ≤ sem_sl.val.length := by omega
    have ht := htail_st
    simp only [semanticTail, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, hle, ↓reduceIte, Result.ok.injEq] at ht
    have htv : tail.val = sem_sl.val.drop pos.val := by rw [← ht]; simp [Slice.drop]
    rw [htv, bytes, List.map_drop, ← bytes, eq_sem, hpos_end]
    simp only [rowRecord, slice, recordOffset, tagged, List.drop_take, List.drop_drop]; rfl
  obtain ⟨hdata27, hdec120, _⟩ := last_record (bytes b.val) r.claims last tail data27 vals
    htail_bytes hparse_st hdec_st
  have hb27 : a.body .ood 0 = pieces (bytes b.val) r.claims 27 2400 :=
    (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 27 [3] 2400
      (by decide) rfl (by decide)).trans (Pin3Wire.pieces_swapMagic _ _ _ _)
  have hvals_len : vals.val.length = 120 := hdec120.1
  have hvals_at : ∀ (k : Fin 4) (c : Fin 30),
      ∃ q, vals.val[30 * k.val + c.val]? = some q ∧ CanonF q ∧
        absF q = (scaledMessages v2Geometry v2ScaledLayout a).answers (Fin.castLE (by decide : 4 ≤ 7) k) c := by
    intro k c
    obtain ⟨q, hq, cq, vq⟩ := hdec120.2 (30 * k.val + c.val) (by omega)
    refine ⟨q, hq, cq, ?_⟩
    rw [vq, hdata27]
    simp only [scaledMessages, readAnswers, Fin.val_castLE, ite_eq_left k.isLt, hb27]
  have hv_sl : vals.slice.val = vals.val := rfl
  have hs4_val : s4.val = vals.val.take 90 := by
    have h90 : (Usize.wrapping_mul 3#usize COLS).val = 90 := by
      have hS : 90 < UScalar.size .Usize := UScalar.hSize 90#usize
      unfold COLS
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]
    have hlt90 : 90 ≤ vals.slice.length := by change 90 ≤ vals.slice.val.length; rw [hv_sl]; omega
    have hidx := hs4_st
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, h90,
      hlt90, ↓reduceIte, Result.ok.injEq] at hidx
    rw [← hidx]; simp only [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero, hv_sl]
  have hs4_len : s4.val.length = 90 := by rw [hs4_val, List.length_take, hvals_len]; decide
  obtain ⟨rows_c, rem_c, ech, _, hlen_rows, hrows_at⟩ := hChunks s4 hs4_len
  rw [hchunks_st, Result.ok.injEq, Prod.mk.injEq] at ech
  obtain ⟨rfl, rfl⟩ := ech
  have hclaims_val : claims_arr.val = s5.val := by
    have hlen3 : s5.len = 3#usize := UScalar.eq_of_val_eq (by simpa [Slice.len] using hlen_rows)
    have htr := htry_st
    simp [core.array.TryFromSharedArraySlice.try_from, hlen3] at htr
    rw [← htr]; simp
  have hclaims_at : ∀ k : Fin 3, ∀ c : Fin 30,
      ∃ row q, claims_arr.val[k.val]? = some row ∧ row.val[c.val]? = some q ∧
        CanonF q ∧ absF q = (scaledMessages v2Geometry v2ScaledLayout a).answers (Fin.castLE (by decide : 4 ≤ 7) ⟨k.val, by omega⟩) c := by
    intro k c
    obtain ⟨row, hrow, hrow_val⟩ := hrows_at k
    obtain ⟨q, hq, cq, vq⟩ := hvals_at ⟨k.val, by omega⟩ c
    refine ⟨row, q, by rw [hclaims_val]; exact hrow, ?_, cq, vq⟩
    rw [hrow_val, hs4_val, List.getElem?_take_of_lt c.isLt, List.getElem?_drop,
      List.getElem?_take_of_lt (by omega)]
    exact hq
  have h119 : (Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize).val = 119 := by
    have hS : 120 < UScalar.size .Usize := UScalar.hSize 120#usize
    have h90_lt : 3 * 30 < UScalar.size .Usize := by omega
    unfold COLS
    rw [Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
      UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt h90_lt,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨qmask, hqmask, cmask, vmask⟩ := hvals_at 3 29
  have hmask_eq : mask = qmask := by
    have hm := hmask_st
    have hq119 : vals.val[119]? = some qmask := hqmask
    have h119' : (3 * COLS.val + 29) % Usize.size = 119 := by simpa using h119
    simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize] at hm
    rw [h119', hv_sl, hq119, Result.ok.injEq] at hm
    exact hm.symm
  subst hmask_eq
  obtain ⟨qeta, hqeta, ceta, veta⟩ := hwide_eta
  have heta_eq : eta = qeta := by
    have he := heta_st
    have hget : wide[(11#usize)]? = some qeta := hqeta
    unfold Array.index_usize at he
    rw [hget] at he
    simp only [Result.ok.injEq] at he
    exact he.symm
  subst heta_eq
  obtain ⟨q0, hq0, cq0, vq0⟩ := hwide_copy 0
  obtain ⟨q1, hq1, cq1, vq1⟩ := hwide_copy 1
  obtain ⟨q2, hq2, cq2, vq2⟩ := hwide_copy 2
  obtain ⟨q3, hq3, cq3, vq3⟩ := hwide_copy 3
  have hcopy_unpack :
      ((v2PackingDec .copy).symm (att.w .copy) (0 : Fin 4)) = (att.w .copy : Challenges F).1.1 ∧
      ((v2PackingDec .copy).symm (att.w .copy) (1 : Fin 4)) = (att.w .copy : Challenges F).1.2 ∧
      ((v2PackingDec .copy).symm (att.w .copy) (2 : Fin 4)) = (att.w .copy : Challenges F).2.1 ∧
      ((v2PackingDec .copy).symm (att.w .copy) (3 : Fin 4)) = (att.w .copy : Challenges F).2.2 := by
    rcases (att.w .copy : Challenges F) with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨cterm, vterm⟩ := terminal_f5w24_refines pub pay hStmt claims_arr r.p.point_alpha wide termVal
    (a.w .copy) (a.w .theta) (a.w .equality) (a.w .mu) (a.w .masked)
    (fun i => (scaledMessages v2Geometry v2ScaledLayout a).answers (Fin.castLE (by decide : 4 ≤ 7) i))
    hterm_st hclaims_at halpha hwide_eq hwide_mu hwide_theta
    ⟨q0, q1, q2, q3, hq0, cq0, vq0.trans hcopy_unpack.1, hq1, cq1, vq1.trans hcopy_unpack.2.1,
      hq2, cq2, vq2.trans hcopy_unpack.2.2.1, hq3, cq3, vq3.trans hcopy_unpack.2.2.2⟩
  obtain ⟨qm, eqm, cqm, vqm⟩ := f_mul eta termVal ceta cterm
  rw [hmul_st, Result.ok.injEq] at eqm; subst eqm
  obtain ⟨qa, eqa, _, vqa⟩ := f_add mask qmul cmask cqm
  rw [hadd_st, Result.ok.injEq] at eqa; subst eqa
  have hbody16 : a.body .eta 0 = pieces (bytes b.val) r.claims 16 20 :=
    (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 16 [2] 20
      (by decide) rfl (by decide)).trans (Pin3Wire.pieces_swapMagic _ _ _ _)
  have hbody_m : ∀ j : Fin 10, a.body .masked j.val = pieces (bytes b.val) r.claims (17 + j.val) 540 := by
    intro j
    have hmem : 17 + j.val ∈ rows := by simp [rows]; omega
    have hshape : shape (17 + j.val) = some ([2], 540) := by
      have := j.isLt; interval_cases h : j.val <;> decide
    have hst_j : stageOf (17 + j.val) = (.masked, j.val) := by
      unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; simp
    have hbb := boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t (17 + j.val)
      [2] 540 hmem hshape (by rw [hst_j]; exact j.isLt)
    rw [hst_j, Pin3Wire.pieces_swapMagic] at hbb; exact hbb
  have halpha_get : (fun j : Fin 10 => absF (r.p.point_alpha.val[j.val]?.getD Quintic.ZERO)) = a.w .masked := by
    funext j; obtain ⟨q, hq, _, vq⟩ := halpha j; rw [hq, Option.getD_some, vq]; rfl
  have hraw_eq : (fun j : Fin 10 => sem (a.body .masked j.val)) =
      (fun j : Fin 10 => sem (pieces (bytes b.val) r.claims (17 + j.val) 540)) := by
    funext j; rw [hbody_m j]
  have htot_eq : (scaledMessages v2Geometry v2ScaledLayout a).total = readF (pieces (bytes b.val) r.claims 16 20) 0 := by
    simp only [scaledMessages, hbody16]
  refine ⟨hValid, halpha, ?_⟩
  change IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
      (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total 10 =
      terminal v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w
        (scaledMessages v2Geometry v2ScaledLayout a).answers
  rw [hraw_eq, htot_eq, ← halpha_get, ← vsum, heq_st, vqa, vmask, vqm, veta, vterm]
  simp only [terminal, Payment.Pin3.completeAir, Payment.Pin3.terminalAt]; rfl

private theorem supertrace_fold_inputs_iff {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes}
    (h : SHA H) (src : Source H pub o b s ks r)
    (ok_t : parseProof t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (coins : SupertraceCoins H b s ks r t log_t success leaves) :
    FoldInputs v2Geometry (packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)) r := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  let a := packet v2Geometry t att
  refine ⟨?_, coins.fold₀, coins.fold₁⟩
  rw [firstClaim_eq_commuted Fwd8.v2Geometry_e_eq a]
  obtain ⟨pre, mid, _, prep, _, _⟩ := src.phases
  have hval := prepared_claim_value h src.wire src.coins.1 src.coins.2.2.2
    (fun j : Fin 29 => (a.w .affineBatch : Coeff G) j) coins.affine prep
  have hb27 : a.body .ood 0 = pieces (bytes b.val) [] 27 2400 := by
    have h1 := (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 27
      [3] 2400 (by decide) rfl (by decide)).trans (Pin3Wire.pieces_swapMagic _ _ _ _)
    change bodies t (script log_t) .ood 0 = pieces (bytes b.val) r.claims 27 2400 at h1
    rw [show a.body .ood 0 = bodies t (script log_t) .ood 0 from rfl, h1]; rfl
  have hb30 : a.body .affineBatch 0 = slice (bytes b.val) 8040 1800 :=
    (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 30 [] 1800
      (by decide) rfl (by decide)).trans (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  have hb31 : a.body .kappa 0 = slice (bytes b.val) 9840 40 :=
    (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 31 [] 40
      (by decide) rfl (by decide)).trans (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  have hkap : a.w .kappa = absF r.p.kappa := coins.kappa
  rw [hb27, hb30, hb31, hkap, hval]

private theorem supertrace_final_message_iff {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes} {pre mid : List Bytes} {v : LastValues}
    (hSlice : SliceContents) (hres64 : Reservation 64#usize) (pay : Payment.Public)
    (src : Source H pub o b s ks r)
    (ok_t : parseProof t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (coins : SupertraceCoins H b s ks r t log_t success leaves)
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (fin : FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (lrun : LastRun H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    let a := packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    CanonG v.f ∧
    a.w .finalBatch = absF v.coin ∧
    lastPoint v2Geometry m a.w = (fun j => algebraMap F G (atCoin v.qs j)) ∧
    (Payment.Pin3.completeAir pay.toStatement v2Geometry).finalEval
      (scaledMessages v2Geometry v2ScaledLayout a).final (lastPoint v2Geometry m a.w) = absG v.f := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  let a := packet v2Geometry t att
  have hbatch : a.w .finalBatch = absF v.coin := coins.finalBatch pre mid order fin v lrun
  have hrounds : lastPoint v2Geometry m a.w = fun j => algebraMap F G (atCoin v.qs j) := by
    funext j
    change v2Geometry.e ((att.w .finalRounds : Fin 6 → F) j) = _
    rw [Fwd8.v2Geometry_e_eq, coins.finalRounds pre mid order fin v lrun j]
  obtain ⟨_, _, _, _, _, _, hprod, _⟩ := lrun
  obtain ⟨buf, digits, sdata, view, table, _, _, _, heq_tab, has_sl, htry, hmap, hf_run, _⟩ := hprod
  obtain ⟨hlen_buf, hbuf_val, _⟩ := equality_tables_refines hres64 v.qs cqs heq_tab
  obtain ⟨s', es', hs'⟩ := hSlice buf
  rw [has_sl, Result.ok.injEq] at es'; subst s'
  have hlen_s : sdata.len = 64#usize := UScalar.eq_of_val_eq (by simpa [Slice.len, hs'] using hlen_buf)
  simp only [core.array.TryFromSharedArraySlice.try_from, hlen_s, ↓reduceDIte, Result.ok.injEq] at htry
  subst view
  simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at hmap
  subst table
  let tab : Array Quintic 64#usize := Array.from sdata.val (by rw [hs', hlen_buf]; rfl)
  have htab_val : ∀ i < 64, ∃ q, tab.val[i]? = some q ∧
      CanonF q ∧ absF q = eqProd (fun k => if h : k < 6 then atCoin v.qs ⟨k, h⟩ else 0) 6 i := by
    intro i hi
    obtain ⟨q, eq_q, cq, rq⟩ := hbuf_val i hi
    refine ⟨q, by simpa [tab, hs'] using eq_q, cq, ?_⟩
    rw [rq]
    apply eqProd_congr
    · intro k hk
      have hlt : k < v.qs.val.length := by rw [v.qs.property]; exact hk
      simp only [hk, ↓reduceDIte, atCoin, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    · intro _ _; rfl
  have hmsg_bytes : bytes r.msg.val = slice (bytes b.val) 10392 2560 := by
    have len := src.wire.1.1; rw [bytes_length] at len
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, emsg, _⟩ := src.rel
    obtain ⟨s0, es0, _, hbytes0⟩ := region b 10392#usize 12952#usize 2560 (by simp) (by simp; omega)
    unfold sectionAt at emsg; rw [emsg, Result.ok.injEq] at es0; subst s0
    simpa [UScalar.ofNatCore_val_eq] using hbytes0
  have hmsg_ok : wordsOK (bytes r.msg.val) 2560 := by
    rw [hmsg_bytes]
    have h2 := checked_window _ _ 60 2560 src.wire.2.2 (by decide)
    simpa [slice, List.drop_take, List.drop_drop, List.take_take] using h2
  obtain ⟨cf, hfeval⟩ := final_message_at_g_refines r.msg hmsg_ok _ (atCoin v.qs) htab_val hf_run
  have hbody34 : a.body .queries 0 = bytes r.msg.val := by
    have hb34 := (boundBody t (script log_t) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok_t 34 [] 2560
      (by decide) rfl (by decide)).trans (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
    change bodies t (script log_t) .queries 0 = slice (bytes b.val) 10392 2560 at hb34
    rw [show a.body .queries 0 = bodies t (script log_t) .queries 0 from rfl, hb34, hmsg_bytes]
  refine ⟨cf, hbatch, hrounds, ?_⟩
  change Cube.evaluate 6 (Payload.decode (a.body .queries 0)) (lastPoint v2Geometry m a.w) = absG v.f
  rw [hbody34, hrounds, hfeval]

private theorem supertrace_folded_weight_iff {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes} {pre mid : List Bytes} {v : LastValues}
    (hres60 : Reservation 60#usize) (hres64 : Reservation 64#usize)
    (hSlice : SliceContents) (hMapF : ArrayMapFactor)
    (pay : Payment.Public) (src : Source H pub o b s ks r)
    (coins : SupertraceCoins H b s ks r t log_t success leaves)
    (hmasked : let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
      ∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
        absF q = (att.w .masked : Fin 10 → F) j)
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (fin : FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (lrun : LastRun H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    let a := packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    CanonG v.a ∧
    Cube.evaluate 6 (folded v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w)
      (lastPoint v2Geometry m a.w) = absG v.a := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hprod : ProductCheck r.p r.msg r.geo r.w v.qs v.coin v.current v.f v.a v.q := by
    obtain ⟨_, _, _, _, _, _, hp, _⟩ := lrun; exact hp
  obtain ⟨buf, digits, sliceData, view, table, weights_w, _, _,
    heq_tab, has_slice, htry, hmap_err, _, hnew, hat, _, _, _, _⟩ := hprod
  obtain ⟨hlen_buf, hbuf_eq, hdig⟩ := equality_tables_refines hres64 v.qs cqs heq_tab
  obtain ⟨sd, esd, vsd⟩ := hSlice buf
  rw [has_slice, Result.ok.injEq] at esd; subst sd
  have htable_val : table.val = buf.val := by
    have hlen_sd : sliceData.len = 64#usize := UScalar.eq_of_val_eq (by simpa [Slice.len, vsd] using hlen_buf)
    simp only [core.array.TryFromSharedArraySlice.try_from, hlen_sd, ↓reduceDIte, Result.ok.injEq] at htry
    subst view
    simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at hmap_err
    subst table; simpa using vsd
  have halpha_c : ∀ i < 10, ∃ q, r.p.point_alpha.val[i]? = some q ∧ CanonF q := fun i hi => by
    obtain ⟨q, hq, cq, _⟩ := hmasked ⟨i, hi⟩; exact ⟨q, hq, cq⟩
  let ood := points v2Geometry m att.w
  let ts : Fin 3 → F := fun k => match k.val with | 0 => ood.1 | 1 => ood.2.1 | _ => ood.2.2
  obtain ⟨w_new, ew_new, _, hwf_new, hpts_new⟩ :=
    point_weights_new_refines hres60 r.p.point_alpha r.p.z ts halpha_c coins.ood_onCircle
  rw [hnew, Result.ok.injEq, core.result.Result.Ok.injEq] at ew_new; subst w_new
  let rVal : ℕ → F := fun i => if hi : i < 6 then (att.w .finalRounds : Fin 6 → F) ⟨i, hi⟩ else 0
  have hr_match : ∀ i < 6, ∃ x, v.qs.val[i]? = some x ∧ CanonF x ∧ absF x = rVal i := by
    intro i hi
    obtain ⟨x, hx, cx⟩ := cqs i hi
    refine ⟨x, hx, cx, ?_⟩
    simp only [rVal, dite_eq_left hi]
    rw [coins.finalRounds pre mid order fin v lrun ⟨i, hi⟩]
    unfold atCoin
    have hlt : i < v.qs.val.length := by rw [v.qs.property]; exact hi
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx; rw [hx]
  have hr_get : ∀ i < 6, (v.qs.val[i]?.map absF).getD 0 = rVal i := by
    intro i hi; obtain ⟨x, hx, _, vx⟩ := hr_match i hi; rw [hx, Option.map_some, Option.getD_some, vx]
  have htab_eq : ∀ u < 64, ∃ q, table.val[u]? = some q ∧ CanonF q ∧ absF q = eqProd rVal 6 u := by
    intro u hu
    obtain ⟨q, hq, cq, vq⟩ := hbuf_eq u hu
    exact ⟨q, by rw [htable_val]; exact hq, cq, by rw [vq]; exact eqProd_congr hr_get (fun _ _ => rfl)⟩
  have hdig_eq : ∀ d < 3, ∃ arr, digits.val[d]? = some arr ∧
      ∀ c < 4, ∃ q, arr.val[c]? = some q ∧ CanonF q ∧ absF q = digitWeight rVal d c := by
    intro d hd
    obtain ⟨arr, harr, hc⟩ := hdig d hd
    refine ⟨arr, harr, fun c hc_lt => ?_⟩
    obtain ⟨q, hq, cq, vq⟩ := hc c hc_lt
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]; unfold digitWeight; dsimp only
    rw [hr_get (2 * d) (by omega), hr_get (2 * d + 1) (by omega)]
  have hpts_x : (fun i : Fin 10 => absF (r.p.point_alpha.val[i.val]?.getD Quintic.ZERO)) = att.w .masked := by
    funext i; obtain ⟨q, hq, _, vq⟩ := hmasked i; rw [hq, Option.getD_some, vq]
  have hpts_new' : ∀ j : Fin 3, ∃ pt, weights_w.points.val[j.val]? = some pt ∧
      ∀ i : Fin 10, ∃ q, pt.val[i.val]? = some q ∧ CanonF q ∧
        absF q = V2.ZK.Concrete.shifted ⟨att.w .masked, 0, 0, 0, 0, 0, 0⟩ j.val i := by
    simpa only [hpts_x] using hpts_new
  obtain ⟨out, eout, cout, vout⟩ :=
    at_table_g_refines hMapF weights_w r.p.alpha r.p.kappa v.qs table digits
      ⟨att.w .masked, 0, 0, 0, 0, 0, 0⟩ ts rVal r.u r.v src.pair
      (src.coins.2.2.1 r.u (by rw [src.pair]; simp))
      (src.coins.2.2.1 r.v (by rw [src.pair]; simp))
      src.coins.1 hr_match htab_eq hdig_eq hwf_new hpts_new'
  rw [hat, Result.ok.injEq] at eout; subst out
  refine ⟨cout, ?_⟩
  show Cube.evaluate 6 (IOP.folded v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m att.w)
    (lastPoint v2Geometry m att.w) = absG v.a
  rw [cube_evaluate_folded_eq Fwd8.v2Geometry_e_eq Fwd8.v2Geometry_circleBasisMatch pay att.w, vout,
    coins.fold₀, coins.fold₁, coins.kappa]
  rfl

private theorem scaled_packet_second_claim_iff {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {stops : Stops} {data : Bytes} {z : Digest} {t : Exchange.Trace}
    {att : Attempt v2Geometry Q}
    (src : Source H pub o b s ks r)
    (ok : parseProof t att.script (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (agree : FoldInputs v2Geometry (packet v2Geometry t att) r) :
    readG r.claims 0 = secondOut v2Geometry m
      (scaledMessages v2Geometry v2ScaledLayout (packet v2Geometry t att)) att.w := by
  have f : bodies t att.script .fold₀ 0 = slice (bytes b.val) 9880 240 :=
    (boundBody _ _ _ _ _ _ _ ok 32 [] 240 (by decide) rfl (by decide)).trans
      (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  have g : bodies t att.script .fold₁ 0 = slice (bytes b.val) 10120 272 :=
    (boundBody _ _ _ _ _ _ _ ok 33 [] 272 (by decide) rfl (by decide)).trans
      (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  rw [src.claims₀, src.folds]
  let a := packet v2Geometry t att
  change _ = (secondPoly v2Geometry a).val.eval (show G from a.w .fold₁)
  have e₀ : a.body .fold₀ 0 = _ := f
  have e₁ : a.body .fold₁ 0 = _ := g
  rw [secondPoly, firstPoly, e₀, e₁, agree.initial, agree.u, agree.v]
  rfl

private theorem scaled_ordered_certificate_iff (a : Packet v2Geometry)
    (ord : Fin 21 → Line₁)
    (u : readG (a.body .finalBatch 0) 0 = secondOut v2Geometry m (scaledMessages v2Geometry v2ScaledLayout a) a.w)
    (v : readG (a.body .finalBatch 0) 1 = orderedQueryClaim v2Geometry m (scaledMessages v2Geometry v2ScaledLayout a) a.w ord) :
    Chain (fun i => ((scaledMessages v2Geometry v2ScaledLayout a).certificate i).val)
      (lastPoint v2Geometry m a.w)
      (orderedLastClaim v2Geometry m (scaledMessages v2Geometry v2ScaledLayout a) a.w ord)
      (IOP.Sequential.running (fun j : Fin 6 => quad (a.body .finalRounds j.val))
        (lastPoint v2Geometry m a.w) (startLast v2Geometry a) 6) := by
  rw [orderedLastClaim, ← u, ← v]
  exact IOP.Sequential.boundaries (n := 5) _ _ _

private theorem scaled_ordered_semantic_iff (a : Packet v2Geometry) :
    Chain (fun i => ((scaledMessages v2Geometry v2ScaledLayout a).semantic i).val)
      (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total
      (IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
        (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total 10) :=
  IOP.Sequential.boundaries (n := 9) _ _ _

private theorem queries_exec_scan_iff {Q : ℕ} {t : Exchange.Trace} {l_t : List (Fin Q)}
    (log_t : Recorded t v2EquivFDec l_t)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome)
    (leaves : Leaves Bytes) :
    Partial.scan 64
      (Partial.unpack (probe v2EquivFDec t (script log_t .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some ((Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves).w .queries : Sample).val := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have g := (Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves).groups
    .queries (by decide) (by decide)
  have hq_id : ((v2PackingDec .queries).symm (att.w .queries) (0 : Fin 1) : Sample) = att.w .queries := by
    have h1 := v2PackingDec_queries ((v2PackingDec .queries).symm (att.w .queries))
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  change Partial.scan 64 (Partial.unpack (probe v2EquivFDec t (script log_t .queries 0).pos .queries (0 : Fin 1))) ∅ =
    some (((v2PackingDec .queries).symm (att.w .queries) (0 : Fin 1) : Sample).val) at g
  rw [hq_id] at g
  exact g

private theorem fillScaled_claim_eq_scaledFill_scaledClaim {Q : ℕ} (t : Exchange.Trace)
    (att : Attempt v2Geometry Q) :
    fillScaled v2Layout (Sequential.claim v2Geometry v2Layout t att).messages att.leaves =
      scaledFill v2ScaledLayout (scaledClaim v2Geometry v2ScaledLayout t att).messages att.leaves :=
  rfl

private theorem orderedQueryClaim_eq_queryClaimOrd {D : Geometry M F G} (T : Messages M F G) (w : Coins D m)
    (ord : Fin 21 ≃ ↥(w .queries : Sample).val) :
    orderedQueryClaim D m T w (fun k => (ord k).val) =
      queryClaimOrd D m T w ord := rfl

private theorem orderedAccept_to_acceptOrd {D : Geometry M F G} {A : Air F G}
    {T : Messages M F G} {w : Coins D m}
    {ord : Fin 21 ≃ ↥(w .queries : Sample).val} {lines : Fin 21 → Line₁}
    (hord : (fun k : Fin 21 => (ord k).val) = lines)
    (hacc : OrderedAccept D A m T w lines) :
    AcceptOrd D A m T w ord := by
  subst hord
  exact ⟨hacc.semantic, hacc.distinct, hacc.first, hacc.second, hacc.check, hacc.final⟩

private theorem transport_ordered_bundle_rev {Q : ℕ} {D : Geometry M F G} {t : Exchange.Trace} {l : List (Fin Q)}
    {e₁ e₂ : Fin orderF ≃ F} (he : e₁ = e₂)
    {p₁ : Packing (v2 e₁) (Game D m)}
    {p₂ : Packing (v2 e₂) (Game D m)}
    (hp : he ▸ p₁ = p₂)
    {log : Recorded t e₂ l}
    {success : ∀ i, (Online.readCoins e₂ D p₂ t log i).isSome}
    {leaves : Leaves Bytes} {pay : Payment.Public} {env : Envelope}
    {x claims : Bytes} {stops : Stops} {lines : Fin 21 → Line₁} {L : ScaledLayout M F G Bytes}
    (hacc : Fwd8.Pin3.orderedScaledOnlineAccepted D e₂ p₂ L t log success leaves pay env x claims stops lines)
    (hmin : StopsMinimal e₂ t (script log) stops)
    (hnodes : let att := Online.attempt e₂ D p₂ t log success leaves
      let ord := scanOrderOrDefault (probe e₂ t (script log .queries 0).pos .queries (0 : Fin 1)) (att.w .queries)
      ∃ c₁ c₂ v, NodesOrd D t att ord x c₁ c₂ v)
    (hord_eq : let att := Online.attempt e₂ D p₂ t log success leaves
      let ord := scanOrderOrDefault (probe e₂ t (script log .queries 0).pos .queries (0 : Fin 1)) (att.w .queries)
      ∀ k : Fin 21, (ord k).val = lines k) :
    ∃ (log' : Recorded t e₁ l)
      (success' : ∀ i, (Online.readCoins e₁ D p₁ t log' i).isSome),
      let att' := Online.attempt e₁ D p₁ t log' success' leaves
      let ord' := scanOrderOrDefault (probe e₁ t (script log' .queries 0).pos .queries (0 : Fin 1)) (att'.w .queries)
      Fwd8.Pin3.orderedScaledOnlineAccepted D e₁ p₁ L t log' success' leaves pay env x claims stops lines ∧
      StopsMinimal e₁ t (script log') stops ∧
      (∃ c₁ c₂ v, NodesOrd D t att' ord' x c₁ c₂ v) ∧
      (∀ k : Fin 21, (ord' k).val = lines k) := by
  subst he
  subst hp
  exact ⟨log, success, hacc, hmin, hnodes, hord_eq⟩

private theorem wireAcceptance_of_ordered_bundle {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    {log : Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry pack₀ t log i).isSome}
    {leaves : Leaves Bytes} {pay : Payment.Public} {env : Envelope}
    {x claims : Bytes} {stops : Stops} {lines : Fin 21 → Line₁}
    (hacc : Fwd8.Pin3.orderedScaledOnlineAccepted v2Geometry bF pack₀ v2ScaledLayout t log success leaves pay env x claims stops lines)
    (hmin : StopsMinimal bF t (script log) stops)
    (hnodes : let att := Online.attempt bF v2Geometry pack₀ t log success leaves
      let ord := OnlineV2.ordOf t log (att.w .queries)
      ∃ c₁ c₂ v, NodesOrd v2Geometry t att ord x c₁ c₂ v)
    (hord_eq : let att := Online.attempt bF v2Geometry pack₀ t log success leaves
      let ord := OnlineV2.ordOf t log (att.w .queries)
      ∀ k : Fin 21, (ord k).val = lines k) :
    WireAcceptance log success leaves pay env x claims stops := by
  let att := Online.attempt bF v2Geometry pack₀ t log success leaves
  let ord := OnlineV2.ordOf t log (att.w .queries)
  have hlines_fn : (fun k : Fin 21 => (ord k).val) = lines := funext hord_eq
  obtain ⟨hparse, _, hnodes_ex, hcl0, hcl1, hordAcc⟩ := hacc
  have hmsg := fillScaled_claim_eq_scaledFill_scaledClaim t att
  refine ⟨⟨hparse, hnodes_ex, ?_, ?_, ?_⟩, hmin, hnodes⟩
  · change readG claims 0 = secondOut v2Geometry m
      (fillScaled v2Layout (Sequential.claim v2Geometry v2Layout t att).messages att.leaves) att.w
    rw [hmsg]; exact hcl0
  · change readG claims 1 = queryClaimOrd v2Geometry m
      (fillScaled v2Layout (Sequential.claim v2Geometry v2Layout t att).messages att.leaves) att.w ord
    rw [hmsg, ← orderedQueryClaim_eq_queryClaimOrd, hlines_fn]; exact hcl1
  · change AcceptOrd v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m
      (fillScaled v2Layout (Sequential.claim v2Geometry v2Layout t att).messages att.leaves) att.w ord
    rw [hmsg]
    exact orderedAccept_to_acceptOrd hlines_fn hordAcc

private theorem forward_exports_ordered_bundle {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    (hStd : StdBoundary)
    {t : Exchange.Trace}
    (hClean : CleanTrace Q t)
    (hsub : TraceContains t (value ∘ H) (Requests pub o b s H))
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    StatementValid pub ∧
    InputBytesMatch pub o (publicBytes pay env) ∧
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
      ∃ (l : List (Fin Q)) (log : Run.Recorded (Pin3Wire.mapTrace t) v2EquivFDec l)
        (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec (Pin3Wire.mapTrace t) log i).isSome)
        (leaves : Leaves Bytes) (stops : Stops),
        let t' := Pin3Wire.mapTrace t
        let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t' log success leaves
        let ord := scanOrderOrDefault (probe v2EquivFDec t' (script log .queries 0).pos .queries (0 : Fin 1)) (att.w .queries)
        Fwd8.Pin3.orderedScaledOnlineAccepted v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout
          t' log success leaves pay env (Pin3Wire.swapMagic (bytes b.val)) r.claims stops r.lines ∧
        StopsMinimal v2EquivFDec t' (script log) stops ∧
        (∃ c₁ c₂ wv, NodesOrd v2Geometry t' att ord (Pin3Wire.swapMagic (bytes b.val)) c₁ c₂ wv) ∧
        (∀ k : Fin 21, (ord k).val = r.lines k) := by
  obtain ⟨ps, r, ev, eq, src, l₀, log₀, stops, z, rd, ab,
    st34, final_msg, t5, l34, hlen_fm, r34, hlen34, hab34₀, hsub34⟩ :=
    source_log_with_queries_iff h inputs ok
  have eq' : ps.map keyBytes = Requests pub o b s H := eq
  rw [← eq'] at hsub
  let ks := ps.map keyBytes
  let t' := Pin3Wire.mapTrace t
  have hsub' : TraceContains t' (value ∘ pin3H H) (pin3Ks ks) := traceContains_mapTrace hsub
  have hlen_t : t'.length = Q := hClean.ordered.1
  have hc : TraceConsistent t' := hClean.consistent_mapTrace
  have ord : OrderedStates t' Q := hClean.ordered
  have uniq : Uncontested v2EquivFDec t' Q := by
    rw [← basisF_eq_v2EquivFDec]; exact hClean.uncontested
  have hLeaf : LeafInjective t' := hClean.leafInjective
  obtain ⟨l_t, log_t, _, hparse_t, hvalid_t, hscan_t, hsame⟩ :=
    supertrace_lift_reader hlen_t hc hsub' rd
  have hab_eq : ∀ row ∈ rows,
      absorbed t' (script log_t) row = absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log₀) row :=
    fun row hrow => (hsame (stageOf row) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))).2
  have success := reservations_read ord uniq hparse_t hvalid_t v2Geometry v2PackingDec
  obtain ⟨leaves, consistent, perm, c₁, c₂, wv, halign, hnodes_perm⟩ :=
    supertrace_leaves_and_nodes_aligned h src ord uniq hLeaf hsub' hparse_t hscan_t success
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t' log_t success leaves
  let a := packet v2Geometry t' att
  have coins := supertrace_coins ord uniq hc hsub' rd.parsed hparse_t hvalid_t hab_eq ab success leaves
  have hab34_t : absorbed t' (script log_t) 34 = value (H (absorbKey st34 34#u8 final_msg)) :=
    (hab_eq 34 (by decide)).trans hab34₀
  have hcalls34 : ∀ k ∈ l34, (k, value (H k)) ∈ t' := by
    intro k hk
    obtain ⟨hmem_ks, hfix⟩ := hsub34 k hk
    have hmem_t : (k, value (H k)) ∈ t := hsub k hmem_ks
    have hmap := List.mem_map_of_mem (f := fun p : Bytes × Digest => (Pin3Wire.swapHeader p.1, p.2)) hmem_t
    rwa [hfix] at hmap
  -- Export 1: `StopsMinimal`
  have hStopsMin : StopsMinimal v2EquivFDec t' (script log_t) stops :=
    forward_exports_stopsMinimal h hc hvalid_t st34 final_msg hlen_fm r.p.queries t5 l34
      r34 hlen34 hab34_t hcalls34
  -- Export 2: exact scan-order query tuple & `NodesOrd`
  have htrace_scan : traceScanTuple v2EquivFDec t' (script log_t .queries 0).pos = some r.lines :=
    traceScanTuple_eq_lines h src.sample.1 ord uniq hc hparse_t st34 final_msg hlen_fm t5 l34 r34
      hlen34 hab34_t (fun k hk =>
        List.mem_map.mpr ⟨(k, value (H k)), hsub k (hsub34 k hk).1, rfl⟩)
  have hq_exec := queries_exec_scan_iff log_t success leaves
  have hOrd_eq : ∀ k : Fin 21,
      (scanOrderOrDefault (probe v2EquivFDec t' (script log_t .queries 0).pos .queries (0 : Fin 1))
        (att.w .queries) k).val = r.lines k :=
    scanOrderOrDefault_eq_of_traceScanTuple hq_exec htrace_scan
  have hNodesOrd : NodesOrd v2Geometry t' att
      (scanOrderOrDefault (probe v2EquivFDec t' (script log_t .queries 0).pos .queries (0 : Fin 1))
        (att.w .queries)) (Pin3Wire.swapMagic (bytes b.val)) c₁ c₂ wv :=
    forward_exports_nodesOrd hnodes_perm halign hq_exec htrace_scan
  -- Export 3 & 4: `StatementValid`, `InputBytesMatch`, and semantic running endpoint
  obtain ⟨hValid, hmasked, hpay⟩ :=
    supertrace_semantic_running_iff (success := success) (leaves := leaves) h inputs pay hStmt
      hStd.sliceAsChunks src ord uniq hc hsub' rd.parsed hparse_t hab_eq
  have hInputBytes : InputBytesMatch pub o (publicBytes pay env) :=
    (inputBytesMatch_iff_publicMatch_of_valid hValid o (publicBytes pay env)).mpr inputs
  -- Fold inputs and claim 0 (`secondOut`)
  have hfoldIn := supertrace_fold_inputs_iff h src hparse_t coins
  have hclaim0 : readG r.claims 0 = secondOut v2Geometry m (scaledMessages v2Geometry v2ScaledLayout a) att.w :=
    scaled_packet_second_claim_iff src hparse_t hfoldIn
  -- Scaled scan-ordered line endpoint and claim 1 (`orderedQueryClaim`)
  obtain ⟨hline, hclaim1⟩ := scaled_ordered_line_endpoint src
    (scaledMessages v2Geometry v2ScaledLayout a) leaves att.w consistent
    coins.affine coins.fold₀ coins.fold₁ coins.residual
  -- Canonical final evidence
  obtain ⟨run, _, logRuns⟩ := (verifier_execution H h pub o b s _ _).mp ⟨ps, ev, rfl⟩
  have len := src.wire.1.1; rw [bytes_length] at len
  obtain ⟨p', g', msg', claim', rhs', geo', cert', w', root', rel', prep', fin', trees', order'⟩ :=
    verifier_segments H h pub o b s _
      ⟨(Observed.back_verify_unobserved_with_slices _ _ _ _).trans run, logRuns⟩
  obtain ⟨pre, mid, order, prep, fin, _⟩ := src.phases
  have hprep_same := prep.same ⟨prep', rfl⟩
  have hp_eq : r.p = p' := core.result.Result.Ok.inj (Prod.mk.inj hprep_same.1).1
  have hg_eq : r.g = g' := (Prod.mk.inj hprep_same.1).2
  have hpre_eq : pre = _ := hprep_same.2
  have hrel_eq : r.msg = msg' ∧ r.claim = claim' ∧ r.rhs = rhs' ∧ r.geo = geo' ∧
      r.cert = cert' ∧ r.w = w' := by
    subst hp_eq hg_eq
    obtain ⟨h1, o1, pr1, j1, l1, r01, d01, f1, r11, d11, fl1, ar1,
      eh1, eg1, ew1, eo1, epr1, ej1, el1, er01, ed01, ef1, er11, ed11, ec1, em1, ece1, _⟩ := src.rel
    obtain ⟨h2, o2, pr2, j2, l2, r02, d02, f2, r12, d12, fl2, ar2,
      eh2, eg2, ew2, eo2, epr2, ej2, el2, er02, ed02, ef2, er12, ed12, ec2, em2, ece2, _⟩ := rel'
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
    exact ⟨rfl, rfl, el2.2.2, rfl, rfl, rfl⟩
  obtain ⟨hmsg, hclaim, hrhs, hgeo, hcert, hw⟩ := hrel_eq
  have hcert_len : r.cert.val.length = 480 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ec, _⟩ := src.rel
    obtain ⟨d, ed, dl, _⟩ := region b 64472#usize 64952#usize 480 (by decide) (by simp; omega)
    unfold sectionAt at ec; rw [ec, Result.ok.injEq] at ed; exact ed ▸ dl
  have hmid_eq : mid = callsOf (Observed.final_sumcheck_checks_f5 p' msg' claim' rhs' geo' cert' s w') H := by
    have hroot_eq : r.root = root' := by
      subst hp_eq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, fl1, ar1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, efl1, ear1, er1⟩ := src.rel
      obtain ⟨_, _, _, _, _, _, _, _, _, _, fl2, ar2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, efl2, ear2, er2⟩ := rel'
      rw [efl1, Result.ok.injEq] at efl2; subst efl2
      rw [ear1, Result.ok.injEq] at ear2; subst ear2
      rw [er1, Result.ok.injEq] at er2; exact er2
    rw [← hp_eq, ← hroot_eq, ← hpre_eq] at order'
    simpa [hp_eq, List.append_assoc] using order.symm.trans order'
  have finalC : FinalEvidenceCanon H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid := by
    rw [hp_eq, hmsg, hclaim, hrhs, hgeo, hcert, hw, hmid_eq]
    exact final_evidence_canon H h p' msg' claim' rhs' geo' cert' s w' _ ⟨fin', rfl⟩
      (hclaim ▸ src.canonical.2.1) (hrhs ▸ src.canonical.2.2) (hcert ▸ hcert_len)
  have hprod := scaled_ordered_product_endpoint (att := att) src hparse_t finalC fun v' lrun cqs => by
    obtain ⟨cf, hbatch, hrounds, hmsgEval⟩ :=
      supertrace_final_message_iff hStd.sliceContents hRes.1 pay src hparse_t coins order fin lrun cqs
    obtain ⟨cq, hqEval⟩ :=
      scaled_ordered_query_weight hRes.1 hStd.arrayMapWiden pay src a.w coins.residual
        (coins.finalRounds pre mid order fin v' lrun) lrun cqs
    obtain ⟨ca, hfoldEval⟩ :=
      supertrace_folded_weight_iff hRes.2 hRes.1 hStd.sliceContents hStd.arrayMapFactor pay src
        coins hmasked order fin lrun cqs
    have hwtEval : (Payment.Pin3.completeAir pay.toStatement v2Geometry).finalEval
        (orderedLastWeight v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m a.w r.lines)
        (lastPoint v2Geometry m a.w) =
        absG v'.a + algebraMap F G (absF v'.q * absF v'.coin) := by
      rw [orderedLastWeight_eval_split, hfoldEval, hqEval, hbatch, Fwd8.v2Geometry_e_eq, map_mul, mul_comm]
    exact ⟨⟨cf, ca, cq⟩, hbatch, hrounds, hmsgEval, hwtEval⟩
  have hsame_cl : a.body .finalBatch 0 = r.claims := claimBytes _ _ _ _ _ _ _ hparse_t
  have hcert_eq := scaled_ordered_certificate_iff a r.lines
    (by rw [hsame_cl]; exact hclaim0) (by rw [hsame_cl]; exact hclaim1)
  have hacc_fwd8 : Fwd8.Pin3.orderedScaledOnlineAccepted v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout
      t' log_t success leaves pay env (Pin3Wire.swapMagic (bytes b.val)) r.claims stops r.lines := by
    refine ⟨by rw [hparse_t]; simp, htrace_scan, ⟨perm, c₁, c₂, wv, hnodes_perm⟩, hclaim0, hclaim1, ?_⟩
    change OrderedAccept v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) m
      (scaledMessages v2Geometry v2ScaledLayout a) a.w r.lines
    refine ⟨?_, coins.outside, fourth four_ne _ _, fourth four_ne _ _, hline, ?_⟩
    · rw [← hpay]; exact scaled_ordered_semantic_iff a
    · rw [← hprod]; exact hcert_eq
  have ev_explicit : Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) := by
    rwa [Explicit.exact_verify_unobserved_with_slices]
  have lg_explicit : LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) :=
    (executes_iff_logsWith h).mp ev_explicit
  exact ⟨hValid, hInputBytes, ps, r, ev_explicit, lg_explicit, eq, src,
    l_t, log_t, success, leaves, stops, hacc_fwd8, hStopsMin, ⟨c₁, c₂, wv, hNodesOrd⟩, hOrd_eq⟩

/-- Top-level forward export theorem: for ANY clean trace `CleanTrace Q t` containing the
verifier's calls `Requests pub o b s H`, acceptance of `verify_unobserved_with_slices sha pub o b s`
exports `StatementValid pub`, `InputBytesMatch pub o (publicBytes pay env)`, `Executes` & `LogsWith`,
and the complete `Rev.WireAcceptance` witness (including `OnlineV2.accepted`, `StopsMinimal`, and
`NodesOrd`) on `Pin3Wire.mapTrace t` and `Pin3Wire.swapMagic (bytes b.val)`. -/
theorem forward_exports_wireAcceptance {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    (hStd : StdBoundary)
    {t : Exchange.Trace}
    (hClean : CleanTrace Q t)
    (hsub : TraceContains t (value ∘ H) (Requests pub o b s H))
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    StatementValid pub ∧
    InputBytesMatch pub o (publicBytes pay env) ∧
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
      ∃ (l : List (Fin Q)) (log : Run.Recorded (Pin3Wire.mapTrace t) bF l)
        (success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log i).isSome)
        (leaves : Leaves Bytes) (stops : Stops),
        WireAcceptance log success leaves pay env (Pin3Wire.swapMagic (bytes b.val)) r.claims stops := by
  obtain ⟨hValid, hInputBytes, ps, r, ev_explicit, lg_explicit, eq, src,
    l_t, log_t, success, leaves, stops, hacc_fwd8, hStopsMin, hNodesOrd, hOrd_eq⟩ :=
    forward_exports_ordered_bundle h pay env inputs hStmt hRes hStd hClean hsub ok
  obtain ⟨log_b, success_b, hacc_b, hmin_b, hnodes_b, hord_b⟩ :=
    transport_ordered_bundle_rev basisF_eq_v2EquivFDec v2Packing_cast_eq_v2PackingDec
      hacc_fwd8 hStopsMin hNodesOrd hOrd_eq
  exact ⟨hValid, hInputBytes, ps, r, ev_explicit, lg_explicit, eq, src,
    l_t, log_b, success_b, leaves, stops,
    wireAcceptance_of_ordered_bundle hacc_b hmin_b hnodes_b hord_b⟩

/-- Specialization of `forward_exports_wireAcceptance` under the 9-definition `library4.py`
`FunsExternal.lean` instantiation, using `VerifierAllocations` (120/64/60). -/
theorem forward_exports_wireAcceptance_library4 {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    {t : Exchange.Trace}
    (hClean : CleanTrace Q t)
    (hsub : TraceContains t (value ∘ H) (Requests pub o b s H))
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    StatementValid pub ∧
    InputBytesMatch pub o (publicBytes pay env) ∧
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
      ∃ (l : List (Fin Q)) (log : Run.Recorded (Pin3Wire.mapTrace t) bF l)
        (success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace t) log i).isSome)
        (leaves : Leaves Bytes) (stops : Stops),
        WireAcceptance log success leaves pay env (Pin3Wire.swapMagic (bytes b.val)) r.claims stops :=
  forward_exports_wireAcceptance h pay env inputs hStmt ⟨alloc.equality, alloc.weights⟩
    stdBoundary_library4 hClean hsub ok

#print axioms forward_exports_statementValid
#print axioms forward_exports_inputBytesMatch
#print axioms forward_exports_stopsMinimal
#print axioms forward_exports_nodesOrd
#print axioms forward_exports_wireAcceptance
#print axioms forward_exports_wireAcceptance_library4

end V2.Refine.Iff
end
