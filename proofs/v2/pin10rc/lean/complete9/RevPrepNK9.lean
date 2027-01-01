import complete9.RevSemanticNK9
import rev.RevPrep

/-!
# V2-PIN-8 Reverse Refinement: Stage 1b (`PreparedF5W24.from_proof_with_slices`)

Ports Stage 1b (`RevPrep.lean`) onto `AspisV2Pin8` (`a99cc563`), `Pin8Wire.pin8H`,
and `Payment.NKCopy.completeAirNK`, returning the exact `PreparedRevSpec` consumed by
`RevRelations.relations_rev_v2` and Stage 3 (`RevFinalNK9`).
-/

namespace V2.Complete9.RevNK
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open V2.NKRefine.VerifierLeaf V2.NKRefine.VerifierBlocks V2.NKRefine.Pin8Wire
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF

private theorem result_bind_ok_inv_rp {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (hxy : (x >>= f) = Result.ok y) : ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases hx : x with
  | vis _ _ => rw [hx, Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
  | div => rw [hx, Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
  | ret a => rw [hx, Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩

theorem wordsCanon_of_parent_range_nk {proof s0 sub : Slice Std.U8} {i0 i1 a b : Usize}
    (hs0 : V2.NKRefine.FoldpinVerifyCanon.WordsCanon s0)
    (h0 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
      { start := i0, «end» := i1 } = Result.ok s0)
    (hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
      { start := a, «end» := b } = Result.ok sub)
    (hle1 : i0.val ≤ a.val) (hle2 : b.val ≤ i1.val) (hmod : (a.val - i0.val) % 4 = 0) :
    V2.NKRefine.FoldpinVerifyCanon.WordsCanon sub := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.subslice] at h0 hsub
  split_ifs at h0 with hc0
  · simp only [Result.ok.injEq] at h0
    have hs0v : s0.val = (proof.val.drop i0.val).take (i1.val - i0.val) := by
      rw [← h0, Slice.from_val]; simp [List.slice]
    have hc0' : i0.val ≤ i1.val ∧ i1.val ≤ proof.val.length := by simpa [Slice.len] using hc0
    split_ifs at hsub with hcs
    · simp only [Result.ok.injEq] at hsub
      have hsubv : sub.val = (proof.val.drop a.val).take (b.val - a.val) := by
        rw [← hsub, Slice.from_val]; simp [List.slice]
      have hcs' : a.val ≤ b.val ∧ b.val ≤ proof.val.length := by simpa [Slice.len] using hcs
      have hsub_len : sub.val.length = b.val - a.val := by
        rw [hsubv, List.length_take, List.length_drop]; omega
      have hs0_len : s0.val.length = i1.val - i0.val := by
        rw [hs0v, List.length_take, List.length_drop]; omega
      intro j hj b0 b1 b2 b3 hb0 hb1 hb2 hb3
      let k := (a.val - i0.val) / 4 + j
      have h4k : 4 * k = (a.val - i0.val) + 4 * j := by omega
      have hget : ∀ r < 4, s0.val[4 * k + r]? = sub.val[4 * j + r]? := by
        intro r hr
        have hlt_sub : 4 * j + r < b.val - a.val := by omega
        have hlt_s0 : 4 * k + r < i1.val - i0.val := by omega
        rw [hs0v, hsubv, List.getElem?_take_of_lt hlt_s0, List.getElem?_take_of_lt hlt_sub,
          List.getElem?_drop, List.getElem?_drop]
        congr 1; omega
      exact hs0 k (by omega) b0 b1 b2 b3
        ((hget 0 (by omega)).trans hb0) ((hget 1 (by omega)).trans hb1)
        ((hget 2 (by omega)).trans hb2) ((hget 3 (by omega)).trans hb3)
    · exact absurd hsub (Ne.symm Aeneas.Std.ok_not_vis)
  · exact absurd h0 (Ne.symm Aeneas.Std.ok_not_vis)

theorem wordsCanon_of_bytes_eq_nk {s1 s2 : Slice Std.U8}
    (h1 : V2.NKRefine.FoldpinVerifyCanon.WordsCanon s1)
    (heq : bytes s1.val = bytes s2.val) :
    V2.NKRefine.FoldpinVerifyCanon.WordsCanon s2 := by
  have hv : s1.val = s2.val := by
    have hinj : Function.Injective (fun x : Std.U8 => UInt8.ofNat x.val) := by
      intro x y hxy
      apply UScalar.val_eq_imp
      have h1 := congrArg UInt8.toNat hxy
      simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt x.hBounds, Nat.mod_eq_of_lt y.hBounds] using h1
    exact List.map_injective_iff.mpr hinj heq
  intro j hj b0 b1 b2 b3 hb0 hb1 hb2 hb3
  rw [← hv] at hj hb0 hb1 hb2 hb3
  exact h1 j hj b0 b1 b2 b3 hb0 hb1 hb2 hb3

theorem canonical_scan_f5_words_ex_nk (proof : Slice Std.U8)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 proof =
      Result.ok (core.result.Result.Ok ())) :
    (∃ i0 i1 s0,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OOD = Result.ok i0 ∧
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT = Result.ok i1 ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i0, «end» := i1 } = Result.ok s0 ∧
      V2.NKRefine.FoldpinVerifyCanon.WordsCanon s0) ∧
    (∃ i2 i3 s1,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND1 = Result.ok i2 ∧
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS = Result.ok i3 ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i2, «end» := i3 } = Result.ok s1 ∧
      V2.NKRefine.FoldpinVerifyCanon.WordsCanon s1) := by
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 at hscan
  rcases result_bind_ok_inv_rp hscan with ⟨i0, hi0, hscan⟩
  rcases result_bind_ok_inv_rp hscan with ⟨i1, hi1, hscan⟩
  rcases result_bind_ok_inv_rp hscan with ⟨s0, hs0, hscan⟩
  rcases result_bind_ok_inv_rp hscan with ⟨b0, hb0, hscan⟩
  split_ifs at hscan with hb0t
  · subst hb0t
    rcases result_bind_ok_inv_rp hscan with ⟨i2, hi2, hscan⟩
    rcases result_bind_ok_inv_rp hscan with ⟨i3, hi3, hscan⟩
    rcases result_bind_ok_inv_rp hscan with ⟨s1, hs1, hscan⟩
    rcases result_bind_ok_inv_rp hscan with ⟨b1, hb1, hscan⟩
    split_ifs at hscan with hb1t
    · subst hb1t
      exact ⟨⟨i0, i1, s0, hi0, hi1, hs0, V2.NKRefine.FoldpinVerifyCanon.scan_words_canonical_ok s0 hb0⟩,
        ⟨i2, i3, s1, hi2, hi3, hs1, V2.NKRefine.FoldpinVerifyCanon.scan_words_canonical_ok s1 hb1⟩⟩
    · simp at hscan
  · simp at hscan

private theorem row27_from_sem_prefix_nk {x : Bytes} {semSlice : Slice U8}
    (len : semSlice.val.length = 8024) (wire : bytes semSlice.val = slice x 16 8024) :
    ∃ r27 : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        semSlice { start := 5619#usize } = Result.ok r27 ∧
      r27.val.length = 2405 ∧
      bytes r27.val = rowRecord x 27#u8 := by
  have hidx : ∃ r27 : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        semSlice { start := 5619#usize } = Result.ok r27 ∧
      r27.val = semSlice.val.drop 5619 := by
    simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      Slice.length, len]
  obtain ⟨r27, er27, hr27⟩ := hidx
  refine ⟨r27, er27, by rw [hr27, List.length_drop, len], ?_⟩
  have hbytes : Refine.bytes r27.val = (Refine.bytes semSlice.val).drop 5619 := by
    simp [Refine.bytes, hr27, List.map_drop]
  rw [hbytes, wire, slice_drop_eq]
  rfl

private theorem ood_attempt_from_stops_nk {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {b : Script Q} {stops : Stops}
    (hValid : StopsValid bF t b stops) {d27 : Block}
    (hab27 : absorbed t b 27 = value d27) (k : Fin 3) (ku : U8) (hku : ku.val = k.val) :
    (∀ n < (stops.outside k).val, parameter H d27 ku n ∈ m) ∧
    parameter H d27 ku (stops.outside k).val ∉ m := by
  have hkey (j : Fin 16) :
      octets (value d27) ++ [1, k.val.toUInt8, j.val.toUInt8] = attemptKey d27 ku j.val := by
    unfold attemptKey byte; rw [hku]
  have hAt (j : Fin 16) (hle : j ≤ stops.outside k) :
      parameter H d27 ku j.val ∈ m ↔ j < stops.outside k := by
    obtain ⟨v, hv, hiff⟩ := hValid.retry k j hle
    rw [hab27, retryWord, hkey j] at hv
    have hv_eq : v = value (H (attemptKey d27 ku j.val)) := ht.lookup hv
    rw [hv_eq, reduce_basis] at hiff
    exact hiff
  refine ⟨fun n hn => ?_, ?_⟩
  · have hlt : n < 16 := lt_trans hn (stops.outside k).isLt
    exact (hAt ⟨n, hlt⟩ (le_of_lt hn)).mpr hn
  · exact mt (hAt (stops.outside k) le_rfl).mp (lt_irrefl _)

private theorem ood_coord_traceSound_nk {Q : ℕ} {D : Geometry M F G} {H : Bytes → Block}
    {t : Exchange.Trace} (ht : TraceSound H t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes}
    {x claims data : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) x claims stops data = some z)
    (hValid : StopsValid bF t (script log) stops)
    {d27 : Block} (hab27 : absorbed t (script log) 27 = value d27)
    (k : Fin 3) (ku : U8) (hku : ku.val = k.val) :
    let r := Online.attempt bF D (v2Packing D) t log success leaves
    ((v2Packing D .ood).symm (r.w .ood) k).val = parameter H d27 ku (stops.outside k).val := by
  intro r
  have exec := Online.execution bF D (v2Packing D) t log success leaves
  have hk := exec.groups .ood (by decide) (by decide) k
  have hpr (j : Fin 16) (hle : j ≤ stops.outside k) :
      probe bF t (script log .ood 0).pos .ood k j = retryWord t (value d27) k j := by
    rw [← hab27]; exact retry_slots hOrd hUniq ok k j hle
  obtain ⟨y, hy, _, hres⟩ := retry_result (e := bF)
    (probe bF t (script log .ood 0).pos .ood k) (stops.outside k)
    (fun j hle => by rw [hpr j hle, ← hab27]; exact hValid.retry k j hle)
  have heq := Option.some.inj (hk.symm.trans hres)
  have hkey : octets (value d27) ++ [1, k.val.toUInt8, (stops.outside k).val.toUInt8] =
      attemptKey d27 ku (stops.outside k).val := by
    unfold attemptKey byte; rw [hku]
  rw [hpr (stops.outside k) le_rfl, retryWord, hkey] at hy
  have hy_eq : y = value (H (attemptKey d27 ku (stops.outside k).val)) := ht.lookup hy
  have hval := congrArg Subtype.val heq
  change ((v2Packing D .ood).symm (r.w .ood) k).val = RO.reduce bF y at hval
  rw [hval, hy_eq, reduce_basis]
  rfl

private theorem first_eq_stop_nk {H : Bytes → Block} {d : Block} {ku c : U8} {pt : QuinticCirclePoint}
    {s : Fin 16} (hf : First H d ku 0 c pt)
    (hmiss : ∀ n < s.val, parameter H d ku n ∈ m) (hgood : parameter H d ku s.val ∉ m) :
    c.val = s.val := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hf.2.2.2.1 (hmiss c.val hlt)
  · exact hgood (hf.2.2.1 s.val (Nat.zero_le _) hgt)

private theorem pin8H_stateKey (H : Bytes → Block) (d : Block) (a b c : U8) :
    pin8H H (stateKey d a b c) = H (stateKey d a b c) := by
  have hlen : (stateKey d a b c).length = 36 := by simp [stateKey, octets]
  exact pin8H_of_len_ne H (by omega)

private theorem pin8H_seedKey (H : Bytes → Block) (st : Block) :
    pin8H H (seedKey st) = H (seedKey st) := by
  have hr : reseed.length ≠ 2111 := by decide
  have hlen : (seedKey st).length = reseed.length + 32 := by simp [seedKey, octets]
  exact pin8H_of_len_ne H (by omega)

private theorem pin8H_afterBlocks (H : Bytes → Block) (n : ℕ) (d : Block) :
    afterBlocks (pin8H H) n d = afterBlocks H n d := by
  induction n generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [afterBlocks, pin8H_suffix]
    exact ih _

private theorem pin8H_probeBlock (H : Bytes → Block) (p : ℕ) (d : Block) (j : ℕ) :
    probeBlock (pin8H H) p d j = probeBlock H p d j := by
  unfold probeBlock
  split_ifs
  · rw [pin8H_afterBlocks, pin8H_suffix]
  · rfl

private theorem pin8H_absorbKey (H : Bytes → Block) (st : State) (r : U8) (v : Slice U8)
    (h1 : 38 + v.val.length ≠ 2143) :
    pin8H H (absorbKey st r v) = H (absorbKey st r v) := by
  have hlen : (absorbKey st r v).length = 38 + v.val.length := by
    simp [absorbKey, Refine.frame, octets, Refine.bytes, le32]; omega
  exact pin8H_of_len_ne H (by omega)

theorem sample_ood_f_simul_nk_rev {Q : ℕ} {D : Geometry M F G} {H : Bytes → Block} (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin8H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes}
    {x claims data : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) x claims stops data = some z)
    (hValid : StopsValid bF t (script log) stops)
    (hDist : let r := Online.attempt bF D (v2Packing D) t log success leaves
             let pts := points D m r.w
             pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2)
    (st27_blk : Block) (r27 : Slice U8) (s : SolanaDigest)
    (hr27 : bytes r27.val = rowRecord x 27#u8)
    (hab27 : absorbed t (script log) 27 = value (H (rowKey st27_blk x 27#u8)))
    (st30 : RO.Digest)
    (hstep27 : step t (script log) x claims stops (value st27_blk) 27 = some st30) :
    let r := Online.attempt bF D (v2Packing D) t log success leaves
    ∃ u v w seed,
      sample_ood_f_simul sha st27_blk r27 s = Result.ok (some (triple u v w, seed)) ∧
      value (H (seedKey seed)) = st30 ∧
      onCircle ((v2Packing D .ood).symm (r.w .ood) (0 : Fin 3)).val u ∧
      onCircle ((v2Packing D .ood).symm (r.w .ood) (1 : Fin 3)).val v ∧
      onCircle ((v2Packing D .ood).symm (r.w .ood) (2 : Fin 3)).val w := by
  intro r
  have hrow27_eq : row27 st27_blk r27 = rowKey st27_blk x 27#u8 := by
    unfold row27 rowKey rowFrame
    rw [hr27, List.append_assoc]
    rfl
  set d27 := H (row27 st27_blk r27)
  have hab27' : absorbed t (script log) 27 = value d27 := by
    rw [hab27, ← hrow27_eq]
  obtain ⟨hmiss0, hgood0⟩ := ood_attempt_from_stops_nk ht hValid hab27' 0 0#u8 rfl
  obtain ⟨hmiss1, hgood1⟩ := ood_attempt_from_stops_nk ht hValid hab27' 1 1#u8 rfl
  obtain ⟨hmiss2, hgood2⟩ := ood_attempt_from_stops_nk ht hValid hab27' 2 2#u8 rfl
  simp only [pin8H_parameter] at hmiss0 hgood0 hmiss1 hgood1 hmiss2 hgood2
  have hc0 := ood_coord_traceSound_nk (D := D) (success := success) (leaves := leaves) ht hOrd hUniq ok hValid hab27' 0 0#u8 rfl
  have hc1 := ood_coord_traceSound_nk (D := D) (success := success) (leaves := leaves) ht hOrd hUniq ok hValid hab27' 1 1#u8 rfl
  have hc2 := ood_coord_traceSound_nk (D := D) (success := success) (leaves := leaves) ht hOrd hUniq ok hValid hab27' 2 2#u8 rfl
  simp only [pin8H_parameter] at hc0 hc1 hc2
  have hpts_eq : points D m r.w =
      (((v2Packing D .ood).symm (r.w .ood) (0 : Fin 3)).val,
       ((v2Packing D .ood).symm (r.w .ood) (1 : Fin 3)).val,
       ((v2Packing D .ood).symm (r.w .ood) (2 : Fin 3)).val) := by
    unfold points; rcases r.w .ood with ⟨p1, p2, p3⟩; rfl
  have hsim := V2.Refine.simultaneous H h option_laws s st27_blk r27
  dsimp only at hsim
  rcases hsim with ⟨hM0, _⟩ | ⟨u, ca, hF0, hsim1⟩
  · exact (hgood0 (hM0 (stops.outside 0).val (Nat.zero_le _) (stops.outside 0).isLt)).elim
  rcases hsim1 with ⟨hM1, _⟩ | ⟨v, cb, hF1, hsim2⟩
  · exact (hgood1 (hM1 (stops.outside 1).val (Nat.zero_le _) (stops.outside 1).isLt)).elim
  rcases hsim2 with ⟨hM2, _⟩ | ⟨w, cc, hF2, hrun⟩
  · exact (hgood2 (hM2 (stops.outside 2).val (Nat.zero_le _) (stops.outside 2).isLt)).elim
  have eca : ca.val = (stops.outside 0).val := first_eq_stop_nk hF0 hmiss0 hgood0
  have ecb : cb.val = (stops.outside 1).val := first_eq_stop_nk hF1 hmiss1 hgood1
  have ecc : cc.val = (stops.outside 2).val := first_eq_stop_nk hF2 hmiss2 hgood2
  have hu_on : onCircle ((v2Packing D .ood).symm (r.w .ood) (0 : Fin 3)).val u := by
    rw [hc0, ← eca]; exact hF0.2.2.2.2
  have hv_on : onCircle ((v2Packing D .ood).symm (r.w .ood) (1 : Fin 3)).val v := by
    rw [hc1, ← ecb]; exact hF1.2.2.2.2
  have hw_on : onCircle ((v2Packing D .ood).symm (r.w .ood) (2 : Fin 3)).val w := by
    rw [hc2, ← ecc]; exact hF2.2.2.2.2
  have hdiff : Different u v w := by
    dsimp only at hDist
    change let pts := points D m r.w; pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2 at hDist
    rw [hpts_eq] at hDist
    exact ⟨fun hs => hDist.1 (onCircle_inj hu_on hv_on hs),
           fun hs => hDist.2.1 (onCircle_inj hu_on hw_on hs),
           fun hs => hDist.2.2 (onCircle_inj hv_on hw_on hs)⟩
  rw [ite_eq_left hdiff] at hrun
  have hst30_eq : value (H (seedKey (H (stateKey d27 ca cb cc)))) = st30 := by
    unfold Sequential.step at hstep27
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep27
    obtain ⟨fr, hfr, _, _, d27_dig, hd27_lk, hsq⟩ := hstep27
    obtain ⟨hv27, _, hfr_eq⟩ := frameBytes_eq_rowFrame (r := 27) (by decide) hfr
    have hin_eq : octets (value st27_blk) ++ fr = row27 st27_blk r27 := by
      rw [hfr_eq, hrow27_eq]; rfl
    rw [hin_eq] at hd27_lk
    have hlen_r27 : (row27 st27_blk r27).length = 2439 := by
      have h1 : (rowRecord x 27#u8).length = 2405 := hv27.1
      rw [hrow27_eq, rowKey, rowFrame, List.length_append, List.length_append, octets, h1]; rfl
    have hd27_eq : d27_dig = value d27 :=
      (ht.lookup hd27_lk).trans (congrArg value (pin8H_of_len_ne H (by omega)))
    subst hd27_eq
    unfold squeezeRow at hsq
    simp only [show ¬(27 : ℕ) = 34 by decide, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
    obtain ⟨_, _, seed_dig, hseed_lk, hres_lk⟩ := hsq
    have hsk_eq : octets (value d27) ++ 2 :: List.ofFn (fun i : Fin 3 => (stops.outside i).val.toUInt8) =
        stateKey d27 ca cb cc := by
      simp only [List.ofFn_succ, List.ofFn_zero, stateKey, byte]
      rw [eca, ecb, ecc]
      rfl
    unfold advance at hseed_lk
    rw [hsk_eq] at hseed_lk
    have hseed_eq : seed_dig = value (H (stateKey d27 ca cb cc)) :=
      (ht.lookup hseed_lk).trans (congrArg value (pin8H_stateKey H d27 ca cb cc))
    subst hseed_eq
    have hst30' : st30 = value (H (seedKey (H (stateKey d27 ca cb cc)))) :=
      (ht.lookup hres_lk).trans (congrArg value (pin8H_seedKey H _))
    exact hst30'.symm
  exact ⟨u, v, w, H (stateKey d27 ca cb cc), hrun, hst30_eq, hu_on, hv_on, hw_on⟩

private theorem seen_len_good_nk {a : Keys} {n : Usize} (h : Good a n) :
    (Refine.seen a n).length = n.val := by
  rw [Refine.seen, List.length_take, a.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left h.1]

private theorem scanState_traceSound_nk {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) :
    ∀ (k : ℕ) (d : Block) (out : RO.Digest),
      scanBlocks t k (value d) = some out →
      ∀ j ≤ k, scanState t (value d) j = value (afterBlocks H j d) := by
  intro k
  induction k with
  | zero =>
    intro d out _ j hj
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ k ih =>
    intro d out h j hj
    unfold scanBlocks at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, next, hnext, hrest⟩ := h
    have hnext_eq : next = value (H (suffix d 2)) := by
      unfold advance at hnext
      simpa [suffix, octets_value] using ht.lookup hnext
    subst hnext_eq
    cases j with
    | zero => rfl
    | succ j =>
      have hshift : ∀ n, scanState t (value d) (n + 1) = scanState t (value (H (suffix d 2))) n := by
        intro n
        induction n with
        | zero => simp [scanState, hnext]
        | succ n ihn =>
          change (advance t (scanState t (value d) (n + 1)) [2]).getD 0 =
            (advance t (scanState t (value (H (suffix d 2))) n) [2]).getD 0
          rw [ihn]
      rw [hshift j, afterBlocks]
      exact ih (H (suffix d 2)) out hrest j (by omega)

private theorem truncated_eq_probeBlock_nk {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {d : Block} {last : Fin 8} {out : RO.Digest}
    (hscan : scanBlocks t (last.val + 1) (value d) = some out) :
    OnlineProof.truncated t (value d) last =
      fun j : Fin 8 => probeBlock H (last.val + 1) d j.val := by
  funext j
  unfold OnlineProof.truncated probeBlock
  have hle_iff : (j ≤ last) ↔ (j.val < last.val + 1) := by
    change j.val ≤ last.val ↔ j.val < last.val + 1; omega
  by_cases hj : j ≤ last
  · rw [ite_eq_left hj, ite_eq_left (hle_iff.mp hj)]
    unfold scanWord
    rw [scanState_traceSound_nk ht (last.val + 1) d out hscan j.val (by omega)]
    exact (scanBlocks_traceSound ht (last.val + 1) d out hscan).2 j.val (hle_iff.mp hj)
  · rw [ite_eq_right hj, ite_eq_right (mt hle_iff.mpr hj)]

private theorem partial_scan_prefix_map_nk {k : ℕ} (hk : k ≤ 64) (H : Bytes → Block) (p : ℕ)
    (d : Block) :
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

theorem queries_nk_rev {Q : ℕ} {D : Geometry M F G} {H : Bytes → Block} (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin8H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes}
    {x claims data : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) x claims stops data = some z)
    (hMin : StopsMinimal bF t (script log) stops)
    (t4 : State) (fin : Slice U8)
    (hfin_len : fin.val.length = 2560) (hfin_bytes : bytes fin.val = slice x 10392 2560)
    (st35 : RO.Digest)
    (hstep34 : step t (script log) x claims stops (value t4.state) 34 = some st35) :
    let r := Online.attempt bF D (v2Packing D) t log success leaves
    let ord := OnlineV2.ordOf t log (r.w .queries)
    ∃ q st35_blk,
      TranscriptF5.queries sha t4 34#u8 fin = Result.ok (.Ok q, { t4 with state := st35_blk }) ∧
      value st35_blk = st35 ∧
      Good q 21#usize ∧
      ∀ j : Fin 21, (at21 q j).val = (Exchange.line (indexOrd D m r.w ord j)).val := by
  intro r ord
  have hlen34 : fin.val.length < 2 ^ 32 := by omega
  have hfr34 : frameBytes x claims 34 = some (frame 34#u8 fin) := by
    have hok34 := parseProof_frame_ok ok (r := 34) (by decide) rfl
    unfold frameBytes
    simp only [show shape 34 = some ([], 2560) from rfl, Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left hok34]
    unfold Refine.frame
    simp only [Sequential.pieces, hfin_bytes, hfin_len]; rfl
  have hstep' := hstep34
  unfold Sequential.step at hstep'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep'
  obtain ⟨fr, hfr, _, hguard_in, d34_dig, hd34_lk, hsq34⟩ := hstep'
  rw [hfr34, Option.some.injEq] at hfr
  subst hfr
  have hin34 : input t (script log (stageOf 34).1 (stageOf 34).2).pos =
      absorbKey t4 34#u8 fin := guarded hguard_in
  set d34 := H (absorbKey t4 34#u8 fin)
  have hpin34 : pin8H H (absorbKey t4 34#u8 fin) = d34 :=
    pin8H_absorbKey H t4 34#u8 fin (by omega)
  have hd34_eq : d34_dig = value d34 :=
    (ht.lookup hd34_lk).trans (congrArg value hpin34)
  subst hd34_eq
  have hab34 : absorbed t (script log) 34 = value d34 := by
    unfold absorbed absorbPos
    rw [ht.output_eq hOrd.1, hin34, hpin34]
  unfold squeezeRow at hsq34
  simp only [↓reduceIte] at hsq34
  obtain ⟨hst35_eq, hblk_lk⟩ := scanBlocks_traceSound ht (stops.scan.val + 1) d34 st35 hsq34
  simp only [pin8H_afterBlocks, pin8H_suffix] at hst35_eq hblk_lk
  have htrunc := truncated_eq_probeBlock_nk ht hsq34
  simp only [pin8H_probeBlock] at htrunc
  let a0 := Array.repeat 21#usize 0#u32
  have ok0 : Good a0 0#usize := by simp [Good, Refine.seen]
  obtain ⟨u, v, p, eb, g, le, pos, hbef, hat, rset, rord⟩ :=
    blocks_loop_exact H h t4.hash a0 0#usize 0#usize 0#usize
      (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8) d34 8 (by simp) (by simp) ok0
  have hp_pos : 0 < p := pos (by decide)
  have houtputs_eq (n1 n2 : ℕ) (k : ℕ) (hk64 : k ≤ 64) (h1 : k ≤ 8 * n1) (h2 : k ≤ 8 * n2) :
      readWords k (outputs H n1 d34) ∅ = readWords k (outputs H n2 d34) ∅ := by
    have hpref (n : ℕ) (hk : k ≤ 8 * n) :
        ∀ i : Fin k, (outputs H n d34)[i.val]? = (outputs H 8 d34)[i.val]? := by
      intro i
      have hi64 : i.val < 64 := by omega
      have h1' := unpack_position H n d34 ⟨i.val, hi64⟩
      have h2' := unpack_position H 8 d34 ⟨i.val, hi64⟩
      rw [h1', h2']
      set ab := (@finProdFinEquiv 8 8).symm ⟨i.val, hi64⟩ with hab_def
      have hab_val : ab.2.val + 8 * ab.1.val = i.val := by
        have h := congrArg Fin.val ((@finProdFinEquiv 8 8).apply_symm_apply ⟨i.val, hi64⟩)
        rw [← hab_def] at h
        simpa [finProdFinEquiv] using h
      have hab1 : ab.1.val < n := by omega
      have hab2 : ab.1.val < 8 := ab.1.isLt
      simp only [Partial.unpack, ← hab_def, probeBlock, hab1, hab2, ↓reduceIte]
    unfold readWords
    congr 1; funext i
    rw [hpref n1 h1 i, hpref n2 h2 i]
  have hp_eq : p = stops.scan.val + 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨Sp, hSp, hSp_card⟩ := hat (by omega)
      simp only [Refine.seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at hSp
      let j : Fin 8 := ⟨p - 1, by omega⟩
      obtain ⟨Sj, hSj, hSj_card⟩ := hMin.scanBefore j (by change p - 1 < stops.scan.val; omega)
      rw [hab34, htrunc] at hSj
      have hmap := partial_scan_prefix_map_nk (k := 8 * j.val + 7) (by omega) H (stops.scan.val + 1) d34
      rw [hSj, Option.map_some] at hmap
      have heq_rw : readWords (8 * j.val + 7) (outputs H (stops.scan.val + 1) d34) ∅ =
          readWords (8 * (p - 1) + 7) (outputs H p d34) ∅ :=
        houtputs_eq (stops.scan.val + 1) p (8 * (p - 1) + 7) (by omega) (by omega) (by omega)
      rw [heq_rw, hSp, Option.some.injEq] at hmap
      have hcard_eq : (Sj.map lineIndex).card = Sp.card := congrArg Finset.card hmap.symm
      rw [Finset.card_map, hSp_card] at hcard_eq
      omega
    · obtain ⟨Sp, hSp, hSp_card⟩ := hbef stops.scan.val (by omega)
      simp only [Refine.seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at hSp
      obtain ⟨Ss, hSs, hSs_card⟩ := hMin.scanAt (by omega)
      rw [hab34, htrunc] at hSs
      have hmap := partial_scan_prefix_map_nk (k := 8 * stops.scan.val + 7) (by omega) H (stops.scan.val + 1) d34
      rw [hSs, Option.map_some] at hmap
      have heq_rw : readWords (8 * stops.scan.val + 7) (outputs H (stops.scan.val + 1) d34) ∅ =
          readWords (8 * stops.scan.val + 7) (outputs H p d34) ∅ :=
        houtputs_eq (stops.scan.val + 1) p (8 * stops.scan.val + 7) (by omega) (by omega) (by omega)
      rw [heq_rw, hSp, Option.some.injEq] at hmap
      have hcard_eq : (Ss.map lineIndex).card = Sp.card := congrArg Finset.card hmap.symm
      rw [Finset.card_map, hSs_card] at hcard_eq
      omega
  obtain ⟨qs, hqs⟩ := hMin.valid.lines
  rw [hab34, htrunc] at hqs
  have hmap64 := partial_scan_prefix_map_nk (k := 64) (by decide) H (stops.scan.val + 1) d34
  have hqs' : Partial.scan 64
      (fun i : Fin 64 => Partial.unpack (fun j : Fin 8 => probeBlock H (stops.scan.val + 1) d34 j.val) ⟨i.val, i.isLt⟩)
      ∅ = some qs.val := hqs
  rw [hqs', Option.map_some, ← hp_eq] at hmap64
  simp only [Refine.seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at rset
  rw [rset, Option.some.injEq] at hmap64
  have hv_card : v.val = 21 := by
    have hc := congrArg Finset.card hmap64
    change (seen u v).toFinset.card = (Finset.map lineIndex qs.val).card at hc
    rw [count_seen g, Finset.card_map, sample_card qs] at hc
    exact hc
  have hv21 : v = 21#usize := UScalar.val_eq_imp _ _ hv_card
  subst hv21
  have hq_run : TranscriptF5.queries sha t4 34#u8 fin =
      Result.ok (.Ok u, { t4 with state := afterBlocks H (stops.scan.val + 1) d34 }) := by
    rw [← hp_eq]
    unfold a0 at eb
    simp only [TranscriptF5.queries, absorb H h t4 34#u8 fin hlen34, bind_ok, eb,
      Aeneas.Std.uncurry, QUERIES, ↓reduceIte, d34]
  have exec := Online.execution bF D (v2Packing D) t log success leaves
  have hq_exec : Partial.scan 64
      (Partial.unpack (probe bF t (script log .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some (r.w .queries).val :=
    exec.groups .queries (by decide) (by decide)
  have hprobe_rec : ∀ j : Fin 8, j.val < stops.scan.val + 1 →
      probe bF t (script log .queries 0).pos .queries (0 : Fin 1) j =
        some (value (H (suffix (afterBlocks H j.val d34) 1))) := by
    intro j hj
    have hle : j.val ≤ stops.scan.val := by omega
    rw [scan_slots hOrd hUniq ok j hle, hab34, scanWord,
      scanState_traceSound_nk ht (stops.scan.val + 1) d34 st35 hsq34 j.val (by omega),
      pin8H_afterBlocks]
    exact hblk_lk j.val hj
  have rord' : scanList 64 (fun i : Fin 64 => (outputs H (stops.scan.val + 1) d34)[i.val]?) [] =
      some (Refine.seen u 21#usize) := by
    rw [← hp_eq]
    have h0 : Refine.seen a0 0#usize = [] := rfl
    rw [h0] at rord
    exact rord
  obtain ⟨L, hscanL, hmapL⟩ :=
    line_scan_ordered H (stops.scan.val + 1) d34 (seen u 21#usize) rord'
      (probe bF t (script log .queries 0).pos .queries (0 : Fin 1)) hprobe_rec
  have hL_toFinset : L.toFinset = (r.w .queries).val := by
    have h1 := scanList_nodup_toFinset 64 _ [] L List.nodup_nil hscanL
    exact Option.some.inj (h1.2.symm.trans hq_exec)
  refine ⟨u, afterBlocks H (stops.scan.val + 1) d34, hq_run, hst35_eq.symm, g, fun j => ?_⟩
  have hL_len : L.length = 21 := by
    have hm := congrArg List.length hmapL
    rw [List.length_map, seen_len_good_nk g] at hm
    exact hm
  have hord_j : indexOrd D m r.w ord j = L[j.val]'(by omega) := by
    unfold indexOrd ord OnlineV2.ordOf
    exact scanOrderOrDefault_eq_list _ (r.w .queries) L hscanL hL_toFinset j
  rw [hord_j]
  have hget : (L.map lineIndex)[j.val]'(by rw [List.length_map]; omega) =
      (seen u 21#usize)[j.val]'(by rw [seen_len_good_nk g]; exact j.isLt) := by
    simp [hmapL]
  rw [List.getElem_map] at hget
  have hseen : (Refine.seen u 21#usize)[j.val]'(by rw [seen_len_good_nk g]; exact j.isLt) = at21 u j := by
    simp [Refine.seen, at21]
  rw [hseen] at hget
  exact (congrArg UScalar.val hget).symm

private theorem try_from_copy_32_nk (s : Slice U8) (hlen : s.val.length = 32) :
    ∃ a : Block,
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s = Result.ok (.Ok a) ∧
      bytes a.val = bytes s.val := by
  have hl : s.length = (32#usize).val := by simpa [Slice.length] using hlen
  refine ⟨Array.from s.val hl, ?_, by simp⟩
  unfold core.array.TryFromArrayCopySlice.try_from
  rw [dite_eq_left hl]

private theorem row27_r27_len_calc_nk :
    Usize.wrapping_sub 8024#usize
      (Usize.wrapping_add 5#usize (Usize.wrapping_mul (Usize.wrapping_mul 4#usize COLS) F_BYTES)) =
    5619#usize := row27_start

private theorem step_ordinary_frame_nk {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) {Q : ℕ} (hsz : t.length = Q) {b : Script Q} {x claims : Bytes}
    {stops : Stops} (row : ℕ) (h27 : row ≠ 27) (h34 : row ≠ 34) (st : State) (rowU : U8)
    (data : Slice U8) (out : RO.Digest)
    (hfr : frameBytes x claims row = some (frame rowU data))
    (hstep : step t b x claims stops (value st.state) row = some out) :
    let d := H (absorbKey st rowU data)
    out = value (H (suffix d 2)) ∧ absorbed t b row = value d := by
  obtain ⟨f, hf, hin, _, hout⟩ := step_ordinary_traceSound ht h27 h34 hstep
  rw [hfr, Option.some.injEq] at hf
  subst hf
  refine ⟨hout, ?_⟩
  unfold absorbed absorbPos
  rw [ht.output_eq hsz, hin]
  rfl

/-- Stage 1b reverse theorem on `AspisV2Pin8`: `PreparedF5W24.from_proof_with_slices` succeeds
and satisfies `PreparedRevSpec`. -/
theorem from_proof_with_slices_nk_rev {Q : ℕ} {D : Geometry M F G} {layout : Layout M F G Bytes}
    (hEmb : D.e = algebraMap F G)
    (H : Bytes → Block) (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin8H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    (hInput : InputBytesMatch pub o (publicBytes pay env))
    (hValid : StatementValid pub) (hStmt : StatementMatch pub pay.toStatement)
    (hRes120 : Reservation 120#usize) (hDrop : DropScratchRawOk) (hChunks : SliceAsChunks)
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) (bytes b.val) claims stops (publicBytes pay env) = some z)
    (hMin : StopsMinimal bF t (script log) stops)
    (s : SolanaDigest)
    (hSem : let r := Online.attempt bF D (v2Packing D) t log success leaves
            let c := Sequential.claim D layout t r
            IOP.Chain (fun i => (c.messages.semantic i).val) (r.w .masked) c.messages.total
              (terminal D (Payment.NKCopy.completeAirNK pay.toStatement D) m r.w c.messages.answers))
    (hDist : let r := Online.attempt bF D (v2Packing D) t log success leaves
             let pts := points D m r.w
             pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2) :
    ∃ p g1,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices
          sha pub o b s (Array.repeat 30#usize Decic.ZERO) = Result.ok (.Ok p, g1) ∧
      PreparedRevSpec D H t log success leaves (bytes b.val) claims stops z p g1 := by
  let x := bytes b.val
  let r := Online.attempt bF D (v2Packing D) t log success leaves
  have hwire : wireChecks x := parseProof_implies_wireChecks ok
  have hblen : b.val.length = 65372 := by rw [← bytes_length]; exact hwire.1.1
  have hsize_sem : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  have hoff_sem : OFF_SEMANTIC = Result.ok 16#usize := by
    simp only [OFF_SEMANTIC, OFF_HEADER, HEADER_BYTES]
    exact usize_add_result 0#usize 16#usize 16#usize rfl
  have hoff_inact : OFF_INACTIVE = Result.ok 9840#usize := by
    simp only [OFF_INACTIVE, OOD_ENDPOINTS_BYTES, OOD_POINTS, COLS, F_BYTES, ood_start, bind_ok,
      usize_mul_result 3#usize 30#usize 90#usize (by simp),
      usize_mul_result 90#usize 20#usize 1800#usize (by simp)]
    exact usize_add_result 8040#usize 1800#usize 9840#usize rfl
  have hsem_end : Usize.wrapping_add 16#usize 8024#usize = 8040#usize :=
    usize_wrapping_add_eq 16#usize 8024#usize 8040#usize rfl
  obtain ⟨sem, esem, hsem_len, hsem_bytes⟩ :=
    region b 16#usize 8040#usize 8024 (by decide) (by simp; omega)
  obtain ⟨alpha, vals, eread, halpha, hvals_len, hvals_at⟩ :=
    read_state_f5_with_slices_nk_rev (layout := layout) H h ht hInput hValid hStmt hRes120 hDrop
      hChunks hOrd hUniq ok sem hsem_len hsem_bytes s hSem
  obtain ⟨r27, er27, hr27_len, hr27_bytes⟩ := row27_from_sem_prefix_nk hsem_len hsem_bytes
  obtain ⟨_, _, _, hab27, st30, hstep27, hfold_rest⟩ := parseProof_semState_nk ht hOrd ok
  rw [List.foldlM_append] at hfold_rest
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold_rest
  obtain ⟨st49, hfold30, hcont49⟩ := hfold_rest
  change ([30, 31, 32, 33, 34, 35] : List ℕ).foldlM
    (step t (script log) x claims stops) st30 = some st49 at hfold30
  simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hfold30
  obtain ⟨st31, hstep30, st32, hstep31, st33, hstep32, st34, hstep33, st35, hstep34, st49', hstep35, rfl⟩ := hfold30
  obtain ⟨uOod, vOod, wOod, seed, esamp, hseed_st30, huOod, hvOod, hwOod⟩ :=
    sample_ood_f_simul_nk_rev (D := D) (success := success) (leaves := leaves) h ht hOrd hUniq ok
      hMin.valid hDist (semStateNK H x (publicBytes pay env) 27) r27 s hr27_bytes hab27 st30 hstep27
  have es_r0 : ∃ s0 : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sem
        { «end» := 32#usize } = Result.ok s0 ∧ s0.val.length = 32 ∧ bytes s0.val = slice x 16 32 := by
    have h1 : ∃ s0 : Slice U8,
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sem
          { «end» := 32#usize } = Result.ok s0 ∧ s0.val = sem.val.take 32 := by
      simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
        Slice.length, hsem_len, List.slice]
    obtain ⟨s0, es0, hs0⟩ := h1
    refine ⟨s0, es0, by rw [hs0, List.length_take, hsem_len]; decide, ?_⟩
    exact root_prefix sem s0 x hsem_bytes hsem_len es0
  obtain ⟨s0, es0, hs0_len, hs0_bytes⟩ := es_r0
  obtain ⟨a0, ea0, ha0_bytes⟩ := try_from_copy_32_nk s0 hs0_len
  obtain ⟨s1, es1, hs1_len, hs1_bytes⟩ :=
    region sem 57#usize 89#usize 32 (by decide) (by simp; omega)
  have hs1_x : bytes s1.val = slice x 73 32 := by
    rw [hs1_bytes, hsem_bytes]
    unfold slice
    rw [List.drop_take, List.drop_drop, List.take_take]
    rfl
  obtain ⟨a1, ea1, ha1_bytes⟩ := try_from_copy_32_nk s1 hs1_len
  obtain ⟨ood_bytes, eood, hood_len, hood_bytes⟩ :=
    region b 8040#usize 9840#usize 1800 (by decide) (by simp; omega)
  obtain ⟨s2, es2, hs2_len, hs2_bytes⟩ :=
    region b 9840#usize 9880#usize 40 (by decide) (by simp; omega)
  have hs2_ok : wordsOK (bytes s2.val) 40 := by
    rw [hs2_bytes]
    have h := (parseProof_frame_ok ok (r := 31) (by decide) rfl).2.2 (by decide)
    simpa [Sequential.pieces, x] using h
  have hs2_pair : validPair (bytes s2.val) := by
    refine ⟨hs2_ok.1, ?_, ?_⟩
    · have h1 := checked_window (bytes s2.val) 40 0 20 hs2_ok (by decide)
      simpa [slice] using h1
    · have h2 := checked_window (bytes s2.val) 40 5 20 hs2_ok (by decide)
      rw [slice, List.take_of_length_le (by rw [List.length_drop, hs2_ok.1])] at h2
      exact h2
  obtain ⟨o1, eo1, ho1_map, ho1_can⟩ := g_decode option_laws s2
  rw [ite_eq_left hs2_pair] at ho1_map
  cases o1 with
  | none => simp at ho1_map
  | some inactive =>
    have hc_inact : CanonG inactive := ho1_can inactive rfl
    have hv_inact : absG inactive = readG (slice x 9840 40) 0 := by
      have h1 : absG inactive = readG (bytes s2.val) 0 := Option.some.inj (by simpa using ho1_map)
      simpa [hs2_bytes, x] using h1
    obtain ⟨round0, eround0, hround0_len, hround0_bytes⟩ :=
      region b 9880#usize 10120#usize 240 (by decide) (by simp; omega)
    obtain ⟨folded_and_r1, ef1, hf1_len, hf1_bytes⟩ :=
      region b 10120#usize 10392#usize 272 (by decide) (by simp; omega)
    obtain ⟨final_msg, efin, hfin_len, hfin_bytes⟩ :=
      region b 10392#usize 12952#usize 2560 (by decide) (by simp; omega)
    have enew : TranscriptF5.new sha s seed .S2 = Result.ok ⟨H (seedKey seed), s⟩ :=
      reseed_call H h seed s
    let t0 : State := ⟨H (seedKey seed), s⟩
    have hfr30 : frameBytes x claims 30 = some (frame 30#u8 ood_bytes) := by
      have hok30 := parseProof_frame_ok ok (r := 30) (by decide) rfl
      unfold frameBytes
      simp only [show shape 30 = some ([], 1800) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left hok30]
      unfold Refine.frame
      simp only [Sequential.pieces, hood_bytes, hood_len]; rfl
    obtain ⟨g1, eg1, hpref30⟩ := V2.Refine.affine H h t0 ood_bytes (by omega)
    set d30 := H (absorbKey t0 30#u8 ood_bytes)
    obtain ⟨hst31_eq, hab30⟩ := step_ordinary_frame_nk ht hOrd.1 30 (by decide) (by decide)
      t0 30#u8 ood_bytes st31 hfr30 (by rw [← hseed_st30] at hstep30; exact hstep30)
    rw [pin8H_absorbKey H t0 30#u8 ood_bytes (by omega), pin8H_suffix] at hst31_eq
    rw [pin8H_absorbKey H t0 30#u8 ood_bytes (by omega)] at hab30
    have hab30' : absorbed t (script log) 30 = value d30 := hab30
    have hg1_canon : ∀ a ∈ g1.val, CanonG a := by
      intro a ha
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      have hlt : idx < 30 := by simpa [g1.property] using hidx
      obtain ⟨gv, hgv, cgv, _⟩ := hpref30 idx hlt
      rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hgv
      exact hgv ▸ cgv
    have hg1_zero : g1.val[0]? = some Decic.ONE := by
      obtain ⟨gv, hgv, cgv, vgv⟩ := hpref30 0 (by decide)
      have heq : gv = Decic.ONE := absG_injective cgv one_pair.1 (vgv.trans one_pair.2.symm)
      exact heq ▸ hgv
    have hg1_vals : ∀ j : Fin 29, ∃ gv, g1.val[j.val + 1]? = some gv ∧ CanonG gv ∧
        (r.w .affineBatch : Coeff G) j = absG gv := by
      intro j
      obtain ⟨gv, hgv, cgv, vgv⟩ := hpref30 (j.val + 1) (by omega)
      refine ⟨gv, hgv, cgv, ?_⟩
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      have hstream := exec.groups .affineBatch (by decide) (by decide)
      let k0 : Fin 58 := ⟨2 * j.val, by omega⟩
      let k1 : Fin 58 := ⟨2 * j.val + 1, by omega⟩
      obtain ⟨y0, hy0, r0⟩ := hstream k0
      obtain ⟨y1, hy1, r1⟩ := hstream k1
      have p0 := probe_affine_traceSound ht hOrd hUniq ok k0 hab30'
      have p1 := probe_affine_traceSound ht hOrd hUniq ok k1 hab30'
      rw [pin8H_affineKey] at p0 p1
      have ey0 : y0 = value (H (affineKey d30 (k0.val / 2 + 1) (k0.val % 2).toUInt8)) :=
        Option.some.inj (hy0.symm.trans p0)
      have ey1 : y1 = value (H (affineKey d30 (k1.val / 2 + 1) (k1.val % 2).toUInt8)) :=
        Option.some.inj (hy1.symm.trans p1)
      rw [ey0] at r0; rw [ey1] at r1
      have hr0 : (inRounds bF D (v2Packing D) .affineBatch).symm (r.w .affineBatch) k0 =
          RO.reduce sampleBasis (value (H (affineKey d30 (j.val + 1) 0))) := by
        have hk0_d : k0.val / 2 + 1 = j.val + 1 := by simp only [k0]; omega
        have hk0_m : k0.val % 2 = 0 := by simp only [k0]; omega
        rw [hk0_d, hk0_m] at r0
        exact r0.symm.trans (reduce_basis _)
      have hr1 : (inRounds bF D (v2Packing D) .affineBatch).symm (r.w .affineBatch) k1 =
          RO.reduce sampleBasis (value (H (affineKey d30 (j.val + 1) 1))) := by
        have hk1_d : k1.val / 2 + 1 = j.val + 1 := by simp only [k1]; omega
        have hk1_m : k1.val % 2 = 1 := by simp only [k1]; omega
        rw [hk1_d, hk1_m] at r1
        exact r1.symm.trans (reduce_basis _)
      have haff := affine_apply_symm (D := D) (r.w .affineBatch) j
      rw [haff, hr0, hr1, vgv, Refine.weight, ite_eq_right (by omega), pairedCoin]
    let t1 : State := { t0 with state := H (suffix d30 2) }
    have hfr31 : frameBytes x claims 31 = some (frame 31#u8 s2) := by
      have hok31 := parseProof_frame_ok ok (r := 31) (by decide) rfl
      unfold frameBytes
      simp only [show shape 31 = some ([], 40) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left hok31]
      unfold Refine.frame
      simp only [Sequential.pieces, hs2_bytes, hs2_len]; rfl
    obtain ⟨kap, hret31, ckap, vkap⟩ := V2.Refine.scalar_log H h t1 31#u8 s2 (by omega)
    have ekap : TranscriptF5.scalar_f sha t1 31#u8 s2 false =
        Result.ok (kap, { t1 with state := H (suffix (H (absorbKey t1 31#u8 s2)) 2) }) := by
      have := hret31.1
      rw [Observed.back_TranscriptF5_scalar_f] at this
      exact this
    set d31 := H (absorbKey t1 31#u8 s2)
    obtain ⟨hst32_eq, hab31⟩ := step_ordinary_frame_nk ht hOrd.1 31 (by decide) (by decide)
      t1 31#u8 s2 st32 hfr31 (by rw [hst31_eq] at hstep31; exact hstep31)
    rw [pin8H_absorbKey H t1 31#u8 s2 (by omega), pin8H_suffix] at hst32_eq
    rw [pin8H_absorbKey H t1 31#u8 s2 (by omega)] at hab31
    have hkap_val : absF kap = r.w .kappa := by
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      obtain ⟨y, hy, ry⟩ := exec.groups .kappa (by decide) (by decide) (0 : Fin 1)
      have hp := probe_ordinary_traceSound ht hOrd hUniq ok
        (⟨by decide, by decide, by decide, by decide, by decide⟩ : Single .kappa) (0 : Fin 1) (0 : Fin 1) rfl hab31
      rw [pin8H_suffix] at hp
      have ey : y = value (H (suffix d31 1)) := Option.some.inj (hy.symm.trans hp)
      rw [ey] at ry
      exact vkap.trans (by rw [ordinaryCoin, ← reduce_basis]; exact ry)
    let t2 : State := { t1 with state := H (suffix d31 2) }
    have hfr32 : frameBytes x claims 32 = some (frame 32#u8 round0) := by
      have hok32 := parseProof_frame_ok ok (r := 32) (by decide) rfl
      unfold frameBytes
      simp only [show shape 32 = some ([], 240) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left hok32]
      unfold Refine.frame
      simp only [Sequential.pieces, hround0_bytes, hround0_len]; rfl
    obtain ⟨alpha0, ealpha0, calpha0, valpha0⟩ := V2.Refine.fold_pair H h t2 32#u8 round0 (by omega)
    set d32 := H (absorbKey t2 32#u8 round0)
    obtain ⟨hst33_eq, hab32⟩ := step_ordinary_frame_nk ht hOrd.1 32 (by decide) (by decide)
      t2 32#u8 round0 st33 hfr32 (by rw [hst32_eq] at hstep32; exact hstep32)
    rw [pin8H_absorbKey H t2 32#u8 round0 (by omega), pin8H_suffix] at hst33_eq
    rw [pin8H_absorbKey H t2 32#u8 round0 (by omega)] at hab32
    have halpha0_val : absG alpha0 = r.w .fold₀ := by
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      have hstream := exec.groups .fold₀ (by decide) (by decide)
      obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
      obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
      have p0 := probe_fold_traceSound ht hOrd hUniq ok (Or.inl rfl) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab32
      have p1 := probe_fold_traceSound ht hOrd hUniq ok (Or.inl rfl) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab32
      rw [pin8H_drawKey] at p0 p1
      have ey0 : y0 = value (H (drawKey d32 0)) := Option.some.inj (hy0.symm.trans p0)
      have ey1 : y1 = value (H (drawKey d32 1)) := Option.some.inj (hy1.symm.trans p1)
      rw [ey0] at r0; rw [ey1] at r1
      have hpk : (r.w .fold₀ : G) =
          algebraMap F G ((inRounds bF D (v2Packing D) .fold₀).symm (r.w .fold₀) (0 : Fin 2)) +
          AdjoinRoot.root (quadratic F) *
            algebraMap F G ((inRounds bF D (v2Packing D) .fold₀).symm (r.w .fold₀) (1 : Fin 2)) :=
        ((Equiv.apply_symm_apply (v2Packing D .fold₀) (r.w .fold₀)).symm).trans
          (v2Packing_fold₀ D ((v2Packing D .fold₀).symm (r.w .fold₀)))
      rw [hpk, ← r0, ← r1, valpha0, pairedCoin, reduce_basis, reduce_basis]
    let t3 : State := { t2 with state := H (suffix d32 2) }
    have hfr33 : frameBytes x claims 33 = some (frame 33#u8 folded_and_r1) := by
      have hok33 := parseProof_frame_ok ok (r := 33) (by decide) rfl
      unfold frameBytes
      simp only [show shape 33 = some ([], 272) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left (by simpa using hok33)]
      unfold Refine.frame
      simp only [Sequential.pieces, hf1_bytes, hf1_len]; rfl
    obtain ⟨alpha1, ealpha1, calpha1, valpha1⟩ := V2.Refine.fold_pair H h t3 33#u8 folded_and_r1 (by omega)
    set d33 := H (absorbKey t3 33#u8 folded_and_r1)
    obtain ⟨hst34_eq, hab33⟩ := step_ordinary_frame_nk ht hOrd.1 33 (by decide) (by decide)
      t3 33#u8 folded_and_r1 st34 hfr33 (by rw [hst33_eq] at hstep33; exact hstep33)
    rw [pin8H_absorbKey H t3 33#u8 folded_and_r1 (by omega), pin8H_suffix] at hst34_eq
    rw [pin8H_absorbKey H t3 33#u8 folded_and_r1 (by omega)] at hab33
    have halpha1_val : absG alpha1 = r.w .fold₁ := by
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      have hstream := exec.groups .fold₁ (by decide) (by decide)
      obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
      obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
      have p0 := probe_fold_traceSound ht hOrd hUniq ok (Or.inr rfl) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab33
      have p1 := probe_fold_traceSound ht hOrd hUniq ok (Or.inr rfl) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab33
      rw [pin8H_drawKey] at p0 p1
      have ey0 : y0 = value (H (drawKey d33 0)) := Option.some.inj (hy0.symm.trans p0)
      have ey1 : y1 = value (H (drawKey d33 1)) := Option.some.inj (hy1.symm.trans p1)
      rw [ey0] at r0; rw [ey1] at r1
      have hpk : (r.w .fold₁ : G) =
          algebraMap F G ((inRounds bF D (v2Packing D) .fold₁).symm (r.w .fold₁) (0 : Fin 2)) +
          AdjoinRoot.root (quadratic F) *
            algebraMap F G ((inRounds bF D (v2Packing D) .fold₁).symm (r.w .fold₁) (1 : Fin 2)) :=
        ((Equiv.apply_symm_apply (v2Packing D .fold₁) (r.w .fold₁)).symm).trans
          (v2Packing_fold₁ D ((v2Packing D .fold₁).symm (r.w .fold₁)))
      rw [hpk, ← r0, ← r1, valpha1, pairedCoin, reduce_basis, reduce_basis]
    let t4 : State := { t3 with state := H (suffix d33 2) }
    obtain ⟨q, st35_blk, equeries, hst35_eq, hq_good, hq_ord⟩ :=
      queries_nk_rev (D := D) (success := success) (leaves := leaves) h ht hOrd hUniq ok hMin
        t4 final_msg hfin_len hfin_bytes st35 (by rw [hst34_eq] at hstep34; exact hstep34)
    let t5 : State := { t4 with state := st35_blk }
    let s4 : Slice U8 := Array.to_slice (Std.Array.empty U8)
    have hfr35 : frameBytes x claims 35 = some (frame 35#u8 s4) := by
      have hok35 := parseProof_frame_ok ok (r := 35) (by decide) rfl
      unfold frameBytes
      simp only [show shape 35 = some ([], 0) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left hok35]
      unfold Refine.frame
      simp only [Sequential.pieces, slice, List.take_zero, s4, Array.val_to_slice,
        Std.Array.empty, Refine.bytes]
      rfl
    obtain ⟨rhoVal, hret35, crho, vrho⟩ := V2.Refine.scalar_log H h t5 35#u8 s4 (by simp [s4])
    have erho : TranscriptF5.scalar_f sha t5 35#u8 s4 false =
        Result.ok (rhoVal, { t5 with state := H (suffix (H (absorbKey t5 35#u8 s4)) 2) }) := by
      have := hret35.1
      rw [Observed.back_TranscriptF5_scalar_f] at this
      exact this
    set d35 := H (absorbKey t5 35#u8 s4)
    obtain ⟨hst49_eq, hab35⟩ := step_ordinary_frame_nk ht hOrd.1 35 (by decide) (by decide)
      t5 35#u8 s4 st49' hfr35 (by rw [← hst35_eq] at hstep35; exact hstep35)
    rw [pin8H_absorbKey H t5 35#u8 s4 (by simp [s4]), pin8H_suffix] at hst49_eq
    rw [pin8H_absorbKey H t5 35#u8 s4 (by simp [s4])] at hab35
    have hrho_val : absF rhoVal = r.w .residual := by
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      obtain ⟨y, hy, ry⟩ := exec.groups .residual (by decide) (by decide) (0 : Fin 1)
      have hp := probe_ordinary_traceSound ht hOrd hUniq ok
        (⟨by decide, by decide, by decide, by decide, by decide⟩ : Single .residual) (0 : Fin 1) (0 : Fin 1) rfl hab35
      rw [pin8H_suffix] at hp
      have ey : y = value (H (suffix d35 1)) := Option.some.inj (hy.symm.trans hp)
      rw [ey] at ry
      exact vrho.trans (by rw [ordinaryCoin, ← reduce_basis]; exact ry)
    obtain ⟨data27, _, hdata27_len, hdata27_bytes⟩ :=
      region b 5640#usize 8040#usize 2400 (by decide) (by simp; omega)
    have hdec27 : Decoded data27 120 vals := by
      refine ⟨hvals_len, fun i hi => ?_⟩
      obtain ⟨qv, hqv, cqv, vqv⟩ := hvals_at ⟨i, hi⟩
      refine ⟨qv, hqv, cqv, vqv.trans ?_⟩
      rw [hdata27_bytes]; rfl
    have hood_ok : wordsOK (bytes ood_bytes.val) 1800 := ood_canonical hwire eood
    obtain ⟨claimVal, eclaim, cclaim, vclaim⟩ :=
      batch_parts_and_horner_g_commuted_total hdec27 hood_ok hg1_canon ckap hc_inact
        (fun j : Fin 29 => (r.w .affineBatch : Coeff G) j) hg1_vals
    have hclaim_eq : absG claimVal = firstClaim D (packet D t r) := by
      rw [vclaim, firstClaim_eq_commuted hEmb (packet D t r), hv_inact, hkap_val,
        hdata27_bytes, hood_bytes]
      have hb27 : (packet D t r).body .ood 0 = slice x 5640 2400 := by
        have h1 := boundBody t (script log) x claims stops (publicBytes pay env) z ok 27
          [3] 2400 (by decide) rfl (by decide)
        change bodies t (script log) .ood 0 = Sequential.pieces x claims 27 2400 at h1
        rw [show (packet D t r).body .ood 0 = bodies t (script log) .ood 0 from rfl, h1]
        rfl
      have hb30 : (packet D t r).body .affineBatch 0 = slice x 8040 1800 :=
        boundBody t (script log) x claims stops (publicBytes pay env) z ok 30 [] 1800
          (by decide) rfl (by decide)
      have hb31 : (packet D t r).body .kappa 0 = slice x 9840 40 :=
        boundBody t (script log) x claims stops (publicBytes pay env) z ok 31 [] 40
          (by decide) rfl (by decide)
      rw [hb27, hb30, hb31]
      simp only [UScalar.ofNatCore_val_eq, x]
      rfl
    let pOut : PreparedF5W24 := {
      roots := Array.make 2#usize [a0, a1],
      kappa := kap,
      alpha := Array.make 2#usize [alpha0, alpha1],
      rho := rhoVal,
      queries := q,
      point_alpha := alpha,
      z := triple uOod vOod wOod,
      claim := claimVal,
      state := H (suffix d35 2)
    }
    refine ⟨pOut, g1, ?_, ?_⟩
    · have esamp' : sample_ood_f_simul sha (semStateNK H (bytes b.val) (publicBytes pay env) 27) r27 s =
          Result.ok (some (triple uOod vOod wOod, seed)) := esamp
      have esamp_pin9 := (V2.NKRefine.FoldpinVerifyRows.sample_ood_f_simul_eq_canon sha
        (semStateNK H (bytes b.val) (publicBytes pay env) 27) r27 s).1.trans esamp'
      have hscan := ((wire_pass b).mpr hwire).2
      obtain ⟨⟨w_i0, w_i1, w_s0, hw_i0, hw_i1, hw_s0, hw_c0⟩, _⟩ := canonical_scan_f5_words_ex_nk b hscan
      have hwi0_eq : w_i0 = 8040#usize := by rw [ood_start, Result.ok.injEq] at hw_i0; exact hw_i0.symm
      have hwi1_eq : w_i1 = 10120#usize := by rw [folded_start, Result.ok.injEq] at hw_i1; exact hw_i1.symm
      have hood_can : V2.NKRefine.FoldpinVerifyCanon.WordsCanon ood_bytes :=
        wordsCanon_of_parent_range_nk hw_c0 hw_s0 eood (by rw [hwi0_eq]) (by rw [hwi1_eq]; decide) (by rw [hwi0_eq]; simp)
      have hg1_can : V2.NKRefine.FoldpinWeights.CanonArrG g1 := fun a ha => toPin9CanonG (hg1_canon a ha)
      have hvals_can : V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.Pin9VerifierArith.CanonF (alloc.vec.Vec.deref vals).val :=
        V2.NKRefine.FoldpinWeights.allP_of_prefix fun i hi q hq => by
          have hi120 : i < 120 := by simpa [alloc.vec.Vec.deref, Slice.from_val, hvals_len] using hi
          obtain ⟨q', hq', cq', _⟩ := hvals_at ⟨i, hi120⟩
          have hq'' : vals.val[i]? = some q := by simpa [alloc.vec.Vec.deref, Slice.from_val] using hq
          rw [hq''] at hq'; cases hq'; exact toPin9CanonF cq'
      have eclaim_pin9 := (V2.NKRefine.FoldpinVerifyBase.batch_parts_and_horner_g_commuted_eq_canon
        g1 (alloc.vec.Vec.deref vals) ood_bytes inactive kap hg1_can hvals_can hood_can
        (toPin9CanonG hc_inact) (toPin9CanonF ckap)).1.trans eclaim
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices
      simp only [
        eq_aspis_r1_cost_probe_f5w24_format_OFF_SEMANTIC,
        eq_aspis_r1_cost_probe_f5w24_format_SEMANTIC_PREFIX_BYTES,
        eq_aspis_r1_cost_probe_f5w24_format_COLS,
        eq_aspis_r1_cost_probe_f5w24_format_F_BYTES,
        eq_aspis_r1_cost_probe_f5w24_format_OFF_OOD,
        eq_aspis_r1_cost_probe_f5w24_format_OFF_INACTIVE,
        eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND0,
        eq_aspis_core_field_decic_Decic_from_le_bytes,
        eq_aspis_r1_cost_probe_f5w24_format_OFF_FOLDED_ROOT,
        eq_aspis_r1_cost_probe_f5w24_format_OFF_FINAL,
        eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS,
        eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_new,
        eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_sample_affine_g,
        eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_f,
        eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_g,
        eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries]
      simp only [hoff_sem, hsize_sem, hsem_end, esem, eread,
        core.result.Result.Insts.CoreOpsTry.branch, row27_r27_len_calc_nk, er27, esamp_pin9,
        es0, ea0, core.result.Result.unwrap, es1, ea1,
        ood_start, hoff_inact, eood, round0_start, es2, eo1,
        folded_start, eround0, final_start, ef1, openings_start, efin,
        enew, eg1, ekap, ealpha0, ealpha1, equeries, erho, eclaim_pin9,
        bind_ok, bind_lift, Aeneas.Std.uncurry, t0, t1, t2, t3, t4, t5, s4, d35, pOut]
    · exact {
        roots := ⟨a0, a1, rfl, ha0_bytes.trans hs0_bytes, ha1_bytes.trans hs1_x⟩
        g_canon := hg1_canon
        g_zero := hg1_zero
        g_vals := hg1_vals
        kappa_canon := ckap
        kappa_val := hkap_val
        alpha_pair := ⟨alpha0, alpha1, rfl, calpha0, calpha1, halpha0_val, halpha1_val⟩
        rho_canon := crho
        rho_val := hrho_val
        queries_good := hq_good
        queries_ord := hq_ord
        point_alpha := halpha
        z_pts := ⟨uOod, vOod, wOod, rfl, huOod, hvOod, hwOod⟩
        claim_canon := cclaim
        claim_val := hclaim_eq
        state_cont := by rw [hst49_eq] at hcont49; exact hcont49
      }

#print axioms sample_ood_f_simul_nk_rev
#print axioms queries_nk_rev
#print axioms from_proof_with_slices_nk_rev
end
end V2.Complete9.RevNK
