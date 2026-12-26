import rev.RevSemantic
import FirstClaim
import LibraryLaws
import Reseed
import LineScan

/-!
# Stage 1b reverse refinement (`PreparedF5W24.from_proof_with_slices`)

Proves the reverse direction for Stage 1b of `verify_unobserved_with_slices`: given an accepted
model run (`parseProof ... = some z`, semantic sumcheck chain, OOD point distinctness, and exact
stopping-count alignment `StopsMinimal`), `PreparedF5W24.from_proof_with_slices` succeeds with
`Result.ok (.Ok p, g1)` and satisfies `PreparedRevSpec` (matching roots, OOD points, affine batch
weights, `kappa`, `alpha`, `rho`, exact scan-ordered `queries`, `point_alpha`, `claim = firstClaim`,
and the row-49 continuation of `parseProof`).
-/

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.Refine V2.Refine.OnlineProof
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF

/-! ### 1. Stereographic circle parametrization injectivity & OOD sampling (`sample_ood_f_simul`) -/

private theorem two_ne_zero_F : (2 : F) ≠ 0 := by
  have h2 : (2 : M) ≠ 0 := by decide
  intro h
  have hmap : algebraMap M F (2 : M) = (2 : F) := map_ofNat (algebraMap M F) 2
  rw [← hmap] at h
  exact h2 ((algebraMap M F).injective (h.trans (map_zero _).symm))

/-- Stereographic projection `a ↦ ((1 - a^2)/(a^2 + 1), (a + a)/(a^2 + 1))` is injective on `F`. -/
theorem onCircle_inj {a b : F} {u v : QuinticCirclePoint}
    (hu : onCircle a u) (hv : onCircle b v) (hsame : samePoint u v) : a = b := by
  have hux : absF u.x = absF v.x := by
    have hx : u.x = v.x := by apply Aeneas.Std.Array.ext; exact hsame.1
    rw [hx]
  have huy : absF u.y = absF v.y := by
    have hy : u.y = v.y := by apply Aeneas.Std.Array.ext; exact hsame.2
    rw [hy]
  have hda : a ^ 2 + 1 ≠ 0 := den_ne a
  have hdb : b ^ 2 + 1 ≠ 0 := den_ne b
  have h1x_a : (1 : F) + absF u.x = 2 / (a ^ 2 + 1) := by
    rw [hu.2.2.1]; field_simp [hda]; ring
  have h1x_b : (1 : F) + absF v.x = 2 / (b ^ 2 + 1) := by
    rw [hv.2.2.1]; field_simp [hdb]; ring
  have hy_a : absF u.y = a * (1 + absF u.x) := by
    rw [h1x_a, hu.2.2.2]; field_simp [hda]; ring
  have hy_b : absF v.y = b * (1 + absF v.x) := by
    rw [h1x_b, hv.2.2.2]; field_simp [hdb]; ring
  have hne : (1 : F) + absF u.x ≠ 0 := by
    rw [h1x_a]; exact div_ne_zero two_ne_zero_F hda
  have hmul : a * (1 + absF u.x) = b * (1 + absF u.x) := by
    rw [← hy_a, huy, hy_b, hux]
  exact mul_right_cancel₀ hne hmul

private theorem row27_from_sem_prefix {x : Bytes} {semSlice : Slice U8}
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
  have hbytes : bytes r27.val = (bytes semSlice.val).drop 5619 := by
    simp [bytes, hr27, List.map_drop]
  rw [hbytes, wire, slice_drop_eq]
  rfl

private theorem ood_attempt_from_stops {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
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

private theorem ood_coord_traceSound {Q : ℕ} {D : Geometry M F G} {H : Bytes → Block}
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

private theorem first_eq_stop {H : Bytes → Block} {d : Block} {ku c : U8} {pt : QuinticCirclePoint}
    {s : Fin 16} (hf : First H d ku 0 c pt)
    (hmiss : ∀ n < s.val, parameter H d ku n ∈ m) (hgood : parameter H d ku s.val ∉ m) :
    c.val = s.val := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hf.2.2.2.1 (hmiss c.val hlt)
  · exact hgood (hf.2.2.1 s.val (Nat.zero_le _) hgt)

private theorem pin3H_suffix_p (H : Bytes → Block) (d : Block) (b : UInt8) :
    pin3H H (suffix d b) = H (suffix d b) := by
  have hlen : (suffix d b).length = 33 := by simp [suffix, octets]
  exact pin3H_of_len_ne (by omega) (by omega)

private theorem pin3H_affineKey_p (H : Bytes → Block) (d : Block) (i : ℕ) (j : UInt8) :
    pin3H H (affineKey d i j) = H (affineKey d i j) := by
  have hlen : (affineKey d i j).length = 35 := by simp [affineKey, octets]
  exact pin3H_of_len_ne (by omega) (by omega)

private theorem pin3H_parameter (H : Bytes → Block) (d : Block) (ku : U8) (j : ℕ) :
    parameter (pin3H H) d ku j = parameter H d ku j := by
  unfold parameter
  have hlen : (attemptKey d ku j).length = 35 := by simp [attemptKey, octets]
  rw [pin3H_of_len_ne (by omega) (by omega)]

private theorem pin3H_stateKey (H : Bytes → Block) (d : Block) (a b c : U8) :
    pin3H H (stateKey d a b c) = H (stateKey d a b c) := by
  have hlen : (stateKey d a b c).length = 36 := by simp [stateKey, octets]
  exact pin3H_of_len_ne (by omega) (by omega)

private theorem pin3H_seedKey (H : Bytes → Block) (st : Block) :
    pin3H H (seedKey st) = H (seedKey st) := by
  have hr : reseed.length ≠ 2110 ∧ reseed.length ≠ 2107 := by decide
  have hlen : (seedKey st).length = reseed.length + 32 := by simp [seedKey, octets]
  exact pin3H_of_len_ne (by omega) (by omega)

private theorem pin3H_afterBlocks (H : Bytes → Block) (n : ℕ) (d : Block) :
    afterBlocks (pin3H H) n d = afterBlocks H n d := by
  induction n generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [afterBlocks, pin3H_suffix_p]
    exact ih _

private theorem pin3H_probeBlock (H : Bytes → Block) (p : ℕ) (d : Block) (j : ℕ) :
    probeBlock (pin3H H) p d j = probeBlock H p d j := by
  unfold probeBlock
  split_ifs
  · rw [pin3H_afterBlocks, pin3H_suffix_p]
  · rfl

private theorem pin3H_absorbKey (H : Bytes → Block) (st : State) (r : U8) (v : Slice U8)
    (h1 : 38 + v.val.length ≠ 2142) (h2 : 38 + v.val.length ≠ 2139) :
    pin3H H (absorbKey st r v) = H (absorbKey st r v) := by
  have hlen : (absorbKey st r v).length = 38 + v.val.length := by
    simp [absorbKey, frame, octets, bytes, le32]; omega
  exact pin3H_of_len_ne (by omega) (by omega)

/-- Reverse refinement for `sample_ood_f_simul` + `TranscriptF5.new`:
under `parseProof ... = some z`, `StopsValid`, and OOD distinctness, `sample_ood_f_simul`
returns `some (triple u v w, seed)` with `value (H (seedKey seed)) = st30`. -/
theorem sample_ood_f_simul_rev {Q : ℕ} {D : Geometry M F G} {H : Bytes → Block} (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin3H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes}
    {x claims data : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) (Pin3Wire.swapMagic x) claims stops data = some z)
    (hValid : StopsValid bF t (script log) stops)
    (hDist : let r := Online.attempt bF D (v2Packing D) t log success leaves
             let pts := points D m r.w
             pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2)
    (st27_blk : Block) (r27 : Slice U8) (s : SolanaDigest)
    (hr27 : bytes r27.val = rowRecord x 27#u8)
    (hab27 : absorbed t (script log) 27 = value (H (rowKey st27_blk x 27#u8)))
    (st30 : RO.Digest)
    (hstep27 : step t (script log) (Pin3Wire.swapMagic x) claims stops (value st27_blk) 27 = some st30) :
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
  obtain ⟨hmiss0, hgood0⟩ := ood_attempt_from_stops ht hValid hab27' 0 0#u8 rfl
  obtain ⟨hmiss1, hgood1⟩ := ood_attempt_from_stops ht hValid hab27' 1 1#u8 rfl
  obtain ⟨hmiss2, hgood2⟩ := ood_attempt_from_stops ht hValid hab27' 2 2#u8 rfl
  simp only [pin3H_parameter] at hmiss0 hgood0 hmiss1 hgood1 hmiss2 hgood2
  have hc0 := ood_coord_traceSound (D := D) (success := success) (leaves := leaves) ht hOrd hUniq ok hValid hab27' 0 0#u8 rfl
  have hc1 := ood_coord_traceSound (D := D) (success := success) (leaves := leaves) ht hOrd hUniq ok hValid hab27' 1 1#u8 rfl
  have hc2 := ood_coord_traceSound (D := D) (success := success) (leaves := leaves) ht hOrd hUniq ok hValid hab27' 2 2#u8 rfl
  simp only [pin3H_parameter] at hc0 hc1 hc2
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
  have eca : ca.val = (stops.outside 0).val := first_eq_stop hF0 hmiss0 hgood0
  have ecb : cb.val = (stops.outside 1).val := first_eq_stop hF1 hmiss1 hgood1
  have ecc : cc.val = (stops.outside 2).val := first_eq_stop hF2 hmiss2 hgood2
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
    change validRecord 27#u8 (rowRecord (Pin3Wire.swapMagic x) 27#u8) at hv27
    change fr = rowFrame 27#u8 (rowRecord (Pin3Wire.swapMagic x) 27#u8) at hfr_eq
    have hrr27 : rowRecord (Pin3Wire.swapMagic x) 27#u8 = rowRecord x 27#u8 := by
      unfold rowRecord
      exact Pin3Wire.swapMagic_slice_ge7 x _ _ (by decide)
    rw [hrr27] at hv27 hfr_eq
    have hfr_eq' : fr = rowFrame 27#u8 (rowRecord x 27#u8) := hfr_eq
    have hin_eq : octets (value st27_blk) ++ fr = row27 st27_blk r27 := by
      rw [hfr_eq', hrow27_eq]; rfl
    rw [hin_eq] at hd27_lk
    have hlen_r27 : (row27 st27_blk r27).length = 2439 := by
      have h1 : (rowRecord x 27#u8).length = 2405 := hv27.1
      rw [hrow27_eq, rowKey, rowFrame, List.length_append, List.length_append, octets, h1]; rfl
    have hd27_eq : d27_dig = value d27 :=
      (ht.lookup hd27_lk).trans (congrArg value (pin3H_of_len_ne (by omega) (by omega)))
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
      (ht.lookup hseed_lk).trans (congrArg value (pin3H_stateKey H d27 ca cb cc))
    subst hseed_eq
    have hst30' : st30 = value (H (seedKey (H (stateKey d27 ca cb cc)))) :=
      (ht.lookup hres_lk).trans (congrArg value (pin3H_seedKey H _))
    exact hst30'.symm
  exact ⟨u, v, w, H (stateKey d27 ca cb cc), hrun, hst30_eq, hu_on, hv_on, hw_on⟩

/-! ### 2. Exact query-scan alignment (`TranscriptF5.queries`) -/

private def scanWordsL (k : ℕ) (xs : List U32) (acc : List U32) : Option (List U32) :=
  scanList k (fun j => xs[j.val]?) acc

private theorem scanWordsL_full (k : ℕ) (xs acc : List U32) (h : acc.length = 21) :
    scanWordsL k xs acc = some acc := by
  cases k <;> simp [scanWordsL, scanList, h]

private theorem scanWordsL_next (k : ℕ) (c : U32) (xs acc : List U32) (hlt : acc.length < 21) :
    scanWordsL (k + 1) (c :: xs) acc = scanWordsL k xs (pushWord acc c) := by
  have htail : Fin.tail (fun j : Fin (k + 1) => (c :: xs)[j.val]?) = (fun j : Fin k => xs[j.val]?) := by
    funext j; rfl
  conv_lhs => unfold scanWordsL scanList
  rw [ite_eq_right (Nat.ne_of_lt hlt)]
  simp only [Fin.val_zero, List.getElem?_cons_zero, htail]
  unfold scanWordsL pushWord
  by_cases hc : c ∈ acc <;> simp only [hc, ↓reduceIte]

private theorem seen_len_good {a : Keys} {n : Usize} (h : Good a n) :
    (seen a n).length = n.val := by
  rw [seen, List.length_take, a.property, UScalar.ofNatCore_val_eq, Nat.min_eq_left h.1]

private theorem scanState_traceSound {H : Bytes → Block} {t : Exchange.Trace}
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

private theorem truncated_eq_probeBlock {H : Bytes → Block} {t : Exchange.Trace}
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
    rw [scanState_traceSound ht (last.val + 1) d out hscan j.val (by omega)]
    exact (scanBlocks_traceSound ht (last.val + 1) d out hscan).2 j.val (hle_iff.mp hj)
  · rw [ite_eq_right hj, ite_eq_right (mt hle_iff.mpr hj)]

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

/-- Exact characterization of `stop : Bool` and first-seen list order in
`TranscriptF5.queries_loop0_loop0`: for `k ≥ 1`, `stop = true` iff `readWords (k - 1)`
reaches cardinality `21` before the final word `i + k - 1`. -/
theorem words_loop_stop_spec (b : Block) (a : Keys) (n draws i : Usize) (k : ℕ)
    (ok : Good a n) (hd : draws.val + k ≤ 64) (hi : i.val + k = 8) (hk : 1 ≤ k) :
    ∃ u v w stop, TranscriptF5.queries_loop0_loop0 a n draws b i = Result.ok (u, v, w, stop) ∧
      Good u v ∧ (if stop then v.val = 21 else w.val = draws.val + k) ∧
      (∀ (m' : ℕ) tail, readWords (k + m') (words b i k ++ tail) (seen a n).toFinset =
        readWords m' tail (seen u v).toFinset) ∧
      (∀ (m' : ℕ) tail, scanWordsL (k + m') (words b i k ++ tail) (seen a n) =
        scanWordsL m' tail (seen u v)) ∧
      (∃ S, readWords (k - 1) (words b i (k - 1)) (seen a n).toFinset = some S ∧
        (if stop then S.card = 21 else S.card < 21)) := by
  induction k generalizing a n draws i with
  | zero => omega
  | succ k ih =>
    have lt : i.val < 8 := by omega
    by_cases full : n.val = 21
    · have e : n = 21#usize := UScalar.val_eq_imp _ _ full
      subst n
      refine ⟨a, 21#usize, draws, true, ?_, ok, rfl, ?_, ?_, ?_⟩
      · unfold TranscriptF5.queries_loop0_loop0; rw [loop]
        simp only [full_before_word b a draws i lt, bind_ok]
      · intro m' tail
        rw [read_full _ _ _ (count_seen ok), read_full _ _ _ (count_seen ok)]
      · intro m' tail
        rw [scanWordsL_full _ _ _ (seen_len_good ok), scanWordsL_full _ _ _ (seen_len_good ok)]
      · exact ⟨(seen a 21#usize).toFinset, read_full _ _ _ (count_seen ok), count_seen ok⟩
    · have hn := lt_of_le_of_ne ok.1 full
      have dl : draws.val < 64 := by omega
      obtain ⟨a', n', e, o, r⟩ := good_step b a n draws i ok hn dl lt
      have dd : (inc draws).val = draws.val + 1 := next_val draws 64#usize dl
      have ii : (inc i).val = i.val + 1 := next_val i 8#usize lt
      cases k with
      | zero =>
        have hi8 : inc i = 8#usize := UScalar.val_eq_imp _ _ (by rw [ii, UScalar.ofNatCore_val_eq]; omega)
        refine ⟨a', n', inc draws, false, ?_, o, dd, ?_, ?_, ?_⟩
        · unfold TranscriptF5.queries_loop0_loop0; rw [loop]
          simp only [e, bind_ok, hi8]
          rw [loop]
          simp only [word_boundary, bind_ok]
        · intro m' tail
          rw [words, words, List.cons_append, List.nil_append, show 1 + m' = m' + 1 by omega,
            read_next _ _ _ _ (by rw [count_seen ok]; exact hn), r, push_set]
        · intro m' tail
          rw [words, words, List.cons_append, List.nil_append, show 1 + m' = m' + 1 by omega,
            scanWordsL_next _ _ _ _ (by rw [seen_len_good ok]; exact hn), r]
        · exact ⟨(seen a n).toFinset, rfl, by rw [count_seen ok]; exact hn⟩
      | succ k' =>
        obtain ⟨u, v, w, stop, run, g, post, rest, restL, S, hS, hScard⟩ :=
          ih a' n' (inc draws) (inc i) o (by omega) (by omega) (by omega)
        refine ⟨u, v, w, stop, ?_, g, ?_, ?_, ?_, S, ?_, hScard⟩
        · unfold TranscriptF5.queries_loop0_loop0 at run ⊢; rw [loop]
          simp only [e, bind_ok]; exact run
        · rwa [dd, show draws.val + 1 + (k' + 1) = draws.val + (k' + 1 + 1) by omega] at post
        · intro m' tail
          rw [words, List.cons_append, show k' + 1 + 1 + m' = k' + 1 + m' + 1 by omega,
            read_next _ _ _ _ (by rw [count_seen ok]; exact hn)]
          have t := rest m' tail
          rw [r, push_set] at t
          exact t
        · intro m' tail
          rw [words, List.cons_append, show k' + 1 + 1 + m' = k' + 1 + m' + 1 by omega,
            scanWordsL_next _ _ _ _ (by rw [seen_len_good ok]; exact hn)]
          have t := restL m' tail
          rw [r] at t
          exact t
        · simp only [Nat.add_sub_cancel] at hS ⊢
          rw [words, read_next _ _ _ _ (by rw [count_seen ok]; exact hn), ← push_set, ← r]
          exact hS

/-- Exact stopping-block and first-seen list characterization of `TranscriptF5.queries_loop0`. -/
theorem blocks_loop_exact (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (k : ℕ) (hi : iter.val + k = 8) (hd : draws.val + 8 * k = 64) (ok : Good a n) :
    ∃ u v p, TranscriptF5.queries_loop0 sha s a n draws buf old d iter =
      Result.ok (u, v, afterBlocks H p d) ∧ Good u v ∧ p ≤ k ∧ (0 < k → 0 < p) ∧
      (∀ j < p - 1, ∃ S, readWords (8 * j + 7) (outputs H p d) (seen a n).toFinset = some S ∧ S.card < 21) ∧
      (p < k → ∃ S, readWords (8 * (p - 1) + 7) (outputs H p d) (seen a n).toFinset = some S ∧ S.card = 21) ∧
      readWords (8 * k) (outputs H p d) (seen a n).toFinset = some (seen u v).toFinset ∧
      scanWordsL (8 * k) (outputs H p d) (seen a n) = some (seen u v) := by
  induction k generalizing a n draws iter buf old d with
  | zero =>
    have e : iter = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst iter
    refine ⟨a, n, 0, ?_, ok, le_rfl, by simp, by simp, by simp,
      by simp [readWords, Partial.scan], by simp [scanWordsL, scanList]⟩
    unfold TranscriptF5.queries_loop0; rw [loop]
    simp only [exhausted, bind_ok, afterBlocks]
  | succ k ih =>
    have live : iter.val < 8 := by omega
    obtain ⟨u, v, w, stop, run, g, post, scan, scanL, S0, hS0, hS0card⟩ :=
      words_loop_stop_spec (H (suffix d 1)) a n draws 0#usize 8 ok (by omega) (by simp) (by decide)
    obtain ⟨buf', step⟩ := block_body H h s a n draws iter buf old d live u v w stop run
    unfold TranscriptF5.queries_loop0; rw [loop]
    cases stop with
    | true =>
      have eq : v.val = 21 := post
      refine ⟨u, v, 1, ?_, g, by omega, by omega, by simp, fun _ => ?_, ?_, ?_⟩
      · simp only [step, ↓reduceIte, bind_ok, afterBlocks]
      · refine ⟨S0, ?_, hS0card⟩
        simp only [Nat.sub_self, mul_zero, zero_add, outputs, List.append_nil]
        rw [readWords_take, words_take_7]
        exact hS0
      · rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, outputs, scan,
          read_full _ _ _ ((count_seen g).trans eq)]
      · rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, outputs, scanL,
          scanWordsL_full _ _ _ ((seen_len_good g).trans eq)]
    | false =>
      have eq : w.val = draws.val + 8 := post
      have next : (inc iter).val = iter.val + 1 := next_val iter 8#usize live
      obtain ⟨a', n', p, e, g', le, hpos_k, hbef, hat, res, resL⟩ :=
        ih u v w (inc iter) buf' (H (suffix d 1)) (H (suffix d 2)) (by omega) (by omega) g
      refine ⟨a', n', p + 1, ?_, g', by omega, by omega, ?_, ?_, ?_, ?_⟩
      · simp only [step, Bool.false_eq_true, ↓reduceIte, bind_ok, afterBlocks]; exact e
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
      · rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, scan, res]
      · rw [show 8 * (k + 1) = 8 + 8 * k by omega, outputs, scanL, resL]

/-- Reverse refinement for `TranscriptF5.queries`: under `parseProof`, `StopsMinimal`, and
`TraceSound`, `TranscriptF5.queries` succeeds with `.Ok q`, advances the state to the exact
post-row-34 digest `st35`, and yields the exact scan-ordered query list `OnlineV2.ordOf`. -/
theorem queries_rev {Q : ℕ} {D : Geometry M F G} {H : Bytes → Block} (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin3H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes}
    {x claims data : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) (Pin3Wire.swapMagic x) claims stops data = some z)
    (hMin : StopsMinimal bF t (script log) stops)
    (t4 : State) (fin : Slice U8)
    (hfin_len : fin.val.length = 2560) (hfin_bytes : bytes fin.val = slice x 10392 2560)
    (st35 : RO.Digest)
    (hstep34 : step t (script log) (Pin3Wire.swapMagic x) claims stops (value t4.state) 34 = some st35) :
    let r := Online.attempt bF D (v2Packing D) t log success leaves
    let ord := OnlineV2.ordOf t log (r.w .queries)
    ∃ q st35_blk,
      TranscriptF5.queries sha t4 34#u8 fin = Result.ok (.Ok q, { t4 with state := st35_blk }) ∧
      value st35_blk = st35 ∧
      Good q 21#usize ∧
      ∀ j : Fin 21, (at21 q j).val = (Exchange.line (indexOrd D m r.w ord j)).val := by
  intro r ord
  have hlen34 : fin.val.length < 2 ^ 32 := by omega
  have hfr34 : frameBytes (Pin3Wire.swapMagic x) claims 34 = some (frame 34#u8 fin) := by
    have hok34 := parseProof_frame_ok ok (r := 34) (by decide) rfl
    unfold frameBytes
    simp only [show shape 34 = some ([], 2560) from rfl, Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left hok34]
    unfold frame
    simp only [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 10392 2560 (by decide),
      hfin_bytes, hfin_len]
    rfl
  have hstep' := hstep34
  unfold Sequential.step at hstep'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep'
  obtain ⟨fr, hfr, _, hguard_in, d34_dig, hd34_lk, hsq34⟩ := hstep'
  rw [hfr34, Option.some.injEq] at hfr
  subst hfr
  have hin34 : input t (script log (stageOf 34).1 (stageOf 34).2).pos =
      absorbKey t4 34#u8 fin := guarded hguard_in
  set d34 := H (absorbKey t4 34#u8 fin)
  have hpin34 : pin3H H (absorbKey t4 34#u8 fin) = d34 :=
    pin3H_absorbKey H t4 34#u8 fin (by omega) (by omega)
  have hd34_eq : d34_dig = value d34 :=
    (ht.lookup hd34_lk).trans (congrArg value hpin34)
  subst hd34_eq
  have hab34 : absorbed t (script log) 34 = value d34 := by
    unfold absorbed absorbPos
    rw [ht.output_eq hOrd.1, hin34, hpin34]
  unfold squeezeRow at hsq34
  simp only [↓reduceIte] at hsq34
  obtain ⟨hst35_eq, hblk_lk⟩ := scanBlocks_traceSound ht (stops.scan.val + 1) d34 st35 hsq34
  simp only [pin3H_afterBlocks, pin3H_suffix_p] at hst35_eq hblk_lk
  have htrunc := truncated_eq_probeBlock ht hsq34
  simp only [pin3H_probeBlock] at htrunc
  let a0 := Array.repeat 21#usize 0#u32
  have ok0 : Good a0 0#usize := by simp [Good, seen]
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
      simp only [seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at hSp
      let j : Fin 8 := ⟨p - 1, by omega⟩
      obtain ⟨Sj, hSj, hSj_card⟩ := hMin.scanBefore j (by change p - 1 < stops.scan.val; omega)
      rw [hab34, htrunc] at hSj
      have hmap := partial_scan_prefix_map (k := 8 * j.val + 7) (by omega) H (stops.scan.val + 1) d34
      rw [hSj, Option.map_some] at hmap
      have heq_rw : readWords (8 * j.val + 7) (outputs H (stops.scan.val + 1) d34) ∅ =
          readWords (8 * (p - 1) + 7) (outputs H p d34) ∅ :=
        houtputs_eq (stops.scan.val + 1) p (8 * (p - 1) + 7) (by omega) (by omega) (by omega)
      rw [heq_rw, hSp, Option.some.injEq] at hmap
      have hcard_eq : (Sj.map lineIndex).card = Sp.card := congrArg Finset.card hmap.symm
      rw [Finset.card_map, hSp_card] at hcard_eq
      omega
    · obtain ⟨Sp, hSp, hSp_card⟩ := hbef stops.scan.val (by omega)
      simp only [seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at hSp
      obtain ⟨Ss, hSs, hSs_card⟩ := hMin.scanAt (by omega)
      rw [hab34, htrunc] at hSs
      have hmap := partial_scan_prefix_map (k := 8 * stops.scan.val + 7) (by omega) H (stops.scan.val + 1) d34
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
  have hmap64 := partial_scan_prefix_map (k := 64) (by decide) H (stops.scan.val + 1) d34
  have hqs' : Partial.scan 64
      (fun i : Fin 64 => Partial.unpack (fun j : Fin 8 => probeBlock H (stops.scan.val + 1) d34 j.val) ⟨i.val, i.isLt⟩)
      ∅ = some qs.val := hqs
  rw [hqs', Option.map_some, ← hp_eq] at hmap64
  simp only [seen, UScalar.ofNatCore_val_eq, List.take_zero, List.toFinset_nil] at rset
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
  -- Exact ordered agreement with `ord = OnlineV2.ordOf t log (r.w .queries)` via `line_scan_ordered`.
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
      scanState_traceSound ht (stops.scan.val + 1) d34 st35 hsq34 j.val (by omega),
      pin3H_afterBlocks]
    exact hblk_lk j.val hj
  have rord' : scanList 64 (fun i : Fin 64 => (outputs H (stops.scan.val + 1) d34)[i.val]?) [] =
      some (seen u 21#usize) := by
    rw [← hp_eq]
    simpa only [scanWordsL, seen, UScalar.ofNatCore_val_eq, List.take_zero] using rord
  obtain ⟨L, hscanL, hmapL⟩ :=
    line_scan_ordered H (stops.scan.val + 1) d34 (seen u 21#usize) rord'
      (probe bF t (script log .queries 0).pos .queries (0 : Fin 1)) hprobe_rec
  have hL_toFinset : L.toFinset = (r.w .queries).val := by
    have h1 := scanList_nodup_toFinset 64 _ [] L List.nodup_nil hscanL
    exact Option.some.inj (h1.2.symm.trans hq_exec)
  refine ⟨u, afterBlocks H (stops.scan.val + 1) d34, hq_run, hst35_eq.symm, g, fun j => ?_⟩
  have hL_len : L.length = 21 := by
    have hm := congrArg List.length hmapL
    rw [List.length_map, seen_len_good g] at hm
    exact hm
  have hord_j : indexOrd D m r.w ord j = L[j.val]'(by omega) := by
    unfold indexOrd ord OnlineV2.ordOf
    exact scanOrderOrDefault_eq_list _ (r.w .queries) L hscanL hL_toFinset j
  rw [hord_j]
  have hget : (L.map lineIndex)[j.val]'(by rw [List.length_map]; omega) =
      (seen u 21#usize)[j.val]'(by rw [seen_len_good g]; exact j.isLt) := by
    simp [hmapL]
  rw [List.getElem_map] at hget
  have hseen : (seen u 21#usize)[j.val]'(by rw [seen_len_good g]; exact j.isLt) = at21 u j := by
    simp [seen, at21]
  rw [hseen] at hget
  exact (congrArg UScalar.val hget).symm

/-! ### 3. Totality & value of `batch_parts_and_horner_g_commuted` -/

private theorem dense_push_canon (d : DenseDot) {x y : Quintic} (cx : CanonF x) (cy : CanonF y) :
    ∃ d', DenseDot.push d x y = Result.ok d' := by
  obtain ⟨r, er, _⟩ := raw_product x y cx cy
  let s0 := limb d.sums 0; let s1 := limb d.sums 1; let s2 := limb d.sums 2
  let s3 := limb d.sums 3; let s4 := limb d.sums 4
  let w0 := U64.wrapping_add s0 (limb r 0)
  let w1 := U64.wrapping_add s1 (limb r 1)
  let w2 := U64.wrapping_add s2 (limb r 2)
  let w3 := U64.wrapping_add s3 (limb r 3)
  let w4 := U64.wrapping_add s4 (limb r 4)
  have heta : d.sums = five s0 s1 s2 s3 s4 := (expand_five d.sums).symm
  refine ⟨⟨five w0 w1 w2 w3 w4⟩, ?_⟩
  simp only [DenseDot.push, er, bind_ok, bind_lift, idx0, idx1, idx2, idx3, idx4]
  rw [heta]
  simp [five, Array.update, Array.make, limb, s0, s1, s2, s3, s4, w0, w1, w2, w3, w4]

private theorem batch_loop1_total (g : BatchValues) (h : Columns)
    (cg : ∀ i < 30, ∃ z, g.val[i]? = some z ∧ CanonG z)
    (ch : ∀ i < 30, ∃ q, h.val[i]? = some q ∧ CanonF q)
    (dot : DenseDot) (j : Usize) (le : j.val ≤ 30) :
    ∃ dot', batch_parts_and_horner_g_commuted_loop1 g h dot j = Result.ok dot' := by
  generalize e : 30 - j.val = n
  induction n generalizing dot j with
  | zero =>
    have stop : j.val = 30 := by omega
    refine ⟨dot, ?_⟩
    rw [batch_parts_and_horner_g_commuted_loop1, loop]
    simp only [batch_parts_and_horner_g_commuted_loop1.body, COLS,
      show ¬j < 30#usize from Nat.not_lt.mpr stop.ge, ↓reduceIte, bind_ok]
  | succ n ih =>
    have lt : j.val < 30 := by omega
    obtain ⟨gv, egv, cgv⟩ := cg j.val lt
    obtain ⟨qv, eqv, cqv⟩ := ch j.val lt
    have ig : Array.index_usize g j = Result.ok gv := by simp [Array.index_usize, egv]
    have ih' : Array.index_usize h j = Result.ok qv := by simp [Array.index_usize, eqv]
    obtain ⟨dot1, edot1⟩ := dense_push_canon dot cgv.1 cqv
    have hstep : batch_parts_and_horner_g_commuted_loop1.body g h dot j =
        Result.ok (.cont (dot1, inc j)) := by
      simp only [batch_parts_and_horner_g_commuted_loop1.body, COLS,
        show j < 30#usize from lt, ↓reduceIte, ig, ih', edot1, bind_lift, bind_ok, inc]
    have hnext : (inc j).val = j.val + 1 := next_val j 30#usize lt
    obtain ⟨dot', edot'⟩ := ih dot1 (inc j) (by omega) (by omega)
    refine ⟨dot', ?_⟩
    rw [batch_parts_and_horner_g_commuted_loop1, loop]
    simp only [hstep, bind_ok]; exact edot'

private theorem batch_loop2_total (g : BatchValues) (h : Columns)
    (cg : ∀ i < 30, ∃ z, g.val[i]? = some z ∧ CanonG z)
    (ch : ∀ i < 30, ∃ q, h.val[i]? = some q ∧ CanonF q)
    (dot : DenseDot) (j : Usize) (le : j.val ≤ 30) :
    ∃ dot', batch_parts_and_horner_g_commuted_loop2 g h dot j = Result.ok dot' := by
  generalize e : 30 - j.val = n
  induction n generalizing dot j with
  | zero =>
    have stop : j.val = 30 := by omega
    refine ⟨dot, ?_⟩
    rw [batch_parts_and_horner_g_commuted_loop2, loop]
    simp only [batch_parts_and_horner_g_commuted_loop2.body, COLS,
      show ¬j < 30#usize from Nat.not_lt.mpr stop.ge, ↓reduceIte, bind_ok]
  | succ n ih =>
    have lt : j.val < 30 := by omega
    obtain ⟨gv, egv, cgv⟩ := cg j.val lt
    obtain ⟨qv, eqv, cqv⟩ := ch j.val lt
    have ig : Array.index_usize g j = Result.ok gv := by simp [Array.index_usize, egv]
    have ih' : Array.index_usize h j = Result.ok qv := by simp [Array.index_usize, eqv]
    obtain ⟨dot1, edot1⟩ := dense_push_canon dot cgv.2 cqv
    have hstep : batch_parts_and_horner_g_commuted_loop2.body g h dot j =
        Result.ok (.cont (dot1, inc j)) := by
      simp only [batch_parts_and_horner_g_commuted_loop2.body, COLS,
        show j < 30#usize from lt, ↓reduceIte, ig, ih', edot1, bind_lift, bind_ok, inc]
    have hnext : (inc j).val = j.val + 1 := next_val j 30#usize lt
    obtain ⟨dot', edot'⟩ := ih dot1 (inc j) (by omega) (by omega)
    refine ⟨dot', ?_⟩
    rw [batch_parts_and_horner_g_commuted_loop2, loop]
    simp only [hstep, bind_ok]; exact edot'

/-- Full totality, canonicality, and value refinement of `batch_parts_and_horner_g_commuted`. -/
theorem batch_parts_and_horner_g_commuted_total {data ood : Slice U8} {values : alloc.vec.Vec Quintic}
    {g : BatchValues} {inactive : Decic} {k : Quintic}
    (decoded : Decoded data 120 values) (good : wordsOK (bytes ood.val) 1800)
    (cg : ∀ a ∈ g.val, CanonG a) (ck : CanonF k) (ci : CanonG inactive)
    (gVal : Fin 29 → G)
    (hgVal : ∀ j : Fin 29, ∃ gv, g.val[j.val + 1]? = some gv ∧ CanonG gv ∧ gVal j = absG gv) :
    ∃ z, batch_parts_and_horner_g_commuted g (alloc.vec.Vec.deref values) ood inactive k =
      Result.ok z ∧ CanonG z ∧
      absG z = absG inactive +
        algebraMap F G (absF k) *
          (algebraMap F G (columnValue (bytes data.val) (bytes ood.val) (absF k) 0) +
            ∑ j : Fin 29, gVal j *
              algebraMap F G (columnValue (bytes data.val) (bytes ood.val) (absF k) (j.val + 1))) := by
  obtain ⟨b, eb, _, hb⟩ := build_multiplier k ck
  obtain ⟨out, eout, cols⟩ := columns_run decoded good hb (Array.repeat 30#usize Quintic.ZERO)
    0#usize (by decide) (by simp [ColumnsOK])
  have cg_idx : ∀ i < 30, ∃ gv, g.val[i]? = some gv ∧ CanonG gv := by
    intro i hi
    have hlt : i < g.val.length := by rw [g.property]; exact hi
    exact ⟨g.val[i], List.getElem?_eq_getElem hlt, cg _ (List.getElem_mem hlt)⟩
  have ch_idx : ∀ i < 30, ∃ q, out.val[i]? = some q ∧ CanonF q := by
    intro i hi; obtain ⟨q, eq, cq, _⟩ := cols i hi; exact ⟨q, eq, cq⟩
  let dot0 : DenseDot := ⟨Array.repeat 5#usize 0#u64⟩
  have edot0 : DenseDot.new = Result.ok dot0 := rfl
  obtain ⟨dotLo, edotLo⟩ := batch_loop1_total g out cg_idx ch_idx dot0 1#usize (by decide)
  obtain ⟨qLo, eqLo, cqLo, _⟩ := dense_finish dotLo
  obtain ⟨h0, eh0, ch0, _⟩ := cols 0 (by decide)
  have ih0 : Array.index_usize out 0#usize = Result.ok h0 := by
    simpa [Array.index_usize] using eh0
  obtain ⟨lo, elo, clo, _⟩ := f_add qLo h0 cqLo ch0
  obtain ⟨dotHi, edotHi⟩ := batch_loop2_total g out cg_idx ch_idx dot0 1#usize (by decide)
  obtain ⟨hi, ehi, chi, _⟩ := dense_finish dotHi
  obtain ⟨z, ez, cz, _⟩ := g_scale_add ⟨lo, hi⟩ inactive k ⟨clo, chi⟩ ci ck
  have hrun : batch_parts_and_horner_g_commuted g (alloc.vec.Vec.deref values) ood inactive k =
      Result.ok z := by
    simp only [batch_parts_and_horner_g_commuted, eb, eout, edot0, edotLo, eqLo, ih0, elo,
      edotHi, ehi, Decic.new, ez, bind_ok]
  exact ⟨z, hrun, cz, batch_parts_value decoded good cg ck ci gVal hgVal hrun⟩

/-! ### 4. Stage 1b reverse theorem (`PreparedF5W24.from_proof_with_slices`) -/

/-- Complete postcondition of Stage 1b (`PreparedF5W24.from_proof_with_slices`) consumed by
Stages 2 (`RevRelations`), 3 (`RevFinal`), and 4 (`RevMerkle`). -/
structure PreparedRevSpec {Q : ℕ} (D : Geometry M F G) (H : Bytes → Block)
    (t : Exchange.Trace) {l : List (Fin Q)} (log : Run.Recorded t bF l)
    (success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome)
    (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops) (z : RO.Digest)
    (p : PreparedF5W24) (g1 : BatchValues) : Prop where
  roots : ∃ r0 r1 : Block, p.roots.val = [r0, r1] ∧
    bytes r0.val = slice x 16 32 ∧ bytes r1.val = slice x 73 32
  g_canon : ∀ a ∈ g1.val, CanonG a
  g_zero : g1.val[0]? = some Decic.ONE
  g_vals : let r := Online.attempt bF D (v2Packing D) t log success leaves
    ∀ j : Fin 29, ∃ gv, g1.val[j.val + 1]? = some gv ∧ CanonG gv ∧
      (r.w .affineBatch : Coeff G) j = absG gv
  kappa_canon : CanonF p.kappa
  kappa_val : let r := Online.attempt bF D (v2Packing D) t log success leaves
    absF p.kappa = r.w .kappa
  alpha_pair : let r := Online.attempt bF D (v2Packing D) t log success leaves
    ∃ u v, p.alpha.val = [u, v] ∧ CanonG u ∧ CanonG v ∧
      absG u = r.w .fold₀ ∧ absG v = r.w .fold₁
  rho_canon : CanonF p.rho
  rho_val : let r := Online.attempt bF D (v2Packing D) t log success leaves
    absF p.rho = r.w .residual
  queries_good : Good p.queries 21#usize
  queries_ord : let r := Online.attempt bF D (v2Packing D) t log success leaves
    let ord := OnlineV2.ordOf t log (r.w .queries)
    ∀ j : Fin 21, (at21 p.queries j).val = (Exchange.line (indexOrd D m r.w ord j)).val
  point_alpha : let r := Online.attempt bF D (v2Packing D) t log success leaves
    ∀ j : Fin 10, ∃ q, p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (r.w .masked : Fin 10 → F) j
  z_pts : let r := Online.attempt bF D (v2Packing D) t log success leaves
    ∃ u v w, p.z = triple u v w ∧
      onCircle ((v2Packing D .ood).symm (r.w .ood) (0 : Fin 3)).val u ∧
      onCircle ((v2Packing D .ood).symm (r.w .ood) (1 : Fin 3)).val v ∧
      onCircle ((v2Packing D .ood).symm (r.w .ood) (2 : Fin 3)).val w
  claim_canon : CanonG p.claim
  claim_val : let r := Online.attempt bF D (v2Packing D) t log success leaves
    absG p.claim = firstClaim D (packet D t r)
  state_cont : (List.range' 49 7).foldlM (step t (script log) (Pin3Wire.swapMagic x) claims stops) (value p.state) = some z

private theorem try_from_copy_32 (s : Slice U8) (hlen : s.val.length = 32) :
    ∃ a : Block,
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s = Result.ok (.Ok a) ∧
      bytes a.val = bytes s.val := by
  have hl : s.length = (32#usize).val := by simpa [Slice.length] using hlen
  refine ⟨Array.from s.val hl, ?_, by simp⟩
  unfold core.array.TryFromArrayCopySlice.try_from
  rw [dite_eq_left hl]

private theorem row27_r27_len_calc :
    Usize.wrapping_sub 8024#usize
      (Usize.wrapping_add 5#usize (Usize.wrapping_mul (Usize.wrapping_mul 4#usize COLS) F_BYTES)) =
    5619#usize := row27_start

private theorem step_ordinary_frame {H : Bytes → Block} {t : Exchange.Trace}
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

set_option maxHeartbeats 800000 in
/-- Stage 1b reverse theorem: `PreparedF5W24.from_proof_with_slices` succeeds on any accepted
model run satisfying `StopsMinimal`, `InputBytesMatch`, `StatementValid`, `StatementMatch`,
`Reservation 120#usize`, `DropScratchRawOk`, and `SliceAsChunks`. -/
theorem from_proof_with_slices_rev {Q : ℕ} {D : Geometry M F G} {layout : Layout M F G Bytes}
    (hEmb : D.e = algebraMap F G)
    (H : Bytes → Block) (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin3H H) t)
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
    (ok : parseProof t (script log) (Pin3Wire.swapMagic (bytes b.val)) claims stops (publicBytes pay env) = some z)
    (hMin : StopsMinimal bF t (script log) stops)
    (s : SolanaDigest)
    (hSem : let r := Online.attempt bF D (v2Packing D) t log success leaves
            let c := Sequential.claim D layout t r
            IOP.Chain (fun i => (c.messages.semantic i).val) (r.w .masked) c.messages.total
              (terminal D (Payment.Pin3.completeAir pay.toStatement D) m r.w c.messages.answers))
    (hDist : let r := Online.attempt bF D (v2Packing D) t log success leaves
             let pts := points D m r.w
             pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2) :
    ∃ p g1,
      PreparedF5W24.from_proof_with_slices sha pub o b s (Array.repeat 30#usize Decic.ZERO) =
        Result.ok (.Ok p, g1) ∧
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
  -- Slice `sem_prefix`, `r27`, roots, `ood_bytes`, `inactive`, `round0`, `folded_and_r1`, `final_message`.
  obtain ⟨sem, esem, hsem_len, hsem_bytes⟩ :=
    region b 16#usize 8040#usize 8024 (by decide) (by simp; omega)
  obtain ⟨alpha, vals, eread, halpha, hvals_len, hvals_at⟩ :=
    read_state_f5_with_slices_rev (layout := layout) H h ht hInput hValid hStmt hRes120 hDrop
      hChunks hOrd hUniq ok sem hsem_len hsem_bytes s hSem
  obtain ⟨r27, er27, hr27_len, hr27_bytes⟩ := row27_from_sem_prefix hsem_len hsem_bytes
  -- Unpack `parseProof_semState` to get rows 27 and 30..35 and 49..55!
  obtain ⟨_, _, _, hab27, st30, hstep27, hfold_rest⟩ := parseProof_semState ht hOrd ok
  rw [List.foldlM_append] at hfold_rest
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold_rest
  obtain ⟨st49, hfold30, hcont49⟩ := hfold_rest
  change ([30, 31, 32, 33, 34, 35] : List ℕ).foldlM
    (step t (script log) (Pin3Wire.swapMagic x) claims stops) st30 = some st49 at hfold30
  simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hfold30
  obtain ⟨st31, hstep30, st32, hstep31, st33, hstep32, st34, hstep33, st35, hstep34, st49', hstep35, rfl⟩ := hfold30
  -- Stage 1b.1: `sample_ood_f_simul`
  obtain ⟨uOod, vOod, wOod, seed, esamp, hseed_st30, huOod, hvOod, hwOod⟩ :=
    sample_ood_f_simul_rev (D := D) (success := success) (leaves := leaves) h ht hOrd hUniq ok
      hMin.valid hDist (semState H x (publicBytes pay env) 27) r27 s hr27_bytes hab27 st30 hstep27
  -- Stage 1b.2: extract root arrays `a` (`[0..32)`) and `a1` (`[57..89)`) from `sem`.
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
  obtain ⟨a0, ea0, ha0_bytes⟩ := try_from_copy_32 s0 hs0_len
  obtain ⟨s1, es1, hs1_len, hs1_bytes⟩ :=
    region sem 57#usize 89#usize 32 (by decide) (by simp; omega)
  have hs1_x : bytes s1.val = slice x 73 32 := by
    rw [hs1_bytes, hsem_bytes]
    unfold slice
    rw [List.drop_take, List.drop_drop, List.take_take]
    rfl
  obtain ⟨a1, ea1, ha1_bytes⟩ := try_from_copy_32 s1 hs1_len
  -- Stage 1b.3: slice proof regions `ood_bytes`, `s2` (inactive), `round0`, `folded_and_r1`, `final_message`.
  obtain ⟨ood_bytes, eood, hood_len, hood_bytes⟩ :=
    region b 8040#usize 9840#usize 1800 (by decide) (by simp; omega)
  obtain ⟨s2, es2, hs2_len, hs2_bytes⟩ :=
    region b 9840#usize 9880#usize 40 (by decide) (by simp; omega)
  have hs2_ok : wordsOK (bytes s2.val) 40 := by
    rw [hs2_bytes]
    have h := (parseProof_frame_ok ok (r := 31) (by decide) rfl).2.2 (by decide)
    simpa [Sequential.pieces, x, Pin3Wire.swapMagic_slice_ge7 (bytes b.val) 9840 40 (by decide)] using h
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
    -- Stage 1b.4: `TranscriptF5.new`
    have enew : TranscriptF5.new sha s seed .S2 = Result.ok ⟨H (seedKey seed), s⟩ :=
      reseed_call H h seed s
    let t0 : State := ⟨H (seedKey seed), s⟩
    -- Stage 1b.5: row 30 (`sample_affine_g`)
    have hfr30 : frameBytes (Pin3Wire.swapMagic x) claims 30 = some (frame 30#u8 ood_bytes) := by
      have hok30 := parseProof_frame_ok ok (r := 30) (by decide) rfl
      unfold frameBytes
      simp only [show shape 30 = some ([], 1800) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left hok30]
      unfold frame
      simp only [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 8040 1800 (by decide), hood_bytes, hood_len]; rfl
    obtain ⟨g1, eg1, hpref30⟩ := V2.Refine.affine H h t0 ood_bytes (by omega)
    set d30 := H (absorbKey t0 30#u8 ood_bytes)
    obtain ⟨hst31_eq, hab30⟩ := step_ordinary_frame ht hOrd.1 30 (by decide) (by decide)
      t0 30#u8 ood_bytes st31 hfr30 (by rw [← hseed_st30] at hstep30; exact hstep30)
    rw [pin3H_absorbKey H t0 30#u8 ood_bytes (by omega) (by omega), pin3H_suffix_p] at hst31_eq
    rw [pin3H_absorbKey H t0 30#u8 ood_bytes (by omega) (by omega)] at hab30
    have hab30' : absorbed t (script log) 30 = value d30 := hab30
    -- Connect `g1` to `r.w .affineBatch` via `probe_affine_traceSound`.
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
      rw [pin3H_affineKey_p] at p0 p1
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
      rw [haff, hr0, hr1, vgv, weight, ite_eq_right (by omega), pairedCoin]
    -- Stage 1b.6: row 31 (`scalar_f` → `kappa`)
    let t1 : State := { t0 with state := H (suffix d30 2) }
    have hfr31 : frameBytes (Pin3Wire.swapMagic x) claims 31 = some (frame 31#u8 s2) := by
      have hok31 := parseProof_frame_ok ok (r := 31) (by decide) rfl
      unfold frameBytes
      simp only [show shape 31 = some ([], 40) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left hok31]
      unfold frame
      simp only [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 9840 40 (by decide), hs2_bytes, hs2_len]; rfl
    obtain ⟨kap, hret31, ckap, vkap⟩ := V2.Refine.scalar_log H h t1 31#u8 s2 (by omega)
    have ekap : TranscriptF5.scalar_f sha t1 31#u8 s2 false =
        Result.ok (kap, { t1 with state := H (suffix (H (absorbKey t1 31#u8 s2)) 2) }) := by
      have := hret31.1
      rw [Observed.back_TranscriptF5_scalar_f] at this
      exact this
    set d31 := H (absorbKey t1 31#u8 s2)
    obtain ⟨hst32_eq, hab31⟩ := step_ordinary_frame ht hOrd.1 31 (by decide) (by decide)
      t1 31#u8 s2 st32 hfr31 (by rw [hst31_eq] at hstep31; exact hstep31)
    rw [pin3H_absorbKey H t1 31#u8 s2 (by omega) (by omega), pin3H_suffix_p] at hst32_eq
    rw [pin3H_absorbKey H t1 31#u8 s2 (by omega) (by omega)] at hab31
    have hkap_val : absF kap = r.w .kappa := by
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      obtain ⟨y, hy, ry⟩ := exec.groups .kappa (by decide) (by decide) (0 : Fin 1)
      have hp := probe_ordinary_traceSound ht hOrd hUniq ok
        (⟨by decide, by decide, by decide, by decide, by decide⟩ : Single .kappa) (0 : Fin 1) (0 : Fin 1) rfl hab31
      rw [pin3H_suffix_p] at hp
      have ey : y = value (H (suffix d31 1)) := Option.some.inj (hy.symm.trans hp)
      rw [ey] at ry
      exact vkap.trans (by rw [ordinaryCoin, ← reduce_basis]; exact ry)
    -- Stage 1b.7: row 32 (`scalar_g` → `alpha0`)
    let t2 : State := { t1 with state := H (suffix d31 2) }
    have hfr32 : frameBytes (Pin3Wire.swapMagic x) claims 32 = some (frame 32#u8 round0) := by
      have hok32 := parseProof_frame_ok ok (r := 32) (by decide) rfl
      unfold frameBytes
      simp only [show shape 32 = some ([], 240) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left hok32]
      unfold frame
      simp only [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 9880 240 (by decide), hround0_bytes, hround0_len]; rfl
    obtain ⟨alpha0, ealpha0, calpha0, valpha0⟩ := V2.Refine.fold_pair H h t2 32#u8 round0 (by omega)
    set d32 := H (absorbKey t2 32#u8 round0)
    obtain ⟨hst33_eq, hab32⟩ := step_ordinary_frame ht hOrd.1 32 (by decide) (by decide)
      t2 32#u8 round0 st33 hfr32 (by rw [hst32_eq] at hstep32; exact hstep32)
    rw [pin3H_absorbKey H t2 32#u8 round0 (by omega) (by omega), pin3H_suffix_p] at hst33_eq
    rw [pin3H_absorbKey H t2 32#u8 round0 (by omega) (by omega)] at hab32
    have halpha0_val : absG alpha0 = r.w .fold₀ := by
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      have hstream := exec.groups .fold₀ (by decide) (by decide)
      obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
      obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
      have p0 := probe_fold_traceSound ht hOrd hUniq ok (Or.inl rfl) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab32
      have p1 := probe_fold_traceSound ht hOrd hUniq ok (Or.inl rfl) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab32
      rw [pin3H_drawKey] at p0 p1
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
    -- Stage 1b.8: row 33 (`scalar_g` → `alpha1`)
    let t3 : State := { t2 with state := H (suffix d32 2) }
    have hfr33 : frameBytes (Pin3Wire.swapMagic x) claims 33 = some (frame 33#u8 folded_and_r1) := by
      have hok33 := parseProof_frame_ok ok (r := 33) (by decide) rfl
      unfold frameBytes
      simp only [show shape 33 = some ([], 272) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left (by exact hok33)]
      unfold frame
      simp only [Sequential.pieces, Pin3Wire.swapMagic_slice_ge7 x 10120 272 (by decide), hf1_bytes, hf1_len]; rfl
    obtain ⟨alpha1, ealpha1, calpha1, valpha1⟩ := V2.Refine.fold_pair H h t3 33#u8 folded_and_r1 (by omega)
    set d33 := H (absorbKey t3 33#u8 folded_and_r1)
    obtain ⟨hst34_eq, hab33⟩ := step_ordinary_frame ht hOrd.1 33 (by decide) (by decide)
      t3 33#u8 folded_and_r1 st34 hfr33 (by rw [hst33_eq] at hstep33; exact hstep33)
    rw [pin3H_absorbKey H t3 33#u8 folded_and_r1 (by omega) (by omega), pin3H_suffix_p] at hst34_eq
    rw [pin3H_absorbKey H t3 33#u8 folded_and_r1 (by omega) (by omega)] at hab33
    have halpha1_val : absG alpha1 = r.w .fold₁ := by
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      have hstream := exec.groups .fold₁ (by decide) (by decide)
      obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
      obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
      have p0 := probe_fold_traceSound ht hOrd hUniq ok (Or.inr rfl) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab33
      have p1 := probe_fold_traceSound ht hOrd hUniq ok (Or.inr rfl) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab33
      rw [pin3H_drawKey] at p0 p1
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
    -- Stage 1b.9: row 34 (`TranscriptF5.queries`)
    let t4 : State := { t3 with state := H (suffix d33 2) }
    obtain ⟨q, st35_blk, equeries, hst35_eq, hq_good, hq_ord⟩ :=
      queries_rev (D := D) (success := success) (leaves := leaves) h ht hOrd hUniq ok hMin
        t4 final_msg hfin_len hfin_bytes st35 (by rw [hst34_eq] at hstep34; exact hstep34)
    -- Stage 1b.10: row 35 (`scalar_f` → `rho`)
    let t5 : State := { t4 with state := st35_blk }
    let s4 : Slice U8 := Array.to_slice (Std.Array.empty U8)
    have hfr35 : frameBytes (Pin3Wire.swapMagic x) claims 35 = some (frame 35#u8 s4) := by
      have hok35 := parseProof_frame_ok ok (r := 35) (by decide) rfl
      unfold frameBytes
      simp only [show shape 35 = some ([], 0) from rfl, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left hok35]
      unfold frame
      simp only [Sequential.pieces, slice, List.take_zero, s4, Array.val_to_slice,
        Std.Array.empty, bytes]
      rfl
    obtain ⟨rhoVal, hret35, crho, vrho⟩ := V2.Refine.scalar_log H h t5 35#u8 s4 (by simp [s4])
    have erho : TranscriptF5.scalar_f sha t5 35#u8 s4 false =
        Result.ok (rhoVal, { t5 with state := H (suffix (H (absorbKey t5 35#u8 s4)) 2) }) := by
      have := hret35.1
      rw [Observed.back_TranscriptF5_scalar_f] at this
      exact this
    set d35 := H (absorbKey t5 35#u8 s4)
    obtain ⟨hst49_eq, hab35⟩ := step_ordinary_frame ht hOrd.1 35 (by decide) (by decide)
      t5 35#u8 s4 st49' hfr35 (by rw [← hst35_eq] at hstep35; exact hstep35)
    rw [pin3H_absorbKey H t5 35#u8 s4 (by simp [s4]) (by simp [s4]), pin3H_suffix_p] at hst49_eq
    rw [pin3H_absorbKey H t5 35#u8 s4 (by simp [s4]) (by simp [s4])] at hab35
    have hrho_val : absF rhoVal = r.w .residual := by
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      obtain ⟨y, hy, ry⟩ := exec.groups .residual (by decide) (by decide) (0 : Fin 1)
      have hp := probe_ordinary_traceSound ht hOrd hUniq ok
        (⟨by decide, by decide, by decide, by decide, by decide⟩ : Single .residual) (0 : Fin 1) (0 : Fin 1) rfl hab35
      rw [pin3H_suffix_p] at hp
      have ey : y = value (H (suffix d35 1)) := Option.some.inj (hy.symm.trans hp)
      rw [ey] at ry
      exact vrho.trans (by rw [ordinaryCoin, ← reduce_basis]; exact ry)
    -- Stage 1b.11: `batch_parts_and_horner_g_commuted` → `claim`
    obtain ⟨data27, _, hdata27_len, hdata27_bytes⟩ :=
      region b 5640#usize 8040#usize 2400 (by decide) (by simp; omega)
    have hdec27 : Decoded data27 120 vals := by
      refine ⟨hvals_len, fun i hi => ?_⟩
      obtain ⟨qv, hqv, cqv, vqv⟩ := hvals_at ⟨i, hi⟩
      refine ⟨qv, hqv, cqv, vqv.trans ?_⟩
      rw [hdata27_bytes]
      rfl
    have hood_ok : wordsOK (bytes ood_bytes.val) 1800 := ood_canonical hwire eood
    obtain ⟨claimVal, eclaim, cclaim, vclaim⟩ :=
      batch_parts_and_horner_g_commuted_total hdec27 hood_ok hg1_canon ckap hc_inact
        (fun j : Fin 29 => (r.w .affineBatch : Coeff G) j) hg1_vals
    have hclaim_eq : absG claimVal = firstClaim D (packet D t r) := by
      rw [vclaim, firstClaim_eq_commuted hEmb (packet D t r), hv_inact, hkap_val,
        hdata27_bytes, hood_bytes]
      have hb27 : (packet D t r).body .ood 0 = slice x 5640 2400 := by
        have h1 := boundBody t (script log) (Pin3Wire.swapMagic x) claims stops (publicBytes pay env) z ok 27
          [3] 2400 (by decide) rfl (by decide)
        rw [Pin3Wire.pieces_swapMagic] at h1
        change bodies t (script log) .ood 0 = Sequential.pieces x claims 27 2400 at h1
        rw [show (packet D t r).body .ood 0 = bodies t (script log) .ood 0 from rfl, h1]
        rfl
      have hb30 : (packet D t r).body .affineBatch 0 = slice x 8040 1800 := by
        have h1 := boundBody t (script log) (Pin3Wire.swapMagic x) claims stops (publicBytes pay env) z ok 30 [] 1800
          (by decide) rfl (by decide)
        rw [Pin3Wire.pieces_swapMagic] at h1; exact h1
      have hb31 : (packet D t r).body .kappa 0 = slice x 9840 40 := by
        have h1 := boundBody t (script log) (Pin3Wire.swapMagic x) claims stops (publicBytes pay env) z ok 31 [] 40
          (by decide) rfl (by decide)
        rw [Pin3Wire.pieces_swapMagic] at h1; exact h1
      rw [hb27, hb30, hb31]
      simp only [UScalar.ofNatCore_val_eq, x]
      rfl
    -- Assemble `PreparedF5W24.from_proof_with_slices`!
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
    · have esamp' : sample_ood_f_simul sha (semState H (bytes b.val) (publicBytes pay env) 27) r27 s =
          Result.ok (some (triple uOod vOod wOod, seed)) := esamp
      unfold PreparedF5W24.from_proof_with_slices
      simp only [hoff_sem, hsize_sem, hsem_end, esem, eread,
        core.result.Result.Insts.CoreOpsTry.branch, row27_r27_len_calc, er27, esamp',
        es0, ea0, core.result.Result.unwrap, es1, ea1,
        ood_start, hoff_inact, eood, round0_start, es2, eo1,
        folded_start, eround0, final_start, ef1, openings_start, efin,
        enew, eg1, ekap, ealpha0, ealpha1, equeries, erho, eclaim,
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

#print axioms onCircle_inj
#print axioms sample_ood_f_simul_rev
#print axioms words_loop_stop_spec
#print axioms blocks_loop_exact
#print axioms queries_rev
#print axioms batch_parts_and_horner_g_commuted_total
#print axioms from_proof_with_slices_rev
end
end V2.Refine.Rev
