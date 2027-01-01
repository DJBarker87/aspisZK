import complete9.RevPrepNK9
import rev.RevFinal
import rev.RevMerkle

/-!
# V2-PIN-8 Reverse Refinement: Stage 3 (`final_sumcheck_checks_f5`) and Stage 4 (`merged_merkle_f5`)

Ports Stage 3 (`RevFinal.lean`) and Stage 4 (`RevMerkle.lean`) onto `AspisV2Pin8`
(`a99cc563`), `Pin8Wire.pin8H`, and `Payment.NKCopy.completeAirNK` (809 inactive rows via
`VerifierBlocksNK.at_table_g_nk_refines`).
-/

namespace V2.Complete9.RevNK
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open V2.NKRefine.VerifierLeaf V2.NKRefine.VerifierBlocks V2.NKRefine.Pin8Wire
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "m" => Record.excluded
local notation "bF" => basisF

/-! ### 1. Stage 3 (`final_sumcheck_checks_f5`) reverse refinement on `AspisV2Pin8` -/

private theorem wordsOK_take_drop_nk {bs : Bytes} {m' n : ℕ}
    (h : wordsOK bs (4 * m' + 4 * n)) :
    wordsOK (bs.take (4 * m')) (4 * m') ∧ wordsOK (bs.drop (4 * m')) (4 * n) := by
  have hlen := h.1
  constructor
  · refine ⟨by rw [List.length_take]; omega, fun i hi => ?_⟩
    have htk : bs.take (4 * m') = slice bs 0 (4 * m') := by simp [slice]
    rw [htk, slice_word bs 0 (4 * m') (4 * i) (by omega), Nat.zero_add]
    exact h.2 i (by omega)
  · refine ⟨by rw [List.length_drop]; omega, fun i hi => ?_⟩
    have hdp : bs.drop (4 * m') = slice bs (4 * m') (4 * n) := by
      simp [slice, List.take_of_length_le (show (bs.drop (4 * m')).length ≤ 4 * n by rw [List.length_drop]; omega)]
    rw [hdp, slice_word bs (4 * m') (4 * n) (4 * i) (by omega)]
    have hidx : 4 * m' + 4 * i = 4 * (m' + i) := by omega
    rw [hidx]
    exact h.2 (m' + i) (by omega)

private theorem wordsOK_implies_wellFormed_nk (y : Bytes) (h : wordsOK y 80) : WellFormed y := by
  have h1 := wordsOK_take_drop_nk (m' := 10) (n := 10) h
  have h2 := wordsOK_take_drop_nk (m' := 5) (n := 5) h1.1
  have h3 := wordsOK_take_drop_nk (m' := 5) (n := 5) h1.2
  exact ⟨⟨h1.1.1, h2.1, h2.2⟩, ⟨h1.2.1, h3.1, h3.2⟩⟩

private theorem absorbed_of_input_nk {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) (hsz : t.length = Q) {b : Script Q} {r : ℕ} {key : Bytes}
    (hin : input t (absorbPos b r) = key) : absorbed t b r = value (H key) := by
  unfold absorbed
  rw [ht.output_eq hsz, hin]

private theorem pin8H_roundKey (H : Bytes → Block) (st : State) (i : ℕ) (part : Bytes)
    (hlen : part.length = 80) :
    pin8H H (roundKey st i part) = H (roundKey st i part) := by
  have hlen_k : (roundKey st i part).length = 118 := by
    simp only [roundKey, List.length_append, octets, List.length_ofFn, List.length_cons,
      List.length_nil, hlen]; decide
  exact pin8H_of_len_ne H (by omega)

private theorem foldlM_range_step_nk {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound (pin8H H) t) (hsz : t.length = Q)
    {b : Script Q} {x claims : Bytes} {stops : Stops}
    (n i : ℕ) (hi : i + n = 6) (st : State) (z : RO.Digest) (v0 : G)
    (hcert : ∀ j < 6, WellFormed (certPart x j))
    (hfold : (List.range' (50 + i) n).foldlM (step t b x claims stops)
      (value st.state) = some z) :
    let m' := readFinal H (slice x 64472 480) n i st v0
    m'.result.isSome ∧
    m'.coins.length = n ∧
    ∀ k (hk : k < n),
      ∃ dk : Block,
        absorbed t b (50 + i + k) = value dk ∧
        m'.coins[k]? = some (ordinaryCoin H dk) := by
  induction n generalizing i st v0 with
  | zero =>
    refine ⟨by simp [readFinal], by simp [readFinal], fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
    have hilt : i < 6 := by omega
    rw [List.range'_succ, List.foldlM_cons] at hfold
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
    obtain ⟨next, hstep, hrest⟩ := hfold
    obtain ⟨f, hf, hin, _, hnext⟩ := step_ordinary_traceSound ht (by omega : 50 + i ≠ 27)
      (by omega : 50 + i ≠ 34) hstep
    have hwf : WellFormed (certPart x i) := hcert i hilt
    have hfr := certificate_frame x claims i hilt hwf
    rw [hfr, Option.some.injEq] at hf
    subst hf
    let d0 := H (roundKey st i (certPart x i))
    have hkey : octets (value st.state) ++ ([0, (210 + i).toUInt8] ++ le32 80 ++ certPart x i) =
        roundKey st i (certPart x i) := rfl
    have hpin_rk : pin8H H (roundKey st i (certPart x i)) = d0 :=
      pin8H_roundKey H st i (certPart x i) (by
        have h1 := hwf.1.1; have h2 := hwf.2.1
        simp only [List.length_take, List.length_drop] at h1 h2; omega)
    have hnext' : next = value (H (suffix d0 2)) := by
      rw [hnext, hkey, hpin_rk, pin8H_suffix]
    have hab0 : absorbed t b (50 + i) = value d0 := by
      rw [absorbed_of_input_nk ht hsz (hin.trans hkey), hpin_rk]
    subst hnext'
    have h50 : 50 + i + 1 = 50 + (i + 1) := by omega
    rw [h50] at hrest
    obtain ⟨hres_t, hlen_t, hcoins_t⟩ := ih (i + 1) (by omega)
      { st with state := H (suffix d0 2) } (evaluate (certPart x i) v0 (ordinaryCoin H d0)) hrest
    have hpart : slice (slice x 64472 480) (80 * i) 80 = certPart x i := rfl
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · simpa [readFinal, hpart, hwf, d0] using hres_t
    · simpa [readFinal, hpart, hwf, d0] using hlen_t
    · cases k with
      | zero =>
        refine ⟨d0, hab0, ?_⟩
        simp [readFinal, hpart, hwf, d0]
      | succ k =>
        obtain ⟨dk, habk, hck⟩ := hcoins_t k (by omega)
        refine ⟨dk, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using habk, ?_⟩
        simpa [readFinal, hpart, hwf, d0] using hck

private theorem residualOrd_eval_eq_nk (D : Geometry M F G) (w : Coins D m)
    (ord : Fin 21 ≃ ↥(w .queries : Sample).val) (v : Line₁ → G) :
    (residualOrd D m w ord v).eval (rho D m w) =
      ∑ i : Fin 21, (rho D m w) ^ i.val * v (indexOrd D m w ord i) := by
  unfold residualOrd
  rw [Polynomial.ofFn_eq_sum_monomial, ← Polynomial.coe_evalRingHom, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]

private theorem lastWeightOrd_eval_split_nk (D : Geometry M F G) (pay : Payment.Public)
    (w : Coins D m) (ord : Fin 21 ≃ ↥(w .queries : Sample).val) :
    (Payment.NKCopy.completeAirNK pay.toStatement D).finalEval
        (lastWeightOrd D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ord) (lastPoint D m w) =
      Cube.evaluate 6 (folded D (Payment.NKCopy.completeAirNK pay.toStatement D) m w) (lastPoint D m w) +
      D.e (w .finalBatch) *
        Cube.evaluate 6 (queryOrd D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ord) (lastPoint D m w) := by
  change Cube.evaluate 6
      (folded D (Payment.NKCopy.completeAirNK pay.toStatement D) m w +
        D.e (w .finalBatch) • queryOrd D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ord)
      (lastPoint D m w) = _
  rw [cube_evaluate_add 6, cube_evaluate_smul 6]

theorem cube_evaluate_folded_nk_eq_rev {D : Geometry M F G} (hEmb : D.e = algebraMap F G)
    (hCircle : CircleBasisMatch D) (pay : Payment.Public) (w : Coins D m) :
    let pts : V2.ZK.Concrete.Points := ⟨w .masked, 0, 0, 0, 0, 0, 0⟩
    let ood := points D m w
    let ts : Fin 3 → F := fun k => match k.val with | 0 => ood.1 | 1 => ood.2.1 | _ => ood.2.2
    let rVal : ℕ → F := fun i => if hi : i < 6 then (w .finalRounds : Fin 6 → F) ⟨i, hi⟩ else 0
    let a0 : G := w .fold₀
    let a1 : G := w .fold₁
    let kap : F := w .kappa
    Cube.evaluate 6 (folded D (Payment.NKCopy.completeAirNK pay.toStatement D) m w) (lastPoint D m w) =
      (4 : G)⁻¹ * (4 : G)⁻¹ *
      ∑ t : Fin 64, algebraMap F G (eqProd rVal 6 t.val) *
        ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
          ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
            algebraMap F G (
              (if Payment.inactiveNK (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
              kap ^ 1 * V2.ZK.Concrete.weights pts 0 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 2 * V2.ZK.Concrete.weights pts 1 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 3 * V2.ZK.Concrete.weights pts 2 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
              kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
              kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)) := by
  intro pts ood ts rVal a0 a1 kap
  rw [cube_evaluate_eq_sum]
  have heq_map : ∀ t : Fin 64,
      eqProd (fun k => if h : k < 6 then lastPoint D m w ⟨k, h⟩ else 0) 6 t.val =
      algebraMap F G (eqProd rVal 6 t.val) := by
    intro t
    rw [eqProd_map]
    apply eqProd_congr
    · intro k hk; simp only [rVal, lastPoint, hEmb, dite_eq_left hk]
    · intro _ _; rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [heq_map t]
  have hwt : ∀ v u : Lane,
      weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, v), u) =
      algebraMap F G (
        (if Payment.inactiveNK (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
        kap ^ 1 * V2.ZK.Concrete.weights pts 0 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 2 * V2.ZK.Concrete.weights pts 1 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 3 * V2.ZK.Concrete.weights pts 2 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
        kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
        kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)) := by
    intro v u
    dsimp only [pts, ood, ts]
    have hC : ∀ (t0 : F) (i : IOP.Row),
        Payment.oodWeight D t0 i = algebraMap F G (circleOodWeight t0 (Payment.number i).val) := by
      intro t0 i; rw [hCircle t0 i, hEmb]
    rw [weights, combined, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Polynomial.eval_monomial, Fin.cons_zero, Fin.cons_succ, Payment.NKCopy.completeAirNK,
      Payment.pointWeights, hC, number_val_eq, hEmb,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Nat.reduceAdd, ↓reduceIte,
      Nat.reduceLT, Nat.reduceEqDiff, pow_zero, pow_one, mul_one]
    simp only [map_add, map_mul, map_pow]
    split_ifs <;> simp only [map_one, map_zero] <;> ring
  have hfold_val : IOP.folded D (Payment.NKCopy.completeAirNK pay.toStatement D) m w t =
      (4 : G)⁻¹ * (4 : G)⁻¹ *
      ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
        ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
          weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, v), u) := by
    unfold IOP.folded dual
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.reduceSub, Nat.reduceMod, pow_zero, pow_one, one_mul, div_eq_mul_inv]
    change (((weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 0), 0) +
        a0 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 0), 3) +
        a0 ^ 2 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 0), 2) +
        a0 ^ 3 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 0), 1)) * (4 : G)⁻¹) +
      a1 * ((weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 3), 0) +
        a0 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 3), 3) +
        a0 ^ 2 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 3), 2) +
        a0 ^ 3 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 3), 1)) * (4 : G)⁻¹) +
      a1 ^ 2 * ((weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 2), 0) +
        a0 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 2), 3) +
        a0 ^ 2 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 2), 2) +
        a0 ^ 3 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 2), 1)) * (4 : G)⁻¹) +
      a1 ^ 3 * ((weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 1), 0) +
        a0 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 1), 3) +
        a0 ^ 2 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 1), 2) +
        a0 ^ 3 * weights D (Payment.NKCopy.completeAirNK pay.toStatement D) m w ((t, 1), 1)) * (4 : G)⁻¹)) * (4 : G)⁻¹ = _
    ring
  rw [hfold_val]
  simp_rw [hwt]
  ring

theorem final_sumcheck_checks_f5_nk_rev_core {Q : ℕ} {D : Geometry M F G}
    {layout : Layout M F G Bytes}
    (hEmb : D.e = algebraMap F G) (hBasis : QueryBasisMatch D) (hCircle : CircleBasisMatch D)
    (H : Bytes → Block) (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin8H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes} {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) (bytes b.val) claims stops (publicBytes pay env) = some z)
    (hRes64 : Reservation 64#usize) (hRes60 : Reservation 60#usize)
    (hSlice : SliceContents) (hMap : ArrayMapWiden) (hMapF : ArrayMapFactor)
    {p : PreparedF5W24} {g1 : BatchValues}
    (hPrep : PreparedRevSpec D H t log success leaves (bytes b.val) claims stops z p g1)
    {T : Messages M F G} {msg : Slice U8} {claim rhs : Decic}
    {geo : QueryGeometryF5} {cert : Slice U8} {w : Weights} {root : Block}
    (hRel : RelationsRevSpec D T t log success leaves b p g1 msg claim rhs geo cert w root)
    (hFinalEq : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      T.final = c.messages.final)
    (hClaims0 : let r := Online.attempt bF D (v2Packing D) t log success leaves
      readG claims 0 = secondOut D m T r.w)
    (hClaims1 : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let ord := OnlineV2.ordOf t log (r.w .queries)
      readG claims 1 = queryClaimOrd D m T r.w ord)
    (hCert : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      T.certificate = c.messages.certificate)
    (hFinalCheck : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let ord := OnlineV2.ordOf t log (r.w .queries)
      let A := Payment.NKCopy.completeAirNK pay.toStatement D
      Chain (fun i => (T.certificate i).val)
        (lastPoint D m r.w)
        (lastClaimOrd D m T r.w ord)
        (A.finalEval T.final (lastPoint D m r.w) *
          A.finalEval (lastWeightOrd D A m r.w ord) (lastPoint D m r.w)))
    (s : SolanaDigest) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5
      sha p msg claim rhs geo cert s w = Result.ok (.Ok ()) := by
  let x := bytes b.val
  let r := Online.attempt bF D (v2Packing D) t log success leaves
  let c := Sequential.claim D layout t r
  let ord := OnlineV2.ordOf t log (r.w .queries)
  let lines : Fin 21 → Line₁ := indexOrd D m r.w ord
  let A := Payment.NKCopy.completeAirNK pay.toStatement D
  dsimp only at hFinalEq hClaims0 hClaims1 hCert hFinalCheck
  have hsz : t.length = Q := hOrd.1
  have hwire : wireChecks x := parseProof_implies_wireChecks ok
  have hclaims_ok : wordsOK claims 80 := by
    have h := (parseProof_frame_ok ok (r := 49) (tag := ([] : Bytes)) (n := 80) (by decide) rfl).2.2
      (by decide)
    simpa [Sequential.pieces] using h
  obtain ⟨data, edata, hdata_bytes⟩ := claims_bytes_eq hRel.claim_canon hRel.rhs_canon hclaims_ok
    (hClaims0.trans hRel.claim_val.symm) (hClaims1.trans hRel.rhs_val.symm)
  have hcont := hPrep.state_cont
  have hrange : List.range' 49 7 = 49 :: List.range' 50 6 := rfl
  rw [hrange, List.foldlM_cons] at hcont
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcont
  obtain ⟨st49_dig, hstep49, hcont50⟩ := hcont
  let st0 : State := { state := p.state, hash := s }
  obtain ⟨f49, hf49, hin49, _, hst49⟩ := step_ordinary_traceSound ht (by decide : 49 ≠ 27)
    (by decide : 49 ≠ 34) hstep49
  have hfr49 : frameBytes x claims 49 = some (frame ROW_CLAIMS (Array.to_slice data)) := by
    have hlen_d : (Array.to_slice data).val.length = 80 := by simp
    have hok49 := parseProof_frame_ok ok (r := 49) (tag := ([] : Bytes)) (n := 80) (by decide) rfl
    have h49_pieces : Sequential.pieces x claims 49 80 = claims := by simp [Sequential.pieces]
    unfold frameBytes
    simp only [show shape 49 = some (([] : Bytes), 80) from rfl, Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left hok49, h49_pieces]
    unfold Refine.frame
    rw [hlen_d, Array.val_to_slice, hdata_bytes, List.nil_append]
    first | rfl | (simp only [ROW_CLAIMS]; rfl) | decide
  change frameBytes x claims 49 = some f49 at hf49
  rw [hfr49, Option.some.injEq] at hf49
  subst hf49
  let d49 := H (absorbKey st0 ROW_CLAIMS (Array.to_slice data))
  have hkey49 : octets (value p.state) ++ frame ROW_CLAIMS (Array.to_slice data) =
      absorbKey st0 ROW_CLAIMS (Array.to_slice data) := rfl
  have hpin49 : pin8H H (absorbKey st0 ROW_CLAIMS (Array.to_slice data)) = d49 := by
    have hlen49 : (absorbKey st0 ROW_CLAIMS (Array.to_slice data)).length = 118 := by
      simp only [absorbKey, Refine.frame, octets, Refine.bytes, le32, List.length_append, List.length_ofFn,
        List.length_cons, List.length_nil, List.length_map, Array.val_to_slice, data.property]
      decide
    exact pin8H_of_len_ne H (by omega)
  have hst49' : st49_dig = value (H (suffix d49 2)) := by
    rw [hst49, hkey49, hpin49, pin8H_suffix]
  have hab49 : absorbed t (script log) 49 = value d49 := by
    unfold absorbed absorbPos
    rw [ht.output_eq hsz, hin49, hkey49, hpin49]
  subst hst49'
  obtain ⟨coin, ⟨ecoin_obs, _⟩, ccoin, vcoin⟩ :=
    scalar_log H h st0 ROW_CLAIMS (Array.to_slice data) (by simp)
  rw [Observed.back_TranscriptF5_scalar_f] at ecoin_obs
  have hcoin_val : absF coin = r.w .finalBatch := by
    have exec := Online.execution bF D (v2Packing D) t log success leaves
    obtain ⟨y, hy, ry⟩ := exec.groups .finalBatch (by decide) (by decide) (0 : Fin 1)
    have hp := probe_ordinary_traceSound ht hOrd hUniq ok
      (⟨by decide, by decide, by decide, by decide, by decide⟩ : Single .finalBatch)
      (0 : Fin 1) (0 : Fin 1) rfl hab49
    rw [pin8H_suffix] at hp
    have ey : y = value (H (suffix d49 1)) := Option.some.inj (hy.symm.trans hp)
    rw [ey] at ry
    exact vcoin.trans (by rw [ordinaryCoin, ← reduce_basis]; exact ry)
  obtain ⟨prod_rhs, eprod_rhs, cprod_rhs, vprod_rhs⟩ := scale_g rhs coin hRel.rhs_canon ccoin
  obtain ⟨b0, eb0, cb0, vb0⟩ := g_add claim prod_rhs hRel.claim_canon cprod_rhs
  have vb0_eq : absG b0 = lastClaimOrd D m T r.w ord := by
    rw [vb0, vprod_rhs, hRel.claim_val, hRel.rhs_val, hcoin_val]
    unfold lastClaimOrd
    rw [hEmb, mul_comm (queryClaimOrd D m T r.w ord)]
  have hcert_wf : ∀ j < 6, WellFormed (certPart x j) := by
    intro j hj
    have hmem : 50 + j ∈ rows := by interval_cases j <;> decide
    have hsh : shape (50 + j) = some ([], 80) := by interval_cases j <;> decide
    have hok_j := (parseProof_frame_ok ok hmem hsh).2.2 (by omega)
    have hp_j : Sequential.pieces x claims (50 + j) 80 = certPart x j := by
      interval_cases j <;>
        simp [Sequential.pieces, certPart, slice, List.drop_take, List.drop_drop, List.take_take]
    rw [ite_eq_right (by omega : 50 + j ≠ 33), hp_j] at hok_j
    exact wordsOK_implies_wellFormed_nk (certPart x j) hok_j
  let t50 : State := { st0 with state := H (suffix d49 2) }
  obtain ⟨hres_fin, hlen_fin, hcoins_fin⟩ :=
    foldlM_range_step_nk ht hsz 6 0 rfl t50 z (absG b0) hcert_wf hcont50
  obtain ⟨out, eout, hpost⟩ := final_rounds H h option_laws cert hRel.cert_len t50 b0 cb0
  rw [hRel.cert_bytes] at eout hpost
  cases out with
  | Err err =>
    have hnone : (readFinal H (slice x 64472 480) 6 0 t50 (absG b0)).result = none := hpost.2
    rw [hnone] at hres_fin
    simp at hres_fin
  | Ok p_fin =>
    obtain ⟨current, qs⟩ := p_fin
    obtain ⟨ccur, hres_cur, hqs_map, hqs_canon, _⟩ := hpost
    have hqs_c : ∀ i < 6, ∃ q, qs.val[i]? = some q ∧ CanonF q := by
      intro i hi
      have hlt : i < qs.val.length := by rw [qs.property]; exact hi
      exact ⟨qs.val[i], List.getElem?_eq_getElem hlt, hqs_canon _ (List.getElem_mem hlt)⟩
    have hqs_val : ∀ j : Fin 6, atCoin qs j = (r.w .finalRounds : Fin 6 → F) j := by
      intro j
      obtain ⟨dj, habj, hcj⟩ := hcoins_fin j.val j.isLt
      have exec := Online.execution bF D (v2Packing D) t log success leaves
      obtain ⟨u, hu, ru⟩ := exec.finalWords j
      have hs : Single .finalRounds := ⟨by decide, by decide, by decide, by decide, by decide⟩
      have hab' : absorbed t (script log) (ordinaryRow .finalRounds j.val) = value dj := by
        simpa [ordinaryRow] using habj
      have hp := probe_ordinary_traceSound ht hOrd hUniq ok hs j (0 : Fin 1) rfl hab'
      rw [pin8H_suffix] at hp
      have eu := Option.some.inj (hu.symm.trans hp)
      subst eu
      have hmap_j : (qs.val.map absF)[j.val]? = some (atCoin qs j) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [qs.property]; exact j.isLt)]; rfl
      rw [hqs_map] at hmap_j
      have heq := Option.some.inj (hmap_j.symm.trans hcj)
      rw [heq, ordinaryCoin, ← reduce_basis]
      exact ru
    have hcur_eq : absG current = runningG (bytes cert.val) (atCoin qs) (absG b0) 6 := by
      have eout' : final_rounds_g sha t50 cert b0 =
          Result.ok (.Ok (current, qs), (readFinal H (slice x 64472 480) 6 0 t50 (absG b0)).state) := eout
      exact (emitted_running H h option_laws cert hRel.cert_len t50 b0 current cb0 qs _ eout').2
    have hlastPt : lastPoint D m r.w = fun j => algebraMap F G (atCoin qs j) := by
      funext j
      change D.e ((r.w .finalRounds : Fin 6 → F) j) = _
      rw [hEmb, hqs_val j]
    have hpolys : (fun j : Fin 6 => quad ((packet D t r).body .finalRounds j.val)) =
        finalPolys (bytes cert.val) := by
      funext j
      rw [finalPolys, hRel.cert_bytes]
      exact congrArg quad (final_body ok j)
    have hcur_model : absG current =
        A.finalEval T.final (lastPoint D m r.w) *
          A.finalEval (lastWeightOrd D A m r.w ord) (lastPoint D m r.w) := by
      rw [hcur_eq, runningG, ← hpolys, ← hlastPt, vb0_eq]
      have hstart : startLast D (packet D t r) = lastClaimOrd D m T r.w ord := by
        have hcb : (packet D t r).body .finalBatch 0 = claims :=
          claimBytes t (script log) x claims stops (publicBytes pay env) z ok
        rw [startLast, hcb, hClaims0, hClaims1]
        rfl
      have hb := IOP.Sequential.boundaries (n := 5)
        (fun j : Fin 6 => quad ((packet D t r).body .finalRounds j.val))
        (lastPoint D m r.w) (lastClaimOrd D m T r.w ord)
      have hc : T.certificate = IOP.Sequential.sent
          (fun j : Fin 6 => quad ((packet D t r).body .finalRounds j.val))
          (lastPoint D m r.w) (lastClaimOrd D m T r.w ord) := by
        rw [hCert, ← hstart]
        rfl
      rw [hc] at hFinalCheck
      exact hb.last.symm.trans hFinalCheck.last
    obtain ⟨buf, digits, heq_tab⟩ := equality_tables_total hRes64 qs hqs_c
    obtain ⟨hlen_buf, hbuf_val, hdig⟩ := equality_tables_refines hRes64 qs hqs_c heq_tab
    obtain ⟨sdata, esdata, hsdata⟩ := hSlice buf
    have hlen_sd : sdata.len = 64#usize := by
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, hsdata] using hlen_buf
    let table : Array Quintic 64#usize := Array.from sdata.val (by rw [hsdata, hlen_buf]; rfl)
    have htry : core.array.TryFromSharedArraySlice.try_from 64#usize sdata =
        Result.ok (.Ok table) := by
      simp [core.array.TryFromSharedArraySlice.try_from, hlen_sd, table]
    have hmap_err : core.result.Result.map_err
        (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError sha)
        (.Ok table) () = Result.ok (.Ok table) := rfl
    have htab_val : ∀ i < 64, ∃ q, table.val[i]? = some q ∧ CanonF q ∧
        absF q = eqProd (fun k => if hk : k < 6 then atCoin qs ⟨k, hk⟩ else 0) 6 i := by
      intro i hi
      obtain ⟨q, eq_q, cq, rq⟩ := hbuf_val i hi
      refine ⟨q, by simpa [table, hsdata] using eq_q, cq, ?_⟩
      rw [rq]
      apply eqProd_congr
      · intro k hk
        have hlt : k < qs.val.length := by rw [qs.property]; exact hk
        simp only [hk, ↓reduceDIte, atCoin, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      · intro _ _; rfl
    have htab_c : ∀ i < 64, ∃ q, table.val[i]? = some q ∧ CanonF q := fun i hi => by
      obtain ⟨q, hq, cq, _⟩ := htab_val i hi; exact ⟨q, hq, cq⟩
    have hmsg_ok : wordsOK (bytes msg.val) 2560 := by
      rw [hRel.msg_bytes]
      have h1 := hwire.2.2
      have h2 := checked_window _ _ 60 2560 h1 (by decide)
      simpa [slice, List.drop_take, List.drop_drop, List.take_take] using h2
    obtain ⟨f, ef⟩ := final_message_at_g_total msg hmsg_ok table htab_c
    obtain ⟨cf, vf⟩ := final_message_at_g_refines msg hmsg_ok table (atCoin qs) htab_val ef
    have hbody34 : (packet D t r).body .queries 0 = bytes msg.val := by
      have hb34 := boundBody t (script log) x claims stops (publicBytes pay env) z ok 34
        [] 2560 (by decide) rfl (by decide)
      change bodies t (script log) .queries 0 = slice x 10392 2560 at hb34
      rw [show (packet D t r).body .queries 0 = bodies t (script log) .queries 0 from rfl, hb34,
        hRel.msg_bytes]
    have vf_model : absG f = A.finalEval T.final (lastPoint D m r.w) := by
      rw [hFinalEq]
      change absG f = Cube.evaluate 6 (Payload.decode ((packet D t r).body .queries 0)) (lastPoint D m r.w)
      rw [hbody34, hlastPt, vf]
    have halpha_c : ∀ i < 10, ∃ q, p.point_alpha.val[i]? = some q ∧ CanonF q := fun i hi => by
      obtain ⟨q, hq, cq, _⟩ := hPrep.point_alpha ⟨i, hi⟩; exact ⟨q, hq, cq⟩
    let ood := points D m r.w
    let ts : Fin 3 → F := fun k => match k.val with | 0 => ood.1 | 1 => ood.2.1 | _ => ood.2.2
    have hood : ∃ u v' w', p.z = triple u v' w' ∧
        onCircle (ts 0) u ∧ onCircle (ts 1) v' ∧ onCircle (ts 2) w' := by
      obtain ⟨u, v', w', hz, hu, hv', hw'⟩ := hPrep.z_pts
      have hts0 : ts 0 = ((v2Packing D .ood).symm (r.w .ood) (0 : Fin 3)).val := by
        change (r.w .ood).1.val = _
        have := (Equiv.apply_symm_apply (v2Packing D .ood) (r.w .ood)).symm
        exact congrArg (fun p => p.1.val) (this.trans (v2Packing_ood D _))
      have hts1 : ts 1 = ((v2Packing D .ood).symm (r.w .ood) (1 : Fin 3)).val := by
        change (r.w .ood).2.1.val = _
        have := (Equiv.apply_symm_apply (v2Packing D .ood) (r.w .ood)).symm
        exact congrArg (fun p => p.2.1.val) (this.trans (v2Packing_ood D _))
      have hts2 : ts 2 = ((v2Packing D .ood).symm (r.w .ood) (2 : Fin 3)).val := by
        change (r.w .ood).2.2.val = _
        have := (Equiv.apply_symm_apply (v2Packing D .ood) (r.w .ood)).symm
        exact congrArg (fun p => p.2.2.val) (this.trans (v2Packing_ood D _))
      exact ⟨u, v', w', hz, hts0 ▸ hu, hts1 ▸ hv', hts2 ▸ hw'⟩
    have hood' : ∀ k : Fin 3, ∃ pt, p.z.val[k.val]? = some pt ∧ onCircle (ts k) pt := by
      obtain ⟨u, v', w', hz, hu, hv', hw'⟩ := hood
      intro k
      fin_cases k
      · exact ⟨u, by rw [hz]; rfl, hu⟩
      · exact ⟨v', by rw [hz]; rfl, hv'⟩
      · exact ⟨w', by rw [hz]; rfl, hw'⟩
    obtain ⟨w_new, ew_new, _, hwf_new, hpts_new⟩ :=
      point_weights_new_refines hRes60 p.point_alpha p.z ts halpha_c hood'
    let rVal : ℕ → F := fun i => if hi : i < 6 then (r.w .finalRounds : Fin 6 → F) ⟨i, hi⟩ else 0
    have hr_match : ∀ i < 6, ∃ q, qs.val[i]? = some q ∧ CanonF q ∧ absF q = rVal i := by
      intro i hi
      obtain ⟨q, hq, cq⟩ := hqs_c i hi
      refine ⟨q, hq, cq, ?_⟩
      simp only [rVal, dite_eq_left hi, ← hqs_val ⟨i, hi⟩, atCoin]
      have hlt : i < qs.val.length := by rw [qs.property]; exact hi
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hq
      rw [hq]
    have hr_get : ∀ i < 6, (qs.val[i]?.map absF).getD 0 = rVal i := by
      intro i hi; obtain ⟨q, hq, _, vq⟩ := hr_match i hi; rw [hq, Option.map_some, Option.getD_some, vq]
    have htab_rVal : ∀ i < 64, ∃ q, table.val[i]? = some q ∧ CanonF q ∧ absF q = eqProd rVal 6 i := by
      intro i hi
      obtain ⟨q, hq, cq, vq⟩ := htab_val i hi
      refine ⟨q, hq, cq, ?_⟩
      rw [vq]; apply eqProd_congr
      · intro k hk; simp only [hk, ↓reduceDIte, rVal, hqs_val ⟨k, hk⟩]
      · intro _ _; rfl
    have hdig_rVal : ∀ d < 3, ∃ arr, digits.val[d]? = some arr ∧
        ∀ c' < 4, ∃ q, arr.val[c']? = some q ∧ CanonF q ∧ absF q = digitWeight rVal d c' := by
      intro d hd
      obtain ⟨arr, harr, hc'⟩ := hdig d hd
      refine ⟨arr, harr, fun c' hc'_lt => ?_⟩
      obtain ⟨q, hq, cq, vq⟩ := hc' c' hc'_lt
      refine ⟨q, hq, cq, ?_⟩
      rw [vq]; unfold digitWeight; dsimp only
      rw [hr_get (2 * d) (by omega), hr_get (2 * d + 1) (by omega)]
    have hpts_x : (fun i : Fin 10 => absF (p.point_alpha.val[i.val]?.getD Quintic.ZERO)) = r.w .masked := by
      funext i; obtain ⟨q, hq, _, vq⟩ := hPrep.point_alpha i; rw [hq, Option.getD_some, vq]
    have hpts_new' : ∀ j : Fin 3, ∃ pt, w_new.points.val[j.val]? = some pt ∧
        ∀ i : Fin 10, ∃ q, pt.val[i.val]? = some q ∧ CanonF q ∧
          absF q = V2.ZK.Concrete.shifted ⟨r.w .masked, 0, 0, 0, 0, 0, 0⟩ j.val i := by
      simpa only [hpts_x] using hpts_new
    obtain ⟨u_a, v_a, halpha_val, cu_a, cv_a, vu_a, vv_a⟩ := hPrep.alpha_pair
    obtain ⟨a, ea, ca, va⟩ := at_table_g_nk_refines hMapF w_new p.alpha p.kappa qs table digits
      ⟨r.w .masked, 0, 0, 0, 0, 0, 0⟩ ts rVal u_a v_a halpha_val cu_a cv_a hPrep.kappa_canon
      hr_match htab_rVal hdig_rVal hwf_new hpts_new'
    have va_model : absG a = Cube.evaluate 6 (IOP.folded D A m r.w) (lastPoint D m r.w) := by
      rw [cube_evaluate_folded_nk_eq_rev hEmb hCircle pay r.w, va, vu_a, vv_a, hPrep.kappa_val]
    have hw_c : ∀ i < 21, ∃ wi, w.val[i]? = some wi ∧ CanonF wi := fun i hi => by
      obtain ⟨wi, hwi, cwi, _⟩ := hRel.w_spec i hi; exact ⟨wi, hwi, cwi⟩
    obtain ⟨q, eq_q, cq, vq⟩ := query_weight_mle_pairs_refines hMap geo qs digits w
      x lines hRel.geo_vals hqs_c hdig hw_c
    have hrho : rho D m r.w = algebraMap F G (absF p.rho) := by
      change D.e (r.w .residual) = _; rw [hEmb, hPrep.rho_val]
    have vq_model : algebraMap F G (absF q) =
        Cube.evaluate 6 (queryOrd D A m r.w ord) (lastPoint D m r.w) := by
      have hq_vec : queryOrd D A m r.w ord =
          ∑ i : Fin 21, ((rho D m r.w) ^ i.val) •
            Payment.basisWeight D.last (D.nodes.z (lines i).1) := by
        funext tail
        simp only [queryOrd, residualOrd_eval_eq_nk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          A, Payment.NKCopy.completeAirNK, Payment.Pin3.air]
        apply Finset.sum_congr rfl; intro i _
        rw [mul_comm]
      rw [hq_vec, cube_evaluate_sum, vq, map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [cube_evaluate_smul]
      have hbw : Payment.basisWeight D.last (D.nodes.z (lines i).1) =
          bitProdTable 6 (fun k => algebraMap F G (algebraMap M F (iterDouble (k.val + 1) (divisor (lines i) 4)))) := by
        funext tail
        have := hBasis (lines i).1 tail
        have hd4 : divisor ((lines i).1, 0) 4 = divisor (lines i) 4 := rfl
        rwa [hd4] at this
      rw [hbw, cube_evaluate_bitProd, hlastPt]
      obtain ⟨wi, hwi, _, vwi⟩ := hRel.w_spec i.val i.isLt
      have hwi' : algebraMap F G (absF (w.val[i.val]?.getD Quintic.ZERO)) = (rho D m r.w) ^ i.val := by
        rw [hwi, Option.getD_some, vwi, map_pow, hrho]
      simp only [map_mul, map_prod, map_add, map_sub, map_one, hwi']
      ring
    obtain ⟨extra, eextra, cextra, vextra⟩ := f_mul q coin cq ccoin
    obtain ⟨combined, ecombined, ccombined, vcombined⟩ := add_f a extra ca cextra
    obtain ⟨prod, eprod, cprod, vprod⟩ := g_mul f combined cf ccombined
    have hprod_eq : prod = current := by
      apply absG_injective cprod ccur
      rw [vprod, vcombined, vextra, map_mul, vf_model, va_model, vq_model, hcur_model,
        lastWeightOrd_eval_split_nk D pay r.w ord, hEmb, hcoin_val]
      ring
    have hne : core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic prod current =
        Result.ok false :=
      (decic_test prod current).mpr hprod_eq
    have eout_unobs : final_rounds_g sha t50 cert b0 =
        Result.ok (.Ok (current, qs), (readFinal H (slice x 64472 480) 6 0 t50 (absG b0)).state) := eout
    have hres_st : TranscriptF5.resume sha s p.state = Result.ok st0 := rfl
    change TranscriptF5.scalar_f sha st0 ROW_CLAIMS (Array.to_slice data) false = Result.ok (coin, t50) at ecoin_obs
    have eprod_rhs_pin9 := (V2.NKRefine.FoldpinWeights.Decic_mul_f_eq_canon rhs coin
      (toPin9CanonG hRel.rhs_canon) (toPin9CanonF ccoin)).1.trans eprod_rhs
    have eb0_pin9 := (V2.NKRefine.FoldpinWeights.Decic_add_eq_canon claim prod_rhs
      (toPin9CanonG hRel.claim_canon) (toPin9CanonG cprod_rhs)).1.trans eb0
    have eout_pin9 := (V2.NKRefine.FoldpinVerifyHelpers.final_rounds_g_eq_canon sha t50 cert b0
      (toPin9CanonG cb0)).1.trans eout_unobs
    have hqs_canon : V2.NKRefine.FoldpinWeights.CanonArrF qs :=
      canonArrF_of_getElem qs fun i hi q hq => by
        obtain ⟨q', hq', cq'⟩ := hqs_c i hi; rw [hq] at hq'; cases hq'; exact cq'
    have heq_tab_pin9 := (V2.NKRefine.FoldpinVerifyHelpers.equality_tables_f5_eq_canon qs hqs_canon).1.trans heq_tab
    have htab_canon : V2.NKRefine.FoldpinWeights.CanonArrF table :=
      canonArrF_of_getElem table fun i hi q hq => by
        obtain ⟨q', hq', cq'⟩ := htab_c i hi; rw [hq] at hq'; cases hq'; exact cq'
    have hscan := ((wire_pass b).mpr hwire).2
    obtain ⟨_, ⟨w_i2, w_i3, w_s1, hw_i2, hw_i3, hw_s1, hw_c1⟩⟩ := canonical_scan_f5_words_ex_nk b hscan
    have hwi2_eq : w_i2 = 10152#usize := by rw [round1_start, Result.ok.injEq] at hw_i2; exact hw_i2.symm
    have hwi3_eq : w_i3 = 12952#usize := by rw [openings_start, Result.ok.injEq] at hw_i3; exact hw_i3.symm
    have hlen_b : b.val.length = 65372 := by simpa [x, Refine.bytes] using hwire.1.1
    obtain ⟨fin_s, efin_s, _, hfin_s_bytes⟩ := region b 10392#usize 12952#usize 2560 (by decide)
      (by rw [hlen_b]; decide)
    have hfin_s_can : V2.NKRefine.FoldpinVerifyCanon.WordsCanon fin_s :=
      wordsCanon_of_parent_range_nk hw_c1 hw_s1 efin_s
        (by rw [hwi2_eq]; decide) (by rw [hwi3_eq]) (by rw [hwi2_eq]; decide)
    have hmsg_canon : V2.NKRefine.FoldpinVerifyCanon.WordsCanon msg :=
      wordsCanon_of_bytes_eq_nk hfin_s_can (hfin_s_bytes.trans hRel.msg_bytes.symm)
    have ef_pin9 := (V2.NKRefine.FoldpinVerifyHelpers.final_message_at_g_eq_canon msg table
      hmsg_canon htab_canon).1.trans ef
    have halpha_canon : V2.NKRefine.FoldpinWeights.CanonArrF p.point_alpha :=
      canonArrF_of_getElem p.point_alpha fun i hi q hq => by
        obtain ⟨q', hq', cq'⟩ := halpha_c i hi; rw [hq] at hq'; cases hq'; exact cq'
    have hz_canon : V2.NKRefine.FoldpinWeights.AllP V2.NKRefine.FoldpinWeights.CanonQCP p.z.val := by
      obtain ⟨u, v', w', hz, hu, hv', hw'⟩ := hood
      rw [hz]
      exact V2.NKRefine.FoldpinWeights.array_make_allP 3#usize [u, v', w'] fun pt hpt => by
        simp at hpt; rcases hpt with rfl | rfl | rfl
        · exact ⟨toPin9CanonF hu.1, toPin9CanonF hu.2.1⟩
        · exact ⟨toPin9CanonF hv'.1, toPin9CanonF hv'.2.1⟩
        · exact ⟨toPin9CanonF hw'.1, toPin9CanonF hw'.2.1⟩
    have ew_new_pin9 := (V2.NKRefine.FoldpinWeights.PointWeightsF5W24_new_eq_canon
      p.point_alpha p.z halpha_canon hz_canon).1.trans ew_new
    have hw_canon : V2.NKRefine.FoldpinWeights.CanonArrF w :=
      canonArrF_of_getElem w fun i hi q hq => by
        obtain ⟨q', hq', cq'⟩ := hw_c i hi; rw [hq] at hq'; cases hq'; exact cq'
    have eq_q_pin9 := (V2.NKRefine.FoldpinVerifyHelpers.query_weight_mle_pairs_f5_eq_canon
      geo qs digits w hw_canon).1.trans eq_q
    have eextra_pin9 := (V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon q coin
      (toPin9CanonF cq) (toPin9CanonF ccoin)).1.trans eextra
    have ecombined_pin9 := (V2.NKRefine.FoldpinWeights.Decic_add_f_eq_canon a extra
      (toPin9CanonG ca) (toPin9CanonF cextra)).1.trans ecombined
    have eprod_pin9 := (V2.NKRefine.FoldpinWeights.Decic_mul_eq_canon f combined
      (toPin9CanonG cf) (toPin9CanonG ccombined)).1.trans eprod
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5
    simp only [
      eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_resume,
      eq_aspis_r1_cost_probe_f5w24_one_tx_claims_bytes_g,
      eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_f,
      eq_aspis_r1_cost_probe_f5w24_one_tx_ROW_CLAIMS,
      eq_aspis_r1_cost_probe_f5w24_one_tx_final_sumcheck_checks_f5_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError,
      eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic]
    simp only [hres_st, edata, bind_lift, ecoin_obs, eprod_rhs_pin9, eb0_pin9, eout_pin9,
      heq_tab_pin9, esdata, htry, hmap_err, ef_pin9, ew_new_pin9, ea, eq_q_pin9, eextra_pin9, ecombined_pin9, eprod_pin9, hne,
      core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry, bind_ok,
      Bool.false_eq_true, ↓reduceIte]

theorem final_sumcheck_checks_f5_nk_rev_v2 {Q : ℕ} (H : Bytes → Block) (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin8H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry (v2Packing v2Geometry) t log i).isSome}
    {leaves : Leaves Bytes} {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) (bytes b.val) claims stops (publicBytes pay env) = some z)
    (hRes64 : Reservation 64#usize) (hRes60 : Reservation 60#usize)
    (hSlice : SliceContents) (hMap : ArrayMapWiden) (hMapF : ArrayMapFactor)
    {p : PreparedF5W24} {g1 : BatchValues}
    (hPrep : PreparedRevSpec v2Geometry H t log success leaves (bytes b.val) claims stops z p g1)
    {msg : Slice U8} {claim rhs : Decic}
    {geo : QueryGeometryF5} {cert : Slice U8} {w : Weights} {root : Block}
    (hRel : let r := Online.attempt bF v2Geometry (v2Packing v2Geometry) t log success leaves
      let c := Sequential.claim v2Geometry v2Layout t r
      RelationsRevSpec v2Geometry (fillScaled v2Layout c.messages leaves) t log success leaves
        b p g1 msg claim rhs geo cert w root)
    (hClaims0 : let r := Online.attempt bF v2Geometry (v2Packing v2Geometry) t log success leaves
      let c := Sequential.claim v2Geometry v2Layout t r
      readG claims 0 = secondOut v2Geometry m (fillScaled v2Layout c.messages leaves) r.w)
    (hClaims1 : let r := Online.attempt bF v2Geometry (v2Packing v2Geometry) t log success leaves
      let c := Sequential.claim v2Geometry v2Layout t r
      let ord := OnlineV2.ordOf t log (r.w .queries)
      readG claims 1 = queryClaimOrd v2Geometry m (fillScaled v2Layout c.messages leaves) r.w ord)
    (hFinalCheck : let r := Online.attempt bF v2Geometry (v2Packing v2Geometry) t log success leaves
      let c := Sequential.claim v2Geometry v2Layout t r
      let ord := OnlineV2.ordOf t log (r.w .queries)
      let A := Payment.NKCopy.completeAirNK pay.toStatement v2Geometry
      let T := fillScaled v2Layout c.messages leaves
      Chain (fun j => (T.certificate j).val)
        (lastPoint v2Geometry m r.w)
        (lastClaimOrd v2Geometry m T r.w ord)
        (A.finalEval T.final (lastPoint v2Geometry m r.w) *
          A.finalEval (lastWeightOrd v2Geometry A m r.w ord) (lastPoint v2Geometry m r.w)))
    (s : SolanaDigest) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5
      sha p msg claim rhs geo cert s w = Result.ok (.Ok ()) :=
  final_sumcheck_checks_f5_nk_rev_core (layout := v2Layout) rfl v2Geometry_queryBasisMatch v2Geometry_circleBasisMatch
    H h ht hOrd hUniq ok hRes64 hRes60 hSlice hMap hMapF hPrep hRel rfl hClaims0 hClaims1
    rfl hFinalCheck s

/-! ### 2. Stage 4 (`merged_merkle_f5`) reverse refinement under `TraceSound (pin8H H) t` -/

theorem traceSound_of_pin8H_mapTrace8 {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound (pin8H H) t) : TraceSound H (mapTrace8 t) := by
  intro k v hp
  obtain ⟨⟨k0, v0⟩, hq, heq⟩ := List.mem_map.mp hp
  have hk : swapHeader8 k0 = k := congrArg Prod.fst heq
  have hv : v0 = v := congrArg Prod.snd heq
  subst hk; subst hv
  have hq' := ht k0 v0 hq
  exact hq'

theorem merge_mapTrace8 {t : Exchange.Trace} {u : Locations} {data : Fin 21 → Bytes}
    {root : Digest} {a : Layers} (h : Merge t u data root a) :
    Merge (mapTrace8 t) u data root a := by
  refine ⟨h.range, fun j => ?_, fun n hn i hi => ?_, h.top⟩
  · obtain ⟨hl, hmem⟩ := h.leaves j
    have hfix : swapHeader8 (data j) = data j := by
      rcases hl with ⟨h1, _⟩ | ⟨h2, _⟩ <;> exact swapHeader8_of_len_ne (by omega)
    refine ⟨hl, ?_⟩
    exact List.mem_map.mpr ⟨(data j, a 0 (u j)), hmem, by simp [hfix]⟩
  · have hmem := h.parents n hn i hi
    have hlen : (branch (a n (2 * i)) (a n (2 * i + 1))).length = 66 := by
      simp [branch, octets]
    have hfix : swapHeader8 (branch (a n (2 * i)) (a n (2 * i + 1))) =
        branch (a n (2 * i)) (a n (2 * i + 1)) :=
      swapHeader8_of_len_ne (by omega)
    exact List.mem_map.mpr ⟨(branch (a n (2 * i)) (a n (2 * i + 1)), a (n + 1) i), hmem, by simp [hfix]⟩

private theorem pair_complete_nk {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    {b : Slice U8} (len : 64472 ≤ b.val.length) {x : RowKeys} {p : Rows} {u : Locations}
    {a c : Layers} {r t : Block} {v w : Slice U8}
    (rows : LeafRows H true b x p u a c)
    (left : TreeData H u a r v) (right : TreeData H u c t w)
    (lv : v.val.length = 11104) (lw : w.val.length = 11104)
    (ev : sectionAt b 32440#usize 43544#usize = Result.ok v)
    (ew : sectionAt b 43544#usize 54648#usize = Result.ok w) :
    merged_tree_pair_f5 sha b x r t s = Result.ok (.Ok ()) := by
  obtain ⟨ix,buf,tmp,n,xs,tags,hn,hp,sp,pre,ord,fa,fc,_,run⟩ :=
    fill_leaves h s (by omega) r t rows 21 le_rfl
  obtain ⟨range,⟨pos,_⟩,_⟩ := bind_prefix pre u rows.index rows.small
  have safe : Safe (v,w) := ⟨lv.trans lw.symm,by
    change v.val.length + 32 < _; rw [lv,← UScalar.size_def]; exact UScalar.hSize 11136#usize⟩
  obtain ⟨ks,res,j,y,z,e,rep⟩ := pair_verdict_library H h s r t ix buf n (v,w) xs
    ⟨sp,ord,range,tags,hp (by decide),hn,safe,by change 32 ∣ v.val.length; rw [lv]; decide⟩
  have ok := report_success rep ord safe pos fa fc left (fun _ => right)
  subst res
  obtain ⟨i0,i1,i2,_⟩ := slot_addresses
  refine run.trans ?_
  unfold sectionAt at ev ew
  simp only [walk,↓reduceIte,merged_tree_pair_f5_loop]
  rw [loop]
  simp only [merged_tree_pair_f5_loop.body,keys_done,bind_ok,i0,i1,i2,ev,ew,e,Aeneas.Std.uncurry]

private theorem single_complete_nk {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    {b : Slice U8} (len : 64472 ≤ b.val.length) {x : RowKeys} {p : Rows} {u : Locations}
    {a : Layers} {r : Block} {v : Slice U8}
    (rows : LeafRows H false b x p u a a) (left : TreeData H u a r v)
    (lv : v.val.length = 9824) (ev : sectionAt b 54648#usize 64472#usize = Result.ok v) :
    merged_tree_f5 sha b x r 2#usize s = Result.ok (.Ok ()) := by
  obtain ⟨ix,buf,tmp,n,xs,tags,hn,hp,sp,pre,ord,fa,fc,_,run⟩ :=
    fill_leaves h s (by omega) r r rows 21 le_rfl
  obtain ⟨range,⟨pos,_⟩,_⟩ := bind_prefix pre u rows.index rows.small
  have safe : Safe (v,v) := ⟨rfl,by
    change v.val.length + 32 < _; rw [lv,← UScalar.size_def]; exact UScalar.hSize 9856#usize⟩
  obtain ⟨ks,res,j,y,e,rep⟩ := single_verdict_library H h s r ix buf n (v,v) xs
    ⟨sp,ord,range,tags,hp (by decide),hn,safe,by change 32 ∣ v.val.length; rw [lv]; decide⟩
  have ok := report_success rep ord safe pos fa fc left (fun _ => left)
  subst res
  obtain ⟨_,_,i2,i3⟩ := slot_addresses
  have next : Usize.wrapping_add 2#usize 1#usize = 3#usize := usize_wrapping_add_eq _ _ _ rfl
  refine run.trans ?_
  unfold sectionAt at ev
  simp only [walk,Bool.false_eq_true,↓reduceIte,merged_tree_f5_loop]
  rw [loop]
  simp only [merged_tree_f5_loop.body,keys_done,bind_ok,bind_lift,next,i2,i3,ev,e,Aeneas.Std.uncurry]

theorem merged_merkle_nk_rev {Q : ℕ} {D : Geometry M F G} {H : Bytes → Block} (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin8H H) t) {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes} {b : Slice U8} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    {p : PreparedF5W24} {g : BatchValues} {root : Block}
    (len : 64472 ≤ b.val.length)
    (prep : PreparedRevSpec D H t log success leaves (bytes b.val) claims stops z p g)
    (fold : bytes root.val = slice (bytes b.val) 10120 32)
    {a c v : Layers}
    (nodes : let r := Online.attempt bF D (v2Packing D) t log success leaves
      NodesOrd D t r (OnlineV2.ordOf t log (r.w .queries)) (bytes b.val) a c v)
    (s : SolanaDigest) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 sha b p root s = Result.ok (.Ok ()) := by
  rw [eq_aspis_r1_cost_probe_f5w24_one_tx_merged_merkle_f5]
  let r := Online.attempt bF D (v2Packing D) t log success leaves
  let ord := OnlineV2.ordOf t log (r.w .queries)
  let slot := (IOP.order (r.w .queries)).trans ord.symm
  obtain ⟨x,perm,ex,packed⟩ := merged_rows p.queries
  obtain ⟨y,ey,fy⟩ := fold_keys x 0#usize (by decide)
  let u : Locations := fun i => (at21 p.queries (perm i)).val
  let w : Locations := fun i => u i / 4
  have small (i) : u i < 2^21 := by
    unfold u; rw [prep.queries_ord]; exact Fin.isLt _
  have mono : Monotone u := by
    intro i j le
    have e := packed_sorted _ _ ex le
    change (at21 x i).val ≤ (at21 x j).val at e
    rw [packed,packed,packedRows,packedRows] at e
    unfold u; omega
  have unpack (i) : unpacked (at21 x i) (u i) (perm i).val ∧
      unpacked (at21 y i) (w i) (perm i).val := by
    have hu := small i
    have eq : (at21 x i).val = 256*u i + (perm i).val := packed i
    rw [fy,UScalar.ofNatCore_val_eq,ite_eq_right (Nat.not_lt_zero i.val)]
    exact ⟨unpack_code _ _ _ eq (by omega) (perm i).isLt,
      unpack_code _ (u i/4) _ (row_fold _ _ _ eq (by omega) (perm i).isLt) (by omega) (perm i).isLt⟩
  let order' := perm.trans slot.symm
  have eq (i) : slot (order' i) = perm i := slot.apply_symm_apply _
  have same (i) : IOP.index D m r.w (order' i) = indexOrd D m r.w ord (perm i) := by
    unfold indexOrd IOP.index
    exact congrArg Subtype.val (Equiv.apply_symm_apply (IOP.order (r.w .queries)) (ord (perm i)))
  have full (i) : u i = loc D r (order' i) := by
    rw [loc,same]; exact prep.queries_ord _
  have folded (i) : w i = foldedLoc D r (order' i) := by
    rw [foldedLoc,same]; unfold w u; rw [prep.queries_ord,folded_index]
  change NodesOrd D t r ord (bytes b.val) a c v at nodes
  have ht' : TraceSound H (mapTrace8 t) := traceSound_of_pin8H_mapTrace8 ht
  have ma : Merge (mapTrace8 t) u (leafA true b ∘ perm) (r.script .copy 0).root a :=
    merge_mapTrace8 (reindex (d := fun j => (openingsAt (bytes b.val) (slot j)).1) order' full
      (fun i => congrArg (fun j => (openingsAt (bytes b.val) j).1) (eq i).symm) nodes.first)
  have mc : Merge (mapTrace8 t) u (leafB b ∘ perm) (r.script .theta 0).root c :=
    merge_mapTrace8 (reindex (d := fun j => (openingsAt (bytes b.val) (slot j)).2.1) order' full
      (fun i => congrArg (fun j => (openingsAt (bytes b.val) j).2.1) (eq i).symm) nodes.second)
  have mv : Merge (mapTrace8 t) w (leafA false b ∘ perm) (r.script .fold₁ 0).root v :=
    merge_mapTrace8 (reindex (d := fun j => (openingsAt (bytes b.val) (slot j)).2.2) order' folded
      (fun i => congrArg (fun j => (openingsAt (bytes b.val) j).2.2) (eq i).symm) nodes.fold)
  obtain ⟨r0,r1,roots,e0,e1⟩ := prep.roots
  have root0 : rootAt p 0 = r0 := by rw [rootAt,roots]; rfl
  have root1 : rootAt p 1 = r1 := by rw [rootAt,roots]; rfl
  obtain ⟨sa,ea,la,ba⟩ := region b 32440#usize 43544#usize 11104 (by simp) (by simp; omega)
  obtain ⟨sc,ec,lc,bc⟩ := region b 43544#usize 54648#usize 11104 (by simp) (by simp; omega)
  obtain ⟨sv,ev,lv,bv⟩ := region b 54648#usize 64472#usize 9824 (by simp) (by simpa using len)
  have da := tree_data ht' ma (nodes.roots.1.trans e0.symm) ba
    (reindex_area order' full nodes.slots.1)
  have dc := tree_data ht' mc (nodes.roots.2.1.trans e1.symm) bc
    (reindex_area order' full nodes.slots.2.1)
  have dv := tree_data ht' mv (nodes.roots.2.2.trans fold.symm) bv
    (reindex_area order' folded nodes.slots.2.2)
  have pair := pair_complete_nk h s len (x := x) (p := perm)
    ⟨fun j => (unpack j).1.2,fun j => (unpack j).1.1,small,mono,
      fun j => ht' _ _ (ma.leaves j).2,fun _ j => ht' _ _ (mc.leaves j).2⟩ da dc la lc ea ec
  have single := single_complete_nk h s len (x := y) (p := perm)
    ⟨fun j => (unpack j).2.2,fun j => (unpack j).2.1,mv.range,
      fun _ _ le => Nat.div_le_div_right (mono le),fun j => ht' _ _ (mv.leaves j).2,by simp⟩ dv lv ev
  unfold openRange at ey
  simp only [merged_merkle_f5,ex,bind_ok,root_at p 0#usize (by simp),root_at p 1#usize (by simp),
    UScalar.ofNatCore_val_eq,QUERIES,ey,root0,root1,pair,single,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms final_sumcheck_checks_f5_nk_rev_v2
#print axioms merged_merkle_nk_rev
end
end V2.Complete9.RevNK
