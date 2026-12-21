import rev.RevRelations
import FinalMessage
import QueryWeightRefine
import FoldedWeightRefine
import FinalLog

/-!
# Stage 3 Reverse Refinement (`final_sumcheck_checks_f5`)

Proves the reverse direction of Stage 3 (`final_sumcheck_checks_f5 sha p msg claim rhs geo cert s w =
Result.ok (.Ok ())`) from `PreparedRevSpec`, `RelationsRevSpec`, and the final sumcheck equation
of `AcceptOrd` (at both concrete `(v2Geometry, v2Layout, fillScaled)` and general `(D, layout)`).
-/

namespace V2.Refine.Rev

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local notation "m" => Record.excluded
local notation "bF" => basisF

/-! ### 1. Canonical claims-byte uniqueness (`claims_bytes_g` equals `claims`) -/

private theorem le32_payload_word (w : Bytes) (hw : w.length = 4) :
    le32 (Payload.word w 0) = w := by
  match w, hw with
  | [b0, b1, b2, b3], _ =>
    have h0 : b0.toNat < 256 := b0.toNat_lt
    have h1 : b1.toNat < 256 := b1.toNat_lt
    have h2 : b2.toNat < 256 := b2.toNat_lt
    have h3 : b3.toNat < 256 := b3.toNat_lt
    unfold le32 Payload.word
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.zero_add,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
      simp only [UInt8.toNat_ofNat', Nat.toUInt8] <;> omega

private theorem modelF_readF_eq (bs : Bytes) (h : wordsOK bs 20) :
    modelF (readF bs 0) = bs := by
  have hlen : bs.length = 20 := h.1
  have hcoord : ∀ k : Fin 5, (Payload.quinticBasis (readF bs 0) k).val = Payload.word bs (4 * k.val) := by
    intro k
    unfold readF
    rw [Equiv.apply_symm_apply]
    simp only [Nat.mul_zero, Nat.zero_add, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (h.2 k.val (by omega))
  have hchunk (k : ℕ) (hk : k < 5) : le32 (Payload.word bs (4 * k)) = slice bs (4 * k) 4 := by
    have h4 : (slice bs (4 * k) 4).length = 4 := slice_length_le bs (4 * k) 4 (by omega)
    have hw : Payload.word (slice bs (4 * k) 4) 0 = Payload.word bs (4 * k) := by
      have := slice_word bs (4 * k) 4 0 (by decide)
      simpa using this
    rw [← hw]
    exact le32_payload_word (slice bs (4 * k) 4) h4
  unfold modelF
  simp only [hcoord 0, hcoord 1, hcoord 2, hcoord 3, hcoord 4,
    Fin.val_zero, Fin.val_one, show (2 : Fin 5).val = 2 by rfl,
    show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl]
  rw [hchunk 0 (by decide), hchunk 1 (by decide), hchunk 2 (by decide),
    hchunk 3 (by decide), hchunk 4 (by decide)]
  rw [slice_append_adjacent, slice_append_adjacent, slice_append_adjacent, slice_append_adjacent]
  simp [slice, hlen]

private theorem wordsOK_take_drop {bs : Bytes} {m' n : ℕ}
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

private theorem modelG_readG_eq (bs : Bytes) (h : wordsOK bs 40) :
    modelG (readG bs 0) = bs := by
  have hlen : bs.length = 40 := h.1
  have htd := wordsOK_take_drop (m' := 5) (n := 5) h
  have hlo_eq : readF (bs.take 20) 0 = readF bs 0 := by
    unfold readF; congr 1; funext i
    have htk : bs.take 20 = slice bs 0 20 := by simp [slice]
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [htk, slice_word bs 0 20 (4 * i.val) (by omega), Nat.zero_add]
  have hhi_eq : readF (bs.drop 20) 0 = readF bs 1 := by
    unfold readF; congr 1; funext i
    have hdp : bs.drop 20 = slice bs 20 20 := by
      simp [slice, List.take_of_length_le (show (bs.drop 20).length ≤ 20 by rw [List.length_drop]; omega)]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    rw [hdp, slice_word bs 20 20 (4 * i.val) (by omega)]
  have hrG : readG bs 0 =
      algebraMap F G (readF (bs.take 20) 0) +
        AdjoinRoot.root (quadratic F) * algebraMap F G (readF (bs.drop 20) 0) := by
    rw [readG_as_pair, hlo_eq, hhi_eq]
  have hlimbs : Payload.limbs (readG bs 0) = fun i : Fin 2 =>
      Payload.quinticBasis (if i = 0 then readF (bs.take 20) 0 else readF (bs.drop 20) 0) := by
    apply Payload.limbs.symm.injective
    rw [Equiv.symm_apply_apply, basis2, hrG]
    simp
  unfold modelG
  rw [hlimbs]
  simp only [↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide, Equiv.symm_apply_apply]
  rw [modelF_readF_eq (bs.take 20) htd.1, modelF_readF_eq (bs.drop 20) htd.2, List.take_append_drop]

/-- Canonical byte-encoding uniqueness for the 80-byte claims block:
`claims_bytes_g claim rhs` returns `data` whose bytes equal `claims` verbatim. -/
theorem claims_bytes_eq {claim rhs : Decic} {claims : Bytes}
    (hc : CanonG claim) (hr : CanonG rhs)
    (hok : wordsOK claims 80)
    (h0 : readG claims 0 = absG claim) (h1 : readG claims 1 = absG rhs) :
    ∃ data, claims_bytes_g claim rhs = Result.ok data ∧ bytes data.val = claims := by
  obtain ⟨data, edata, hdata⟩ := claims_encoding claim rhs
  refine ⟨data, edata, ?_⟩
  have htd := wordsOK_take_drop (m' := 10) (n := 10) hok
  have hr0 : readG (claims.take 40) 0 = absG claim := by
    rw [← h0, ← read_window claims 0]; simp [slice]
  have hr1 : readG (claims.drop 40) 0 = absG rhs := by
    rw [← h1, ← read_window claims 1]
    have hdp : claims.drop 40 = slice claims 40 40 := by
      simp [slice, List.take_of_length_le (show (claims.drop 40).length ≤ 40 by rw [List.length_drop, hok.1])]
    rw [hdp]
  have hmod_c : encPair claim = modelG (absG claim) := by
    obtain ⟨a, ea, va⟩ := g_encode claim
    obtain ⟨a', ea', va'⟩ := g_model_encode claim hc
    rw [ea, Result.ok.injEq] at ea'; subst a'
    exact va.symm.trans va'
  have hmod_r : encPair rhs = modelG (absG rhs) := by
    obtain ⟨a, ea, va⟩ := g_encode rhs
    obtain ⟨a', ea', va'⟩ := g_model_encode rhs hr
    rw [ea, Result.ok.injEq] at ea'; subst a'
    exact va.symm.trans va'
  rw [hdata, hmod_c, hmod_r, ← hr0, ← hr1,
    modelG_readG_eq (claims.take 40) htd.1, modelG_readG_eq (claims.drop 40) htd.2,
    List.take_append_drop]

/-! ### 2. Totality wrappers for `equality_tables_f5` and `final_message_at_g` -/

theorem equality_tables_total (hres : Reservation 64#usize) (r : DrawArray)
    (cr : ∀ i < 6, ∃ q, r.val[i]? = some q ∧ CanonF q) :
    ∃ buf digits, equality_tables_f5 r = Result.ok (.Ok (buf, digits)) := by
  obtain ⟨v0, ev0, hv0⟩ := reserved 64#usize _ hres
  have hfn : ∃ dig : Array (Array Quintic 4#usize) 3#usize,
      core.array.from_fn 3#usize
        equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 r =
        Result.ok dig ∧
      ∀ j < 3, ∃ d, dig.val[j]? = some d ∧
        ∀ c < 4, ∃ q, d.val[c]? = some q ∧ CanonF q ∧
          absF q = digitWeight (fun i => (r.val[i]?.map absF).getD 0) j c := by
    let post : ℕ → Array Quintic 4#usize × DrawArray → Prop := fun j p =>
      p.2 = r ∧ ∀ c < 4, ∃ q, p.1.val[c]? = some q ∧ CanonF q ∧
        absF q = digitWeight (fun i => (r.val[i]?.map absF).getD 0) j c
    have hspec := core.array.from_fn.spec_stateless 3#usize
      equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 r
      (post := post)
      (by
        intro j hj
        obtain ⟨arr, earr, harr⟩ := digit_closure_refines r cr j hj
        change Aeneas.Std.WP.spec
          (equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut r j)
          (post j.val)
        rw [earr, Aeneas.Std.WP.spec_ok]
        exact ⟨rfl, harr⟩)
      (fun _ _ hp => hp.1)
    rcases outcome (core.array.from_fn 3#usize
      equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 r)
      with hdiv | ⟨e, hfail⟩ | ⟨dig, hok⟩
    · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
    · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
    · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
      refine ⟨dig, hok, ?_⟩
      intro j hj
      have hlt : j < dig.val.length := by rw [dig.property]; exact hj
      refine ⟨dig.val[j], List.getElem?_eq_getElem hlt, (hspec j hlt).2⟩
  obtain ⟨dig, edig, hdig⟩ := hfn
  obtain ⟨d0, ed0, hd0⟩ := hdig 0 (by decide)
  have id0 : Array.index_usize dig 0#usize = Result.ok d0 := by
    rw [List.getElem?_eq_getElem (by rw [dig.property]; decide), Option.some.injEq] at ed0
    simp [Array.index_usize, ed0]
  have hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Quintic)
      v0 { «end» := 4#usize } =
      Result.ok (Slice.from (v0.val.slice 0 4) (by scalar_tac),
        fun s' => alloc.vec.Vec.from (List.setSlice! v0.val 0 s'.val) (by simp)) := by
    have hv0' : v0.slice.val.length = 64 := hv0
    simp [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      Slice.length, hv0', alloc.vec.Vec.from, Functor.map]
    exact ⟨rfl, rfl⟩
  have hcp : core.slice.Slice.copy_from_slice Quintic.Insts.CoreMarkerCopy
      (Slice.from (v0.val.slice 0 4) (by scalar_tac)) (Array.to_slice d0) =
      Result.ok (Array.to_slice d0) := by
    simp [core.slice.Slice.copy_from_slice, Slice.len, d0.property, hv0]
  let v1 : alloc.vec.Vec Quintic := alloc.vec.Vec.from (List.setSlice! v0.val 0 d0.val) (by simp)
  have hv1_len : v1.val.length = 64 := by simp [v1, List.length_setSlice!, hv0]
  have hv1_pre : ∀ k < 4, ∃ q, v1.val[k]? = some q ∧ CanonF q ∧
      absF q = eqProd (fun i => (r.val[i]?.map absF).getD 0) 2 k := by
    intro k hk
    obtain ⟨q, eq_q, cq, rq⟩ := hd0 k hk
    refine ⟨q, ?_, cq, ?_⟩
    · have hset := List.setSlice!_getElem?_middle v0.val d0.val 0 k
        ⟨Nat.zero_le _, by rw [d0.property]; simp only [UScalar.ofNatCore_val_eq]; omega,
          by rw [hv0]; simp only [UScalar.ofNatCore_val_eq]; omega⟩
      simpa [v1, hset] using eq_q
    · rw [rq, digitWeight, eqProd, eqProd, eqProd]; simp
  obtain ⟨eq', heq', _, _⟩ := eq_outer_run r cr 2#usize (by decide) (by decide)
    4#usize (by decide) v1 hv1_len hv1_pre
  refine ⟨eq', dig, ?_⟩
  unfold allocateF at ev0
  simp only [equality_tables_f5, ev0, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, edig, id0, hmut, hcp,
    Aeneas.Std.uncurry, bind_ok, bind_lift, Array.val_to_slice]
  change (do
    let eq ← equality_tables_f5_loop0 { start := 2#usize, «end» := 6#usize } r v1 4#usize
    Result.ok (core.result.Result.Ok (eq, dig))) = _
  simp [heq']

theorem final_message_at_g_total (msg : Slice U8) (good : wordsOK (bytes msg.val) 2560)
    (table : Array Quintic 64#usize) (ht : ∀ i < 64, ∃ q, table.val[i]? = some q ∧ CanonF q) :
    ∃ f, final_message_at_g msg table = Result.ok f := by
  let tF : ℕ → F := fun i => (table.val[i]?.map absF).getD 0
  have ht' : ∀ i < 64, ∃ q, table.val[i]? = some q ∧ CanonF q ∧ absF q = tF i := by
    intro i hi
    obtain ⟨q, hq, cq⟩ := ht i hi
    exact ⟨q, hq, cq, by simp [tF, hq]⟩
  let dot0 : DenseDot := ⟨Array.repeat 5#usize 0#u64⟩
  have hdot0 : DenseVal dot0 0 0 := by
    refine ⟨?_, ?_⟩
    · intro i hi; interval_cases i <;> decide
    · change eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0; simp [eval5]
  have edot0 : DenseDot.new = Result.ok dot0 := rfl
  obtain ⟨dotLo, edotLo, _⟩ := final_msg_loop0_run msg good table tF ht' dot0 0#usize (by decide) 0 hdot0
  obtain ⟨lo, elo, _, _⟩ := dense_finish dotLo
  obtain ⟨dotHi, edotHi, _⟩ := final_msg_loop1_run msg good table tF ht' dot0 0#usize (by decide) 0 hdot0
  obtain ⟨hi, ehi, _, _⟩ := dense_finish dotHi
  exact ⟨⟨lo, hi⟩, by simp only [final_message_at_g, edot0, edotLo, elo, edotHi, ehi, Decic.new, bind_ok]⟩

/-! ### 3. Well-formedness and final-rounds trace stepping (rows 49..55) -/

private theorem wordsOK_implies_wellFormed (y : Bytes) (h : wordsOK y 80) : WellFormed y := by
  have h1 := wordsOK_take_drop (m' := 10) (n := 10) h
  have h2 := wordsOK_take_drop (m' := 5) (n := 5) h1.1
  have h3 := wordsOK_take_drop (m' := 5) (n := 5) h1.2
  exact ⟨⟨h1.1.1, h2.1, h2.2⟩, ⟨h1.2.1, h3.1, h3.2⟩⟩

private theorem absorbed_of_input {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound H t) (hsz : t.length = Q) {b : Script Q} {r : ℕ} {key : Bytes}
    (hin : input t (absorbPos b r) = key) : absorbed t b r = value (H key) := by
  unfold absorbed
  rw [ht.output_eq hsz, hin]

private theorem pin3H_suffix_f (H : Bytes → Block) (d : Block) (b : UInt8) :
    pin3H H (suffix d b) = H (suffix d b) := by
  have hlen : (suffix d b).length = 33 := by simp [suffix, octets]
  exact pin3H_of_len_ne (by omega) (by omega)

private theorem pin3H_roundKey (H : Bytes → Block) (st : State) (i : ℕ) (part : Bytes)
    (hlen : part.length = 80) :
    pin3H H (roundKey st i part) = H (roundKey st i part) := by
  have hlen_k : (roundKey st i part).length = 118 := by
    simp only [roundKey, List.length_append, octets, List.length_ofFn, List.length_cons,
      List.length_nil, hlen]; decide
  exact pin3H_of_len_ne (by omega) (by omega)

private theorem certPart_swapMagic (x : Bytes) (i : ℕ) :
    certPart (Pin3Wire.swapMagic x) i = certPart x i := by
  unfold certPart
  rw [Pin3Wire.swapMagic_slice_ge7 x 64472 480 (by decide)]

private theorem foldlM_range_step {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound (pin3H H) t) (hsz : t.length = Q)
    {b : Script Q} {x claims : Bytes} {stops : Stops}
    (n i : ℕ) (hi : i + n = 6) (st : State) (z : RO.Digest) (v0 : G)
    (hcert : ∀ j < 6, WellFormed (certPart x j))
    (hfold : (List.range' (50 + i) n).foldlM (step t b (Pin3Wire.swapMagic x) claims stops)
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
    have hwf_sw : WellFormed (certPart (Pin3Wire.swapMagic x) i) := by
      rwa [certPart_swapMagic]
    have hfr := certificate_frame (Pin3Wire.swapMagic x) claims i hilt hwf_sw
    rw [certPart_swapMagic] at hfr
    rw [hfr, Option.some.injEq] at hf
    subst hf
    let d0 := H (roundKey st i (certPart x i))
    have hkey : octets (value st.state) ++ ([0, (210 + i).toUInt8] ++ le32 80 ++ certPart x i) =
        roundKey st i (certPart x i) := rfl
    have hpin_rk : pin3H H (roundKey st i (certPart x i)) = d0 :=
      pin3H_roundKey H st i (certPart x i) (by
        have h1 := hwf.1.1; have h2 := hwf.2.1
        simp only [List.length_take, List.length_drop] at h1 h2; omega)
    have hnext' : next = value (H (suffix d0 2)) := by
      rw [hnext, hkey, hpin_rk, pin3H_suffix_f]
    have hab0 : absorbed t b (50 + i) = value d0 := by
      rw [absorbed_of_input ht hsz (hin.trans hkey), hpin_rk]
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

/-! ### 4. Core Stage 3 reverse theorem (`final_sumcheck_checks_f5`) -/

private theorem residualOrd_eval_eq' (D : Geometry M F G) (w : Coins D m)
    (ord : Fin 21 ≃ ↥(w .queries : Sample).val) (v : Line₁ → G) :
    (residualOrd D m w ord v).eval (rho D m w) =
      ∑ i : Fin 21, (rho D m w) ^ i.val * v (indexOrd D m w ord i) := by
  unfold residualOrd
  rw [Polynomial.ofFn_eq_sum_monomial, ← Polynomial.coe_evalRingHom, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]

private theorem lastWeightOrd_eval_split (D : Geometry M F G) (pay : Payment.Public)
    (w : Coins D m) (ord : Fin 21 ≃ ↥(w .queries : Sample).val) :
    (Payment.Pin3.completeAir pay.toStatement D).finalEval
        (lastWeightOrd D (Payment.Pin3.completeAir pay.toStatement D) m w ord) (lastPoint D m w) =
      Cube.evaluate 6 (folded D (Payment.Pin3.completeAir pay.toStatement D) m w) (lastPoint D m w) +
      D.e (w .finalBatch) *
        Cube.evaluate 6 (queryOrd D (Payment.Pin3.completeAir pay.toStatement D) m w ord) (lastPoint D m w) := by
  change Cube.evaluate 6
      (folded D (Payment.Pin3.completeAir pay.toStatement D) m w +
        D.e (w .finalBatch) • queryOrd D (Payment.Pin3.completeAir pay.toStatement D) m w ord)
      (lastPoint D m w) = _
  rw [cube_evaluate_add 6, cube_evaluate_smul 6]

/-- Core Stage 3 reverse theorem (`final_sumcheck_checks_f5`), unified over any table `T` whose
`final` message matches `c.messages.final`. Covers both `(v2Geometry, v2Layout, fillScaled)` and
general `(D, layout, c.messages)`. -/
theorem final_sumcheck_checks_f5_rev_core {Q : ℕ} {D : Geometry M F G}
    {layout : Layout M F G Bytes}
    (hEmb : D.e = algebraMap F G) (hBasis : QueryBasisMatch D) (hCircle : CircleBasisMatch D)
    (H : Bytes → Block) (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin3H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes} {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) (Pin3Wire.swapMagic (bytes b.val)) claims stops (publicBytes pay env) = some z)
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
      let A := Payment.Pin3.completeAir pay.toStatement D
      Chain (fun i => (T.certificate i).val)
        (lastPoint D m r.w)
        (lastClaimOrd D m T r.w ord)
        (A.finalEval T.final (lastPoint D m r.w) *
          A.finalEval (lastWeightOrd D A m r.w ord) (lastPoint D m r.w)))
    (s : SolanaDigest) :
    final_sumcheck_checks_f5 sha p msg claim rhs geo cert s w = Result.ok (.Ok ()) := by
  let x := bytes b.val
  let r := Online.attempt bF D (v2Packing D) t log success leaves
  let c := Sequential.claim D layout t r
  let ord := OnlineV2.ordOf t log (r.w .queries)
  let lines : Fin 21 → Line₁ := indexOrd D m r.w ord
  let A := Payment.Pin3.completeAir pay.toStatement D
  dsimp only at hFinalEq hClaims0 hClaims1 hCert hFinalCheck
  have hsz : t.length = Q := hOrd.1
  have hwire : wireChecks x := parseProof_implies_wireChecks ok
  -- 1. `claims_bytes_g claim rhs` returns `data` with `bytes data.val = claims`
  have hclaims_ok : wordsOK claims 80 := by
    have h := (parseProof_frame_ok ok (r := 49) (tag := ([] : Bytes)) (n := 80) (by decide) rfl).2.2
      (by decide)
    simpa [Sequential.pieces] using h
  obtain ⟨data, edata, hdata_bytes⟩ := claims_bytes_eq hRel.claim_canon hRel.rhs_canon hclaims_ok
    (hClaims0.trans hRel.claim_val.symm) (hClaims1.trans hRel.rhs_val.symm)
  -- 2. Split `state_cont` at row 49 (`ROW_CLAIMS`) and rows 50..55
  have hcont := hPrep.state_cont
  have hrange : List.range' 49 7 = 49 :: List.range' 50 6 := rfl
  rw [hrange, List.foldlM_cons] at hcont
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcont
  obtain ⟨st49_dig, hstep49, hcont50⟩ := hcont
  let st0 : State := { state := p.state, hash := s }
  obtain ⟨f49, hf49, hin49, _, hst49⟩ := step_ordinary_traceSound ht (by decide : 49 ≠ 27)
    (by decide : 49 ≠ 34) hstep49
  have hfr49 : frameBytes (Pin3Wire.swapMagic x) claims 49 = some (frame ROW_CLAIMS (Array.to_slice data)) := by
    have hlen_d : (Array.to_slice data).val.length = 80 := by simp
    have hok49 := parseProof_frame_ok ok (r := 49) (tag := ([] : Bytes)) (n := 80) (by decide) rfl
    have h49_pieces : Sequential.pieces (Pin3Wire.swapMagic x) claims 49 80 = claims := by simp [Sequential.pieces]
    unfold frameBytes
    simp only [show shape 49 = some (([] : Bytes), 80) from rfl, Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left hok49, h49_pieces]
    unfold frame
    rw [hlen_d, Array.val_to_slice, hdata_bytes, List.nil_append]
    first | rfl | (simp [ROW_CLAIMS]; done) | (simp only [ROW_CLAIMS]; rfl) | decide
  rw [hfr49, Option.some.injEq] at hf49
  subst hf49
  let d49 := H (absorbKey st0 ROW_CLAIMS (Array.to_slice data))
  have hkey49 : octets (value p.state) ++ frame ROW_CLAIMS (Array.to_slice data) =
      absorbKey st0 ROW_CLAIMS (Array.to_slice data) := rfl
  have hpin49 : pin3H H (absorbKey st0 ROW_CLAIMS (Array.to_slice data)) = d49 := by
    have hlen49 : (absorbKey st0 ROW_CLAIMS (Array.to_slice data)).length = 118 := by
      simp only [absorbKey, frame, octets, bytes, le32, List.length_append, List.length_ofFn,
        List.length_cons, List.length_nil, List.length_map, Array.val_to_slice, data.property]
      decide
    exact pin3H_of_len_ne (by omega) (by omega)
  have hst49' : st49_dig = value (H (suffix d49 2)) := by
    rw [hst49, hkey49, hpin49, pin3H_suffix_f]
  have hab49 : absorbed t (script log) 49 = value d49 := by
    unfold absorbed absorbPos
    rw [ht.output_eq hsz, hin49, hkey49, hpin49]
  subst hst49'
  -- Run `TranscriptF5.scalar_f` at `ROW_CLAIMS`
  obtain ⟨coin, ⟨ecoin_obs, _⟩, ccoin, vcoin⟩ :=
    scalar_log H h st0 ROW_CLAIMS (Array.to_slice data) (by simp)
  rw [Observed.back_TranscriptF5_scalar_f] at ecoin_obs
  have hcoin_val : absF coin = r.w .finalBatch := by
    have exec := Online.execution bF D (v2Packing D) t log success leaves
    obtain ⟨y, hy, ry⟩ := exec.groups .finalBatch (by decide) (by decide) (0 : Fin 1)
    have hp := probe_ordinary_traceSound ht hOrd hUniq ok
      (⟨by decide, by decide, by decide, by decide, by decide⟩ : Single .finalBatch)
      (0 : Fin 1) (0 : Fin 1) rfl hab49
    rw [pin3H_suffix_f] at hp
    have ey : y = value (H (suffix d49 1)) := Option.some.inj (hy.symm.trans hp)
    rw [ey] at ry
    exact vcoin.trans (by rw [ordinaryCoin, ← reduce_basis]; exact ry)
  -- `Decic.mul_f rhs coin` + `Decic.add claim d`
  obtain ⟨prod_rhs, eprod_rhs, cprod_rhs, vprod_rhs⟩ := scale_g rhs coin hRel.rhs_canon ccoin
  obtain ⟨b0, eb0, cb0, vb0⟩ := g_add claim prod_rhs hRel.claim_canon cprod_rhs
  have vb0_eq : absG b0 = lastClaimOrd D m T r.w ord := by
    rw [vb0, vprod_rhs, hRel.claim_val, hRel.rhs_val, hcoin_val]
    unfold lastClaimOrd
    rw [hEmb, mul_comm (queryClaimOrd D m T r.w ord)]
  -- 3. Rows 50..55 (`final_rounds_g`)
  have hcert_wf : ∀ j < 6, WellFormed (certPart x j) := by
    intro j hj
    have hmem : 50 + j ∈ rows := by interval_cases j <;> decide
    have hsh : shape (50 + j) = some ([], 80) := by interval_cases j <;> decide
    have hok_j := (parseProof_frame_ok ok hmem hsh).2.2 (by omega)
    have hp_j : Sequential.pieces (Pin3Wire.swapMagic x) claims (50 + j) 80 = certPart x j := by
      rw [Pin3Wire.pieces_swapMagic]
      rw [Sequential.pieces, ite_eq_right (by omega)]
      all_goals try omega
      have he : (50 + j) - 50 = j := by omega
      change (if 50 ≤ 50 + j then slice x (64472 + 80 * (50 + j - 50)) 80 else []) = _
      rw [ite_eq_left (by omega), he]
      simp only [certPart, slice, List.drop_take, List.drop_drop, List.take_take,
        Nat.min_eq_left (show 80 ≤ 480 - 80 * j by omega)]
    rw [ite_eq_right (by omega : 50 + j ≠ 33), hp_j] at hok_j
    exact wordsOK_implies_wellFormed (certPart x j) hok_j
  let t50 : State := { st0 with state := H (suffix d49 2) }
  obtain ⟨hres_fin, hlen_fin, hcoins_fin⟩ :=
    foldlM_range_step ht hsz 6 0 rfl t50 z (absG b0) hcert_wf hcont50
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
      rw [pin3H_suffix_f] at hp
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
      exact congrArg quad ((final_body ok j).trans (certPart_swapMagic x j.val))
    have hcur_model : absG current =
        A.finalEval T.final (lastPoint D m r.w) *
          A.finalEval (lastWeightOrd D A m r.w ord) (lastPoint D m r.w) := by
      rw [hcur_eq, runningG, ← hpolys, ← hlastPt, vb0_eq]
      have hstart : startLast D (packet D t r) = lastClaimOrd D m T r.w ord := by
        have hcb : (packet D t r).body .finalBatch 0 = claims :=
          claimBytes t (script log) (Pin3Wire.swapMagic x) claims stops (publicBytes pay env) z ok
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
    -- 4. Product check (`equality_tables_f5`, `final_message_at_g`, `PointWeightsF5W24`, `query_weight_mle_pairs_f5`)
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
        (final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError sha)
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
    -- 4a. `final_message_at_g`
    have hmsg_ok : wordsOK (bytes msg.val) 2560 := by
      rw [hRel.msg_bytes]
      have h1 := hwire.2.2
      have h2 := checked_window _ _ 60 2560 h1 (by decide)
      simpa [slice, List.drop_take, List.drop_drop, List.take_take] using h2
    obtain ⟨f, ef⟩ := final_message_at_g_total msg hmsg_ok table htab_c
    obtain ⟨cf, vf⟩ := final_message_at_g_refines msg hmsg_ok table (atCoin qs) htab_val ef
    have hbody34 : (packet D t r).body .queries 0 = bytes msg.val := by
      have hb34 := (boundBody t (script log) (Pin3Wire.swapMagic x) claims stops (publicBytes pay env) z ok 34
        [] 2560 (by decide) rfl (by decide)).trans (Pin3Wire.swapMagic_slice_ge7 x 10392 2560 (by decide))
      change bodies t (script log) .queries 0 = slice x 10392 2560 at hb34
      rw [show (packet D t r).body .queries 0 = bodies t (script log) .queries 0 from rfl, hb34,
        hRel.msg_bytes]
    have vf_model : absG f = A.finalEval T.final (lastPoint D m r.w) := by
      rw [hFinalEq]
      change absG f = Cube.evaluate 6 (Payload.decode ((packet D t r).body .queries 0)) (lastPoint D m r.w)
      rw [hbody34, hlastPt, vf]
    -- 4b. `PointWeightsF5W24.new` + `at_table_g`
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
    obtain ⟨a, ea, ca, va⟩ := at_table_g_refines hMapF w_new p.alpha p.kappa qs table digits
      ⟨r.w .masked, 0, 0, 0, 0, 0, 0⟩ ts rVal u_a v_a halpha_val cu_a cv_a hPrep.kappa_canon
      hr_match htab_rVal hdig_rVal hwf_new hpts_new'
    have va_model : absG a = Cube.evaluate 6 (IOP.folded D A m r.w) (lastPoint D m r.w) := by
      rw [cube_evaluate_folded_eq hEmb hCircle pay r.w, va, vu_a, vv_a, hPrep.kappa_val]
      rfl
    -- 4c. `query_weight_mle_pairs_f5`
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
        simp only [queryOrd, residualOrd_eval_eq', Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          A, Payment.Pin3.completeAir, Payment.Pin3.air]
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
    -- 4d. Final multiplication and `Decic.ne` check
    obtain ⟨extra, eextra, cextra, vextra⟩ := f_mul q coin cq ccoin
    obtain ⟨combined, ecombined, ccombined, vcombined⟩ := add_f a extra ca cextra
    obtain ⟨prod, eprod, cprod, vprod⟩ := g_mul f combined cf ccombined
    have hprod_eq : prod = current := by
      apply absG_injective cprod ccur
      rw [vprod, vcombined, vextra, map_mul, vf_model, va_model, vq_model, hcur_model,
        lastWeightOrd_eval_split D pay r.w ord, hEmb, hcoin_val]
      ring
    have hne : core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic prod current =
        Result.ok false :=
      (decic_test prod current).mpr hprod_eq
    -- 5. Assemble `final_sumcheck_checks_f5`
    have eout_unobs : final_rounds_g sha t50 cert b0 =
        Result.ok (.Ok (current, qs), (readFinal H (slice x 64472 480) 6 0 t50 (absG b0)).state) := eout
    have hres_st : TranscriptF5.resume sha s p.state = Result.ok st0 := rfl
    change TranscriptF5.scalar_f sha st0 ROW_CLAIMS (Array.to_slice data) false = Result.ok (coin, t50) at ecoin_obs
    simp only [final_sumcheck_checks_f5, hres_st, edata, bind_lift, ecoin_obs, eprod_rhs, eb0, eout_unobs,
      heq_tab, esdata, htry, hmap_err, ef, ew_new, ea, eq_q, eextra, ecombined, eprod, hne,
      core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry, bind_ok,
      Bool.false_eq_true, ↓reduceIte]

/-- Concrete Stage 3 reverse theorem at `(v2Geometry, v2Layout, fillScaled)` (wire-scaled
concrete V2 model; `QueryBasisMatch`, `CircleBasisMatch`, `D.e = algebraMap F G` discharged
internally via `v2Geometry_queryBasisMatch` and `v2Geometry_circleBasisMatch`). -/
theorem final_sumcheck_checks_f5_rev_v2 {Q : ℕ} (H : Bytes → Block) (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin3H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry (v2Packing v2Geometry) t log i).isSome}
    {leaves : Leaves Bytes} {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) (Pin3Wire.swapMagic (bytes b.val)) claims stops (publicBytes pay env) = some z)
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
      let A := Payment.Pin3.completeAir pay.toStatement v2Geometry
      let T := fillScaled v2Layout c.messages leaves
      Chain (fun j => (T.certificate j).val)
        (lastPoint v2Geometry m r.w)
        (lastClaimOrd v2Geometry m T r.w ord)
        (A.finalEval T.final (lastPoint v2Geometry m r.w) *
          A.finalEval (lastWeightOrd v2Geometry A m r.w ord) (lastPoint v2Geometry m r.w)))
    (s : SolanaDigest) :
    final_sumcheck_checks_f5 sha p msg claim rhs geo cert s w = Result.ok (.Ok ()) :=
  final_sumcheck_checks_f5_rev_core (layout := v2Layout) rfl v2Geometry_queryBasisMatch v2Geometry_circleBasisMatch
    H h ht hOrd hUniq ok hRes64 hRes60 hSlice hMap hMapF hPrep hRel rfl hClaims0 hClaims1
    rfl hFinalCheck s

/-- General Stage 3 reverse theorem at any `(D, layout)` satisfying `D.e = algebraMap F G`,
`QueryBasisMatch D`, and `CircleBasisMatch D`. -/
theorem final_sumcheck_checks_f5_rev_general {Q : ℕ} {D : Geometry M F G}
    {layout : Layout M F G Bytes}
    (hEmb : D.e = algebraMap F G) (hBasis : QueryBasisMatch D) (hCircle : CircleBasisMatch D)
    (H : Bytes → Block) (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin3H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes} {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    (hOrd : OrderedStates t Q) (hUniq : Uncontested bF t Q)
    (ok : parseProof t (script log) (Pin3Wire.swapMagic (bytes b.val)) claims stops (publicBytes pay env) = some z)
    (hRes64 : Reservation 64#usize) (hRes60 : Reservation 60#usize)
    (hSlice : SliceContents) (hMap : ArrayMapWiden) (hMapF : ArrayMapFactor)
    {p : PreparedF5W24} {g1 : BatchValues}
    (hPrep : PreparedRevSpec D H t log success leaves (bytes b.val) claims stops z p g1)
    {msg : Slice U8} {claim rhs : Decic}
    {geo : QueryGeometryF5} {cert : Slice U8} {w : Weights} {root : Block}
    (hRel : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      RelationsRevSpec D c.messages t log success leaves b p g1 msg claim rhs geo cert w root)
    (hClaims0 : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      readG claims 0 = secondOut D m c.messages r.w)
    (hClaims1 : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      let ord := OnlineV2.ordOf t log (r.w .queries)
      readG claims 1 = queryClaimOrd D m c.messages r.w ord)
    (hFinalCheck : let r := Online.attempt bF D (v2Packing D) t log success leaves
      let c := Sequential.claim D layout t r
      let ord := OnlineV2.ordOf t log (r.w .queries)
      let A := Payment.Pin3.completeAir pay.toStatement D
      Chain (fun j => (c.messages.certificate j).val)
        (lastPoint D m r.w)
        (lastClaimOrd D m c.messages r.w ord)
        (A.finalEval c.messages.final (lastPoint D m r.w) *
          A.finalEval (lastWeightOrd D A m r.w ord) (lastPoint D m r.w)))
    (s : SolanaDigest) :
    final_sumcheck_checks_f5 sha p msg claim rhs geo cert s w = Result.ok (.Ok ()) :=
  final_sumcheck_checks_f5_rev_core hEmb hBasis hCircle
    H h ht hOrd hUniq ok hRes64 hRes60 hSlice hMap hMapF hPrep hRel rfl hClaims0 hClaims1
    rfl hFinalCheck s

#print axioms claims_bytes_eq
#print axioms equality_tables_total
#print axioms final_message_at_g_total
#print axioms final_sumcheck_checks_f5_rev_core
#print axioms final_sumcheck_checks_f5_rev_v2
#print axioms final_sumcheck_checks_f5_rev_general

end
end V2.Refine.Rev
