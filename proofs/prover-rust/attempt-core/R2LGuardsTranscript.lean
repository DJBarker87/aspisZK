import R2LGuardsRows
import R2LBridge5Queries
import R2LAttemptCQueries
import R2LAttemptCQueryPairs

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! ### `Transcript.scalar` always returns a canonical `WideExact` -/

theorem canonical_m31_closure_canon (x y : aspis_core.field.M31)
    (h : aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call () x = ok y) :
    CanonM31 y := by
  unfold aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call at h
  obtain ⟨i, hi, hy⟩ := I1.bind_returns _ _ _ h
  have hy_eq : i = y := Result.ok_injective hy
  subst hy_eq
  have hPne : aspis_core.field.P.val ≠ 0 := by unfold aspis_core.field.P; decide
  have hspec := UScalar.rem_spec x (y := aspis_core.field.P) hPne
  rw [hi, WP.spec_ok] at hspec
  unfold CanonM31 AspisV8R15.ExactTowerBase.P
  rw [hspec]
  have hPval : aspis_core.field.P.val = 2147483647 := by unfold aspis_core.field.P; decide
  rw [hPval]
  exact Nat.mod_lt _ (by decide)

theorem canonical_qm31_canon (x y : aspis_core.field.QM31)
    (h : aspis_core.field.wide_exact.canonical_qm31 x = ok y) : CanonQM31 y := by
  unfold aspis_core.field.wide_exact.canonical_qm31 at h
  obtain ⟨m0, hm0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m1, hm1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m2, hm2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m3, hm3, h⟩ := I1.bind_returns _ _ _ h
  have hy := Result.ok_injective h
  subst hy
  exact ⟨⟨canonical_m31_closure_canon _ _ hm0, canonical_m31_closure_canon _ _ hm1⟩,
    ⟨canonical_m31_closure_canon _ _ hm2, canonical_m31_closure_canon _ _ hm3⟩⟩

theorem wide_new_canon (c0 c1 : aspis_core.field.QM31)
    (out : aspis_core.field.wide_exact.WideExact)
    (h : aspis_core.field.wide_exact.WideExact.new c0 c1 = ok out) : CanonWideExact out := by
  unfold aspis_core.field.wide_exact.WideExact.new at h
  obtain ⟨q0, hq0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q1, hq1, h⟩ := I1.bind_returns _ _ _ h
  have hout := Result.ok_injective h
  subst hout
  exact ⟨canonical_qm31_canon _ _ hq0, canonical_qm31_canon _ _ hq1⟩

theorem decode8_canon (digits : Array U32 8#usize)
    (out : aspis_core.field.wide_exact.WideExact)
    (h : sampler.decode8 digits = ok out) : CanonWideExact out := by
  unfold sampler.decode8 at h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  exact wide_new_canon _ _ _ h

/-- Every scalar returned by `transcript.Transcript.scalar` (`gamma`, `kappa`,
`alpha0`, `alpha1`) is canonical (`CanonWideExact`). Zero external axioms. -/
theorem transcript_scalar_canon {H : Type}
    (inst : aspis_core.digest.Digest32 H)
    (self self1 : transcript.Transcript H) (row : U8) (payload : Slice U8)
    (nonzero : Bool) (out : aspis_core.field.wide_exact.WideExact)
    (h : transcript.Transcript.scalar inst self row payload nonzero = ok (out, self1)) :
    CanonWideExact out := by
  unfold transcript.Transcript.scalar at h
  obtain ⟨⟨block, t1⟩, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨out0, hout0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  have heq := Prod.mk.inj (Result.ok_injective h)
  have hout_eq : out0 = out := heq.1
  subst hout_eq
  cases nonzero with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hout0
    unfold sampler.ordinary_sample at hout0
    obtain ⟨⟨digits, _⟩, _, hout0⟩ := I1.bind_returns _ _ _ hout0
    exact decode8_canon digits out0 hout0
  | true =>
    simp only [↓reduceIte] at hout0
    unfold sampler.gamma_sample at hout0
    obtain ⟨⟨digits, quotient⟩, _, hout0⟩ := I1.bind_returns _ _ _ hout0
    obtain ⟨_, _, hout0⟩ := I1.bind_returns _ _ _ hout0
    obtain ⟨⟨wrapped, digits1⟩, _, hout0⟩ := I1.bind_returns _ _ _ hout0
    obtain ⟨digits2, _, hout0⟩ := I1.bind_returns _ _ _ hout0
    exact decode8_canon digits2 out0 hout0

/-! ### `Transcript.queries` always returns `QueriesInRange` -/

theorem query_bound_val : aspis_core.r0_transcript.QUERY_BOUND = ok 262144#u32 := by
  unfold aspis_core.r0_transcript.QUERY_BOUND
  change UScalar.shiftLeft_IScalar 1#u32 18#i32 = ok 262144#u32
  unfold UScalar.shiftLeft_IScalar
  rw [if_pos (by decide)]
  unfold UScalar.shiftLeft
  rw [if_pos (by decide)]
  rfl

theorem query_words_in_range
    (block : Array U8 32#usize) (words : Array U32 8#usize)
    (h : aspis_core.r0_transcript.query_words block = ok words) :
    ∀ (i : Nat), i < 8 → (words.val[i]!).val < 262144 := by
  unfold aspis_core.r0_transcript.query_words at h
  obtain ⟨rank, _, h⟩ := I1.bind_returns _ _ _ h
  have hmem : ∀ w ∈ words.val, w.val < 262144 := by
    refine I1.std_from_fn_preserves _ _ _ _ (fun w : U32 => w.val < 262144) (fun _ => True)
      rank words trivial ?_ h
    intro c idx w c' _ hcall
    dsimp only [aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32] at hcall
    unfold aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut at hcall
    obtain ⟨v, _, hcall⟩ := I1.bind_returns _ _ _ hcall
    rw [query_bound_val, bind_ok] at hcall
    simp only [lift, bind_ok] at hcall
    have hval := (Prod.mk.inj (Result.ok_injective hcall)).1
    refine ⟨?_, trivial⟩
    rw [← hval]
    have hand : (v &&& Std.U32.wrapping_sub 262144#u32 1#u32).val =
        v.val &&& (Std.U32.wrapping_sub 262144#u32 1#u32).val :=
      BitVec.toNat_and _ _
    rw [hand]
    have hmask : (Std.U32.wrapping_sub 262144#u32 1#u32).val = 2 ^ 18 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  intro i hi
  have hlt : i < words.val.length := by rw [words.property]; exact hi
  rw [getElem!_pos words.val i hlt]
  exact hmem _ (List.getElem_mem hlt)

private theorem query_scan_loop_preserves (platform : I1.PlatformWord64)
    (words : Array U32 8#usize) (hw : ∀ i, i < 8 → (words.val[i]!).val < 262144) :
    ∀ (fuel : Nat) (scan : aspis_core.r0_transcript.QueryScan) (i : Usize)
      (b : Bool) (scan' : aspis_core.r0_transcript.QueryScan),
      i.val + fuel = 8 →
      QueriesInRange scan.accepted →
      aspis_core.r0_transcript.QueryScan.scan_loop scan words i = ok (b, scan') →
      QueriesInRange scan'.accepted := by
  intro fuel
  induction fuel with
  | zero =>
    intro scan i b scan' hfuel hqr h
    unfold aspis_core.r0_transcript.QueryScan.scan_loop at h
    rw [loop.eq_1] at h
    dsimp only at h
    unfold aspis_core.r0_transcript.QueryScan.scan_loop.body at h
    have hnotlt : ¬ (i < 8#usize) := by change ¬ (i.val < 8); omega
    rw [if_neg hnotlt, bind_ok] at h
    have heq := (Prod.mk.inj (Result.ok_injective h)).2
    subst heq
    exact hqr
  | succ fuel ih =>
    intro scan i b scan' hfuel hqr h
    unfold aspis_core.r0_transcript.QueryScan.scan_loop at h
    rw [loop.eq_1] at h
    dsimp only at h
    obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
    unfold aspis_core.r0_transcript.QueryScan.scan_loop.body at hbody
    have hilt : i < 8#usize := by change i.val < 8; omega
    rw [if_pos hilt] at hbody
    obtain ⟨cand, hcand, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hcand_lt : cand.val < 262144 := by
      unfold Array.index_usize at hcand
      have hlt : i.val < words.val.length := by rw [words.property]; omega
      simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt] at hcand
      subst hcand
      rw [← getElem!_pos words.val i.val hlt]
      exact hw i.val (by omega)
    by_cases h1 : scan.accepted_len = aspis_core.r0_transcript.QUERY_COUNT
    · rw [if_pos h1] at hbody
      have hcf := Result.ok_injective hbody
      subst hcf
      have heq := (Prod.mk.inj (Result.ok_injective h)).2
      subst heq
      exact hqr
    · rw [if_neg h1] at hbody
      by_cases h2 : scan.draws = aspis_core.r0_transcript.QUERY_MAX_DRAWS
      · rw [if_pos h2] at hbody
        have hcf := Result.ok_injective hbody
        subst hcf
        have heq := (Prod.mk.inj (Result.ok_injective h)).2
        subst heq
        exact hqr
      · rw [if_neg h2] at hbody
        obtain ⟨i1, _, hbody⟩ := I1.bind_returns _ _ _ hbody
        obtain ⟨s, _, hbody⟩ := I1.bind_returns _ _ _ hbody
        obtain ⟨b0, _, hbody⟩ := I1.bind_returns _ _ _ hbody
        obtain ⟨⟨a, i2⟩, ha, hbody⟩ := I1.bind_returns _ _ _ hbody
        have ha_qr : QueriesInRange a := by
          cases b0 with
          | true =>
            simp only [↓reduceIte] at ha
            have ha_eq := (Prod.mk.inj (Result.ok_injective ha)).1
            subst ha_eq
            exact hqr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ha
            obtain ⟨a1, ha1, ha⟩ := I1.bind_returns _ _ _ ha
            obtain ⟨i3, _, ha⟩ := I1.bind_returns _ _ _ ha
            have ha_eq := (Prod.mk.inj (Result.ok_injective ha)).1
            subst ha_eq
            have ⟨hlt22, hval⟩ := I3.array_update_read26 scan.accepted scan.accepted_len cand a1 ha1
            intro q hq
            have hq_old : q < scan.accepted.val.length := by rw [scan.accepted.property]; exact hq
            rw [hval, getElem!_pos (scan.accepted.val.set scan.accepted_len.val cand) q
              (by rw [List.length_set]; exact hq_old), List.getElem_set]
            by_cases hqe : scan.accepted_len.val = q
            · simp only [hqe, ↓reduceIte]; exact hcand_lt
            · simp only [hqe, ↓reduceIte]
              rw [← getElem!_pos scan.accepted.val q hq_old]
              exact hqr q hq
        obtain ⟨i4, hi4, hbody⟩ := I1.bind_returns _ _ _ hbody
        have hi4_eq : i4 = Usize.wrapping_add i 1#usize := (Result.ok_injective hi4).symm
        subst hi4_eq
        have hcf := Result.ok_injective hbody
        subst hcf
        have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          indexed_usize_progress platform 8 (by decide) i hilt
        exact ih { accepted := a, accepted_len := i2, draws := i1 }
          (Usize.wrapping_add i 1#usize) b scan' (by omega) ha_qr h

private theorem queries_from_pairs_loop_preserves (platform : I1.PlatformWord64)
    (blocks advances : Array (Array U8 32#usize) 8#usize)
    (state : Array U8 32#usize) :
    ∀ (fuel : Nat) (iter : core.ops.range.Range Usize)
      (scan scan' : aspis_core.r0_transcript.QueryScan) (st' : Array U8 32#usize),
      iter.start.val + fuel = iter.«end».val →
      iter.«end».val ≤ 8 →
      QueriesInRange scan.accepted →
      aspis_core.r0_transcript.queries_from_pairs_loop iter blocks advances scan state = ok (scan', st') →
      QueriesInRange scan'.accepted := by
  intro fuel
  induction fuel with
  | zero =>
    intro iter scan scan' st' hfuel hend hqr h
    unfold aspis_core.r0_transcript.queries_from_pairs_loop at h
    rw [loop.eq_1] at h
    dsimp only at h
    rw [query_pairs_body_spec platform] at h
    unfold queryPairsStep at h
    rw [if_neg (by omega), bind_ok] at h
    have heq := (Prod.mk.inj (Result.ok_injective h)).1
    subst heq
    exact hqr
  | succ fuel ih =>
    intro iter scan scan' st' hfuel hend hqr h
    unfold aspis_core.r0_transcript.queries_from_pairs_loop at h
    rw [loop.eq_1] at h
    dsimp only at h
    obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
    rw [query_pairs_body_spec platform] at hbody
    unfold queryPairsStep at hbody
    have hlt_end : iter.start.val < iter.«end».val := by omega
    have hlt8 : iter.start < 8#usize := by change iter.start.val < 8; omega
    rw [if_pos hlt_end, if_pos hlt8] at hbody
    obtain ⟨⟨doneFlag, scan1⟩, hscan1, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hscan1_qr : QueriesInRange scan1.accepted := by
      unfold aspis_core.r0_transcript.QueryScan.scan at hscan1
      obtain ⟨words, hwords, hscan1⟩ := I1.bind_returns _ _ _ hscan1
      exact query_scan_loop_preserves platform words
        (query_words_in_range blocks[iter.start.val]! words hwords)
        8 scan 0#usize doneFlag scan1 rfl hqr hscan1
    cases doneFlag with
    | true =>
      change (if true = true then ok (ControlFlow.done (scan1, advances[iter.start.val]!))
        else ok (ControlFlow.cont ({ start := Usize.wrapping_add iter.start 1#usize, «end» := iter.«end» }, scan1))) = ok cf at hbody
      rw [if_pos rfl] at hbody
      have hcf := Result.ok_injective hbody
      subst hcf
      have heq := (Prod.mk.inj (Result.ok_injective h)).1
      subst heq
      exact hscan1_qr
    | false =>
      change (if false = true then ok (ControlFlow.done (scan1, advances[iter.start.val]!))
        else ok (ControlFlow.cont ({ start := Usize.wrapping_add iter.start 1#usize, «end» := iter.«end» }, scan1))) = ok cf at hbody
      rw [if_neg Bool.false_ne_true] at hbody
      have hcf := Result.ok_injective hbody
      subst hcf
      have hstart1 : (Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 :=
        indexed_usize_progress platform 8 (by decide) iter.start hlt8
      exact ih { start := Usize.wrapping_add iter.start 1#usize, «end» := iter.«end» }
        scan1 scan' st' (by dsimp only; omega) hend hscan1_qr h

/-- Every query array returned by `aspis_core.r0_transcript.queries_from_pairs`
has all 22 fibre indices strictly below `2^18 = 262144`. -/
theorem queries_from_pairs_in_range (platform : I1.PlatformWord64)
    (blocks advances : Array (Array U8 32#usize) 8#usize)
    (queries : Array U32 22#usize) (st : Array U8 32#usize)
    (h : aspis_core.r0_transcript.queries_from_pairs blocks advances = ok (.Ok (queries, st))) :
    QueriesInRange queries := by
  unfold aspis_core.r0_transcript.queries_from_pairs at h
  rw [query_scan_default_spec, bind_ok] at h
  obtain ⟨st0, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨scan1, st1⟩, hloop, h⟩ := I1.bind_returns _ _ _ h
  have hinit_qr : QueriesInRange queryInitial.accepted := by
    intro q hq
    unfold queryInitial
    have hlt : q < (Array.repeat 22#usize 0#u32).val.length := by
      rw [(Array.repeat 22#usize 0#u32).property]; exact hq
    rw [getElem!_pos _ q hlt]
    simp only [Array.repeat, Array.from_val, List.getElem_replicate]
    decide
  have hscan1_qr := queries_from_pairs_loop_preserves platform blocks advances st0
    8 { start := 0#usize, «end» := 8#usize } queryInitial scan1 st1 rfl (by decide) hinit_qr hloop
  obtain ⟨rfin, hfin, h⟩ := I1.bind_returns _ _ _ h
  unfold aspis_core.r0_transcript.QueryScan.finish at hfin
  by_cases hcnt : scan1.accepted_len = aspis_core.r0_transcript.QUERY_COUNT
  · rw [if_pos hcnt] at hfin
    have hrfin := Result.ok_injective hfin
    subst hrfin
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at h
    have hq_eq := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).1
    subst hq_eq
    exact hscan1_qr
  · rw [if_neg hcnt] at hfin
    have hrfin := Result.ok_injective hfin
    subst hrfin
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h

/-- Every query array returned by `transcript.Transcript.queries` satisfies `QueriesInRange`. -/
theorem transcript_queries_in_range (R : GuardLibraryRows) {H : Type}
    (inst : aspis_core.digest.Digest32 H)
    (self self1 : transcript.Transcript H) (row : U8) (payload : Slice U8)
    (queries : Array U32 22#usize)
    (h : transcript.Transcript.queries inst self row payload = ok (.Ok queries, self1)) :
    QueriesInRange queries := by
  rw [transcript_queries_spec] at h
  obtain ⟨⟨blocks, advances, t0⟩, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err e =>
    unfold queryResult at h
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok p =>
    rcases p with ⟨q, st⟩
    unfold queryResult at h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    have hq_eq : q = queries := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective h)).1
    subst hq_eq
    exact queries_from_pairs_in_range R.toPlatform blocks advances q st hr

#print axioms transcript_scalar_canon
#print axioms queries_from_pairs_in_range
#print axioms transcript_queries_in_range

end PTOP.R2L.C
end
