import nkrefine.VerifierSourceNK
import nkmodel.BookNK
import fwd8.TopForward8
import compose.RefinementInterfaces

/-!
# Top-Level V2-PIN-8 Verifier Refinement (`VerifierNK`)

Connects the translated V2-PIN-8 verifier (`AspisV2Pin8` `a99cc563`,
`verify_unobserved_with_slices`) to the split-key `AirNK` / `completeAirNK` /
`BookNK.acceptsNK` / `BookNK.ExtractsNK` model on any clean adaptive
`Exchange.Lift` supertrace `Pin8Wire.mapTrace8 t` containing the verifier's
oracle calls:

1. `emitted_accepts_nk` & `emitted_accepts_nk_library4`: proves
   `orderedScaledOnlineAcceptedNK` (at `v2Geometry`, `v2EquivFDec`,
   `v2PackingDec`, `v2ScaledLayout`, exact scan order `r.lines`, `completeAirNK`)
   from `AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices`,
   using `VerifierBlocksNK.at_table_g_nk_refines` (809 inactive rows) and
   `VerifierCopyNK.terminal_f5w24_nk_refines` (139 copy links, blocks 0/3/25/26).
2. `verifier_pin8_accepts_implies_acceptsNK`: transports `(v2EquivFDec, v2PackingDec)`
   to `(v2EquivF_comp, v2Packing_comp)` via `V2.Compose.comp_eq`, proving
   `BookNK.acceptsNK Q (Pin8Wire.mapTrace8 t) ⟨pay, env, bytes b.val, r.claims, r.lines, stops⟩`.
3. `verifier_pin8_extracts_nk`: under `BookNK.coveredNK u Q (Pin8Wire.mapTrace8 t)`,
   applies `BookNK.recoverNK` to extract a valid `Witness M` satisfying
   `BookNK.ExtractsNK pay env Q (Pin8Wire.mapTrace8 t) (bytes b.val) w`.

Zero `sorry`, zero `native_decide`, zero new axioms; allocation success is the
named premise `ExactReservations` (`64#usize` and `60#usize`).
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace V2.NKRefine.Verifier

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8 V2.Cost2
open V2.NKRefine.VerifierLeaf V2.NKRefine.VerifierBlocks V2.NKRefine.VerifierCopy
open V2.NKRefine.Pin8Wire V2.NKRefine.ObservedNK
open V2.NKRefine.VerifierSource
open V2Model.NK.Book

local notation "m" => Record.excluded

/-! ## 1. Geometry, roots, first-claim, and scaled-line bridges for `SourceNK` -/

theorem source_geometry_nk {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    (src : SourceNK H pub o b s ks r) :
    GeoValues (Refine.bytes b.val) r.lines r.geo ∧ hints (Refine.bytes b.val) r.lines := by
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨hintsSlice, _, _, _, _, _, _, _, _, _, _, _, hslice, hgeo, _⟩ := src.rel
  exact checked_geometry_refines len src.sample.1 hslice hgeo

theorem prep_roots_nk {H : Bytes → Block} (h : SHA H)
    {pub : PairForestTerminalStatement24} {slices : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {g g' : BatchValues} {p : PreparedF5W24} {ks : List Bytes}
    (len : b.val.length = 65372)
    (run : Returns H (plan_prep_nk pub slices b s g) (.Ok p, g') ks) :
    Refine.bytes (rootAt p 0).val = slice (Refine.bytes b.val) 16 32 ∧
    Refine.bytes (rootAt p 1).val = slice (Refine.bytes b.val) 73 32 := by
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [plan_prep_nk, semantic_start, size,
    ood_start, inactive_start, round0_start, folded_start, final_start, openings_start,
    Aeneas.Std.lift, returns_ok, semantic_end] at run
  obtain ⟨sem, es, run⟩ := (returns_local h).mp run
  obtain ⟨state, _, _, run, _⟩ := (returns_bind h).mp run
  rcases state with ⟨a, vals, last⟩ | err
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨v, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok, row27_start] at run
  obtain ⟨tail, _, run⟩ := (returns_local h).mp run
  obtain ⟨o, _, _, run, _⟩ := (returns_bind h).mp run
  rcases o with _ | ⟨z, seed⟩
  · simp [returns_pure] at run
  obtain ⟨s0, es0, run⟩ := (returns_local h).mp run
  obtain ⟨r1, er1, run⟩ := (returns_local h).mp run
  obtain ⟨a0, ea0, run⟩ := (returns_local h).mp run
  obtain ⟨s1, es1, run⟩ := (returns_local h).mp run
  obtain ⟨r2, er2, run⟩ := (returns_local h).mp run
  obtain ⟨a1, ea1, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨inactive, _, run⟩ := (returns_local h).mp run
  rcases inactive with _ | d
  · simp [returns_pure] at run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨q, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  cases q with
  | Err err =>
    simp only [returns_ok] at run
    obtain ⟨val, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok indices =>
    simp only [returns_ok] at run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨eq, _⟩ := returns_pure.mp run
    cases eq
    obtain ⟨sem', es', semLen, semEq⟩ := region b 16#usize 8040#usize 8024 (by decide) (by simp [len])
    rw [es, Result.ok.injEq] at es'
    subst sem'
    obtain ⟨s0', es0', bs0⟩ := slice_to_32 sem (by omega)
    rw [es0, Result.ok.injEq] at es0'
    subst s0'
    obtain ⟨s1', es1', bs1⟩ := leaf_slice sem 57#usize 89#usize (by decide) (by simp [semLen])
    rw [es1, Result.ok.injEq] at es1'
    subst s1'
    have l0 : s0.val.length = 32 := by
      have hlen := congrArg List.length bs0
      simp only [bytes_length, slice, List.length_take, List.length_drop, semLen] at hlen
      exact hlen
    have l1 : s1.val.length = 32 := by
      have hlen := congrArg List.length bs1
      simp only [bytes_length, slice, List.length_take, List.length_drop, semLen,
        UScalar.ofNatCore_val_eq] at hlen
      exact hlen
    have h0 := (unwrap_32 l0 er1 ea0).trans bs0
    have h1 := (unwrap_32 l1 er2 ea1).trans bs1
    rw [semEq] at h0 h1
    constructor
    · change Refine.bytes a0.val = slice (Refine.bytes b.val) 16 32
      rw [h0]
      simp [slice, List.drop_take, List.take_take]
    · change Refine.bytes a1.val = slice (Refine.bytes b.val) 73 32
      rw [h1]
      simp [slice, List.drop_take, List.drop_drop, List.take_take]

theorem wire_roots_nk {H : Bytes → Block} (h : SHA H)
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    (src : SourceNK H pub o b s ks r) : WireRoots b r := by
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨_, _, _, prep, _, _⟩ := src.phases
  obtain ⟨r0, r1⟩ := prep_roots_nk h len prep
  have hfold : Refine.bytes r.root.val = slice (Refine.bytes b.val) 10120 32 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, foldSlice, arr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      efold, earr, eun⟩ := src.rel
    obtain ⟨s', es', bs'⟩ := leaf_slice b 10120#usize 10152#usize (by decide) (by simp [len])
    unfold sectionAt at efold
    rw [efold, Result.ok.injEq] at es'
    subst s'
    have l' : foldSlice.val.length = 32 := by
      have hlen := congrArg List.length bs'
      simp only [bytes_length, slice, List.length_take, List.length_drop, len,
        UScalar.ofNatCore_val_eq] at hlen
      exact hlen
    have hres := (unwrap_32 l' earr eun).trans bs'
    simpa [UScalar.ofNatCore_val_eq] using hres
  exact ⟨r0, r1, hfold⟩

theorem prepared_claim_value_nk {H : Bytes → Block} (h : SHA H)
    {pub : PairForestTerminalStatement24} {slices : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {g g' : BatchValues} {p : PreparedF5W24} {ks : List Bytes}
    (valid : wireChecks (Refine.bytes b.val)) (ck : CanonF p.kappa) (cg : ∀ a ∈ g'.val, CanonG a)
    (gVal : Fin 29 → G)
    (hgVal : ∀ j : Fin 29, ∃ gv, g'.val[j.val + 1]? = some gv ∧ CanonG gv ∧ gVal j = absG gv)
    (run : Returns H (plan_prep_nk pub slices b s g) (.Ok p, g') ks) :
    absG p.claim = readG (slice (Refine.bytes b.val) 9840 40) 0 +
      algebraMap F G (absF p.kappa) *
        (algebraMap F G (columnValue (pieces (Refine.bytes b.val) [] 27 2400)
            (slice (Refine.bytes b.val) 8040 1800) (absF p.kappa) 0) +
          ∑ j : Fin 29, gVal j *
            algebraMap F G (columnValue (pieces (Refine.bytes b.val) [] 27 2400)
              (slice (Refine.bytes b.val) 8040 1800) (absF p.kappa) (j.val + 1))) := by
  have len := valid.1.1
  rw [bytes_length] at len
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [plan_prep_nk, semantic_start, size,
    ood_start, inactive_start, round0_start, folded_start, final_start, openings_start,
    Aeneas.Std.lift, returns_ok, semantic_end] at run
  obtain ⟨sem, es, run⟩ := (returns_local h).mp run
  obtain ⟨state, _, er, run, _⟩ := (returns_bind h).mp run
  rcases state with ⟨a, vals, last⟩ | err
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨v, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok, row27_start] at run
  obtain ⟨tail, et, run⟩ := (returns_local h).mp run
  have window := semantic_window h b sem tail s len es et a vals last _
    (state_rows_nk H h pub slices sem s a vals last _ ⟨er, rfl⟩)
  obtain ⟨o, _, _, run, _⟩ := (returns_bind h).mp run
  rcases o with _ | ⟨z, seed⟩
  · simp [returns_pure] at run
  iterate 6 obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨ood, eo, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨encoded, eenc, run⟩ := (returns_local h).mp run
  obtain ⟨inactive, ei, run⟩ := (returns_local h).mp run
  rcases inactive with _ | d
  · simp [returns_pure] at run
  simp only [returns_ok] at run
  obtain ⟨first, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨second, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨final, _, run⟩ := (returns_local h).mp run
  obtain ⟨st, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨batch, t₁⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨data, _, run⟩ := (returns_local h).mp run
  obtain ⟨⟨k, t₂⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨u, t₃⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨v, t₄⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨q, t₅⟩, _, _, run, _⟩ := (returns_bind h).mp run
  cases q with
  | Err err =>
    simp only [returns_ok] at run
    obtain ⟨val, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok indices =>
    simp only [returns_ok] at run
    obtain ⟨⟨rho, t₆⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, batchRun, run⟩ := (returns_local h).mp run
    obtain ⟨eq, _⟩ := returns_pure.mp run
    cases eq
    obtain ⟨_, _, data27, _, _, _, _, decoded, hdata27⟩ := window
    obtain ⟨r_opt, er_opt, hmap, hcan⟩ := g_decode option_laws encoded
    rw [ei, Result.ok.injEq] at er_opt
    have hci : CanonG d := hcan d er_opt.symm
    have hval_d : absG d = readG (Refine.bytes encoded.val) 0 := by
      rw [← er_opt] at hmap
      simp only [Option.map_some] at hmap
      split_ifs at hmap
      exact Option.some.inj hmap
    have hb_ood : Refine.bytes ood.val = slice (Refine.bytes b.val) 8040 1800 := by
      obtain ⟨s0, es0, _, hbytes0⟩ := region b 8040#usize 9840#usize 1800 (by decide) (by simp; omega)
      rw [eo, Result.ok.injEq] at es0
      exact es0 ▸ hbytes0
    have hb_enc : Refine.bytes encoded.val = slice (Refine.bytes b.val) 9840 40 := by
      obtain ⟨s1, es1, _, hbytes1⟩ := region b 9840#usize 9880#usize 40 (by decide) (by simp; omega)
      rw [eenc, Result.ok.injEq] at es1
      exact es1 ▸ hbytes1
    have hval := batch_parts_value decoded (ood_canonical valid eo) cg ck hci gVal hgVal batchRun
    rw [hval, hval_d, hb_enc, hb_ood, (hdata27 []).1]

theorem rho_powers_of_coin_nk {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    (src : SourceNK H pub o b s ks r) {w : Coins v2Geometry m}
    (hres : w .residual = absF r.p.rho) :
    ∀ j < 21, ∃ wj, r.w.val[j]? = some wj ∧ CanonF wj ∧
      absF wj = (absF r.p.rho) ^ j ∧
      algebraMap F G (absF wj) = (rho v2Geometry m w) ^ j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ew, _⟩ := src.rel
  obtain ⟨out, eout, hspec⟩ := powers_f_refines (N := 21#usize) (by decide) r.p.rho src.coins.2.1
  rw [ew, Result.ok.injEq] at eout
  subst out
  intro j hj
  obtain ⟨wj, hwj, cwj, vwj⟩ := hspec j hj
  refine ⟨wj, hwj, cwj, vwj, ?_⟩
  rw [vwj, map_pow]
  change (algebraMap F G (absF r.p.rho)) ^ j = (v2Geometry.e (w .residual)) ^ j
  rw [v2Geometry_e_eq, hres]

theorem scaled_ordered_line_endpoint_nk {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    (src : SourceNK H pub o b s ks r)
    (T₀ : Messages M F G) (leaves : Leaves Bytes) (w : Coins v2Geometry m)
    (hleaves : LeavesAt (Refine.bytes b.val) r.lines leaves)
    (haff : ∀ j : Fin 29, ∃ z, r.g.val[j.val + 1]? = some z ∧ CanonG z ∧
      (w .affineBatch : Coeff G) j = absG z)
    (hfold₀ : (w .fold₀ : G) = absG r.u)
    (hfold₁ : (w .fold₁ : G) = absG r.v)
    (hres : w .residual = absF r.p.rho) :
    let T := scaledFill v2ScaledLayout T₀ leaves
    (orderedResidual r.lines (left v2Geometry m T w)).eval (rho v2Geometry m w) = 0 ∧
    readG r.claims 1 = orderedQueryClaim v2Geometry m T w r.lines := by
  intro T
  obtain ⟨_, openings, proj, joint, lhs, _, _, _, _, _, _, _, _, _, _, op, pr, jo, run, _⟩ := src.rel
  obtain ⟨_, _, x, y, lo, hi, ex, ey, el, eh, cx, eq, cy⟩ := line_cubic src.coins.2.2.1 run
  have eu : x = r.u := by simp [Array.index_usize, src.pair] at ex; exact ex.symm
  have ev : y = r.v := by simp [Array.index_usize, src.pair] at ey; exact ey.symm
  rw [eu] at cx
  rw [ev] at cy
  have cu := src.coins.2.2.1 r.u (by simp [src.pair])
  have hlenB : b.val.length = 65372 := by have h := src.wire.1.1; rwa [bytes_length] at h
  obtain ⟨op', eop', hop_bytes0⟩ := leaf_slice b 12952#usize 32440#usize (by decide) (by simp [hlenB])
  unfold sectionAt at op
  rw [op, Result.ok.injEq] at eop'
  subst op'
  have hop_bytes : Refine.bytes openings.val = slice (Refine.bytes b.val) 12952 19488 := by
    simpa only [UScalar.ofNatCore_val_eq] using hop_bytes0
  have hop_len : openings.val.length = 19488 := by
    have h := congrArg List.length hop_bytes
    simp only [bytes_length, slice, List.length_take, List.length_drop, hlenB] at h
    omega
  have hok_c12 : ∀ i : Fin 21, wordsOK (slice (Refine.bytes openings.val) (928 * i.val) 672) 672 := by
    intro i
    have h := (src.wire.1.2.2 i.val i.isLt).1
    rwa [hop_bytes, slice, slice, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (show 672 ≤ 19488 - 928 * i.val by omega)]
  have hok_fold : ∀ i : Fin 21, wordsOK (slice (Refine.bytes openings.val) (928 * i.val + 736) 160) 160 := by
    intro i
    have h := (src.wire.1.2.2 i.val i.isLt).2
    rwa [hop_bytes, slice, slice, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (show 160 ≤ 19488 - (928 * i.val + 736) by omega), ← Nat.add_assoc]
  have hgv : GeoValues (Refine.bytes b.val) r.lines r.geo := (source_geometry_nk src).1
  have hpow := rho_powers_of_coin_nk src hres
  have hw_c : ∀ i < 21, ∃ wi, r.w.val[i]? = some wi ∧ CanonF wi := fun i hi => by
    obtain ⟨wi, hwi, cwi, _, _⟩ := hpow i hi; exact ⟨wi, hwi, cwi⟩
  obtain ⟨proj', eproj', hcirc, hline⟩ := projected_f5_refines (Refine.bytes b.val) r.lines r.w hw_c r.geo hgv
  rw [pr, Result.ok.injEq, core.result.Result.Ok.injEq] at eproj'
  subst proj'
  have hcircle_c : ∀ k < 4, ∃ ck, proj.circle.val[k]? = some ck ∧
      ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q := by
    intro k hk
    obtain ⟨_, _, _, _, _, r0, r1, r2, r3, _, hr0, _, hr1, _, hr2, _, hr3, _⟩ := hcirc 0 (by decide)
    match k with
    | 0 =>
      refine ⟨r0, hr0, fun i hi => ?_⟩
      obtain ⟨_, c0, _, _, _, r0', _, _, _, _, hr0', hc0, _, _, _, _, _, _, cc0, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr0.symm.trans hr0'); subst e; exact ⟨c0, hc0, cc0⟩
    | 1 =>
      refine ⟨r1, hr1, fun i hi => ?_⟩
      obtain ⟨_, _, c1, _, _, _, r1', _, _, _, _, _, hr1', hc1, _, _, _, _, _, cc1, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr1.symm.trans hr1'); subst e; exact ⟨c1, hc1, cc1⟩
    | 2 =>
      refine ⟨r2, hr2, fun i hi => ?_⟩
      obtain ⟨_, _, _, c2, _, _, _, r2', _, _, _, _, _, _, hr2', hc2, _, _, _, _, cc2, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr2.symm.trans hr2'); subst e; exact ⟨c2, hc2, cc2⟩
    | 3 =>
      refine ⟨r3, hr3, fun i hi => ?_⟩
      obtain ⟨_, _, _, _, c3, _, _, _, r3', _, _, _, _, _, _, _, hr3', hc3, _, _, _, cc3, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr3.symm.trans hr3'); subst e; exact ⟨c3, hc3, cc3⟩
  have hg_c : ∀ j < 30, ∃ gj, r.g.val[j]? = some gj ∧ CanonG gj := by
    intro j hj
    have hlt : j < r.g.val.length := by rw [r.g.property]; exact hj
    exact ⟨r.g.val[j], List.getElem?_eq_getElem hlt, src.coins.2.2.2 _ (List.getElem_mem hlt)⟩
  obtain ⟨c0, c1, c2, c3, ejoint', cc0, cc1, cc2, cc3, hjoint_val⟩ :=
    joint_base_g_refines openings r.g proj.circle hop_len hok_c12 hg_c hcircle_c
  rw [jo, Result.ok.injEq, core.result.Result.Ok.injEq] at ejoint'
  obtain ⟨lo', elo', hlo_val⟩ := line_sums_half_g_refines openings r.p.queries r.geo r.w
    proj.line 0#usize (Refine.bytes b.val) r.lines hop_len hok_fold src.sample.1 hgv hw_c hline (by decide)
  rw [el, Result.ok.injEq] at elo'; subst lo'
  obtain ⟨hi', ehi', hhi_val⟩ := line_sums_half_g_refines openings r.p.queries r.geo r.w
    proj.line 1#usize (Refine.bytes b.val) r.lines hop_len hok_fold src.sample.1 hgv hw_c hline (by decide)
  rw [eh, Result.ok.injEq] at ehi'; subst hi'
  have hw_eq : ∀ i : Fin 21, algebraMap F G (absF (r.w.val[i.val]?.getD Quintic.ZERO)) =
      (rho v2Geometry m w) ^ i.val := by
    intro i
    obtain ⟨wi, hwi, _, _, vwi⟩ := hpow i.val i.isLt
    rw [hwi, Option.getD_some, vwi]
  have hBword : ∀ (i : Fin 21) (l : Lane),
      algebraMap F G (openingWord (Refine.bytes openings.val) i l 0) +
      ∑ j : Fin 29, absG (r.g.val[j.val + 1]?.getD Decic.ZERO) *
        algebraMap F G (openingWord (Refine.bytes openings.val) i l j.succ) =
      rawBword leaves w (r.lines i, l) := by
    intro i l
    simp only [rawBword, IOP.batch, smul_eq_mul]
    rw [hop_bytes, ← rawWord_eq_openingWord (by rw [bytes_length]; exact hlenB) hleaves i l 0]
    apply congrArg (eHom (rawWord leaves (r.lines i, l) 0) + ·)
    apply Finset.sum_congr rfl; intro j _
    obtain ⟨z, hz, _, hvz⟩ := haff j
    rw [hz, Option.getD_some, ← hvz,
      ← rawWord_eq_openingWord (by rw [bytes_length]; exact hlenB) hleaves i l j.succ]
  have hjoin_val : ∀ k : Fin 5,
      absG (joinHalf lo hi k.val) = ∑ i : Fin 21,
        (rho v2Geometry m w) ^ i.val *
        match k.val with
        | 0 => lineInvMap (r.lines i).1 (fun l => T.V ((r.lines i).1, l)) 0
        | 1 => lineInvMap (r.lines i).1 (fun l => T.V ((r.lines i).1, l)) 1
        | 2 => lineInvMap (r.lines i).1 (fun l => T.V ((r.lines i).1, l)) 2
        | 3 => lineInvMap (r.lines i).1 (fun l => T.V ((r.lines i).1, l)) 3
        | _ => T.V (r.lines i) := by
    intro k
    obtain ⟨ql, hql, _, vql⟩ := hlo_val k
    obtain ⟨qh, hqh, _, vqh⟩ := hhi_val k
    rw [joinHalf_absG lo hi k hql hqh, vql, vqh]
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hV : ∀ l : Lane,
        T.V ((r.lines i).1, l) =
          algebraMap F G (foldedHalfF (Refine.bytes openings.val) i l 0) +
          AdjoinRoot.root (quadratic F) * algebraMap F G (foldedHalfF (Refine.bytes openings.val) i l 1) := by
      intro l
      rw [hop_bytes]
      exact v2ScaledLayout_fold_eq_foldedHalfF (by rw [bytes_length]; exact hlenB) hleaves i l
    have hwi := hw_eq i
    have hklt := k.isLt
    match hk : k.val with
    | 0 =>
      simp only [lineInvMap, Fin.val_zero, map_mul, map_add, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]; ring
    | 1 =>
      simp only [lineInvMap, Fin.val_one, map_mul, map_add, map_sub, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]
      have hd2 : divisor ((r.lines i).1, 0) 2 = divisor (r.lines i) 2 := rfl
      have hd3 : divisor ((r.lines i).1, 0) 3 = divisor (r.lines i) 3 := rfl
      rw [hd2, hd3]; ring
    | 2 =>
      simp only [lineInvMap, Fin.val_two, map_mul, map_add, map_sub, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]
      have hd4 : divisor ((r.lines i).1, 0) 4 = divisor (r.lines i) 4 := rfl
      rw [hd4]; ring
    | 3 =>
      simp only [lineInvMap, show (3 : Lane).val = 3 by rfl, map_mul, map_sub, hwi,
        hV 0, hV 1, hV 2, hV 3, UScalar.ofNatCore_val_eq]
      have hd2 : divisor ((r.lines i).1, 0) 2 = divisor (r.lines i) 2 := rfl
      have hd3 : divisor ((r.lines i).1, 0) 3 = divisor (r.lines i) 3 := rfl
      have hd4 : divisor ((r.lines i).1, 0) 4 = divisor (r.lines i) 4 := rfl
      rw [hd2, hd3, hd4]; ring
    | 4 =>
      simp only [UScalar.ofNatCore_val_eq]
      have hVi : T.V (r.lines i) = T.V ((r.lines i).1, (r.lines i).2) := rfl
      rw [hVi, hV (r.lines i).2]
      simp only [map_mul, hwi]; ring
    | _ + 5 => omega
  have hc_val : ∀ k : Fin 4,
      absG (([c0, c1, c2, c3] : List Decic)[k.val]?.getD Decic.ZERO) =
        ∑ i : Fin 21, (rho v2Geometry m w) ^ i.val *
          IOP.U v2Geometry m T w k (r.lines i) := by
    intro k
    obtain ⟨ck, hck, hvk⟩ := hjoint_val k
    rw [hvk]
    apply Finset.sum_congr rfl; intro i _
    rw [v2ScaledLayout_U_eq_circleInvMap T₀ leaves w k (r.lines i)]
    obtain ⟨wi, p0, p1, p2, p3, r0, r1, r2, r3, hwi,
      hr0, hp0, hr1, hp1, hr2, hp2, hr3, hp3, _, _, _, _, vp0, vp1, vp2, vp3⟩ := hcirc i i.isLt
    have hwi' : algebraMap F G (absF wi) = (rho v2Geometry m w) ^ i.val := by
      have := hw_eq i; rwa [hwi, Option.getD_some] at this
    rw [hBword i 0, hBword i 1, hBword i 2, hBword i 3]
    have hklt := k.isLt
    match hk : k.val with
    | 0 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr0); subst er
      simp only [hp0, vp0, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 1 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr1); subst er
      simp only [hp1, vp1, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 2 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr2); subst er
      simp only [hp2, vp2, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 3 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr3); subst er
      simp only [hp3, vp3, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | _ + 4 => omega
  have hL : (orderedResidual r.lines (left v2Geometry m T w)).eval (rho v2Geometry m w) =
      absG c0 + absG c1 * absG r.u + absG c2 * absG r.u ^ 2 + absG c3 * absG r.u ^ 3 -
        absG (joinHalf lo hi 4) := by
    rw [orderedResidual_eval_eq]
    have h0 := hc_val 0; have h1 := hc_val 1; have h2 := hc_val 2; have h3 := hc_val 3
    have h4 := hjoin_val 4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h0 h1 h2 h3
    simp only [show (4 : Fin 5).val = 4 by rfl] at h4
    rw [h0, h1, h2, h3, h4]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [left, mix, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      show Fin.succ (0 : Fin 3) = (1 : Lane) from rfl,
      show Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Lane) from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Lane) from rfl]
    rw [hfold₀]; ring
  have hR : orderedQueryClaim v2Geometry m T w r.lines =
      cubicAt (absG r.v) (fun i => absG (joinHalf lo hi i)) := by
    simp only [orderedQueryClaim, orderedResidual_eval_eq, cubicAt]
    have h0 := hjoin_val 0; have h1 := hjoin_val 1; have h2 := hjoin_val 2; have h3 := hjoin_val 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [rightValue, mix, Vchan, channels, v2Geometry_inv1_eq,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      show Fin.succ (0 : Fin 3) = (1 : Lane) from rfl,
      show Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Lane) from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Lane) from rfl]
    rw [hfold₁]; ring
  obtain ⟨u', eval, _, val⟩ := cubic r.u c0 c1 c2 c3 cu cc0 cc1 cc2 cc3
  rw [ejoint'] at cx
  rw [cx, Result.ok.injEq] at eval
  rw [hL, ← val, ← eval, eq, sub_self, src.claims₁, hR]
  exact ⟨rfl, cy⟩

theorem scaled_ordered_query_weight_nk {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {mid : List Bytes} {v : LastValues}
    (hres : Reservation 64#usize) (hMap : ArrayMapWiden)
    (pay : Payment.Public) (src : SourceNK H pub o b s ks r)
    (w : Coins v2Geometry m)
    (hres_coin : w .residual = absF r.p.rho)
    (hrounds : ∀ k : Fin 6, (w .finalRounds : Fin 6 → F) k = atCoin v.qs k)
    (lrun : LastRunNK H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    CanonF v.q ∧
    Cube.evaluate 6 (orderedQuery v2Geometry (completeAirNK pay.toStatement v2Geometry) m w r.lines)
      (lastPoint v2Geometry m w) = algebraMap F G (absF v.q) := by
  have hprod : ProductCheckNK r.p r.msg r.geo r.w v.qs v.coin v.current v.f v.a v.q := by
    obtain ⟨_, _, _, _, _, _, hp, _⟩ := lrun; exact hp
  obtain ⟨buf, digits, _, _, _, _, _, _, heq_tab, _, _, _, _, _, _, hq_call, _, _, _⟩ := hprod
  obtain ⟨_, _, hdig⟩ := equality_tables_refines hres v.qs cqs heq_tab
  have hgv : GeoValues (Refine.bytes b.val) r.lines r.geo := (source_geometry_nk src).1
  have hpow := rho_powers_of_coin_nk src hres_coin
  have hw_c : ∀ i < 21, ∃ wi, r.w.val[i]? = some wi ∧ CanonF wi := fun i hi => by
    obtain ⟨wi, hwi, cwi, _, _⟩ := hpow i hi; exact ⟨wi, hwi, cwi⟩
  obtain ⟨q', eq', cq', vq'⟩ := query_weight_mle_pairs_refines hMap r.geo v.qs digits r.w
    (Refine.bytes b.val) r.lines hgv cqs hdig hw_c
  rw [hq_call, Result.ok.injEq] at eq'
  subst q'
  refine ⟨cq', ?_⟩
  have hpts : lastPoint v2Geometry m w = fun k => algebraMap F G (atCoin v.qs k) := by
    funext k
    change v2Geometry.e ((w .finalRounds : Fin 6 → F) k) = _
    rw [v2Geometry_e_eq, hrounds k]
  have hq_vec : orderedQuery v2Geometry (completeAirNK pay.toStatement v2Geometry) m w r.lines =
      ∑ i : Fin 21, ((rho v2Geometry m w) ^ i.val) •
        Payment.basisWeight v2Geometry.last (v2Geometry.nodes.z (r.lines i).1) := by
    funext tail
    simp only [orderedQuery, orderedResidual_eval_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      completeAirNK]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm]
  rw [hq_vec, cube_evaluate_sum, vq', map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [cube_evaluate_smul]
  have hbw : Payment.basisWeight v2Geometry.last (v2Geometry.nodes.z (r.lines i).1) =
      bitProdTable 6 (fun k => algebraMap F G (algebraMap M F (iterDouble (k.val + 1) (divisor (r.lines i) 4)))) := by
    funext tail
    have := v2Geometry_queryBasisMatch (r.lines i).1 tail
    have hd4 : divisor ((r.lines i).1, 0) 4 = divisor (r.lines i) 4 := rfl
    rwa [hd4] at this
  rw [hbw, cube_evaluate_bitProd, hpts]
  obtain ⟨wi, hwi, _, _, vwi⟩ := hpow i.val i.isLt
  have hwi' : algebraMap F G (absF (r.w.val[i.val]?.getD Quintic.ZERO)) = (rho v2Geometry m w) ^ i.val := by
    rw [hwi, Option.getD_some, vwi]
  simp only [map_mul, map_prod, map_add, map_sub, map_one, hwi']
  ring

theorem orderedLastWeight_eval_split_nk (D : Geometry M F G) (pay : Payment.Public) (w : Coins D m)
    (ord : Fin 21 → Line₁) :
    (completeAirNK pay.toStatement D).finalEval
        (orderedLastWeight D (completeAirNK pay.toStatement D) m w ord) (lastPoint D m w) =
      Cube.evaluate 6 (folded D (completeAirNK pay.toStatement D) m w) (lastPoint D m w) +
      D.e (w .finalBatch) *
        Cube.evaluate 6 (orderedQuery D (completeAirNK pay.toStatement D) m w ord) (lastPoint D m w) := by
  change Cube.evaluate 6
      (folded D (completeAirNK pay.toStatement D) m w +
        D.e (w .finalBatch) • orderedQuery D (completeAirNK pay.toStatement D) m w ord)
      (lastPoint D m w) = _
  rw [cube_evaluate_add 6, cube_evaluate_smul 6]

theorem scaled_ordered_product_endpoint_nk
    {pay : Payment.Public} {H : Bytes → Block} {pub : PairForestTerminalStatement24}
    {o : Option CanonicalPublicSlices} {b : Slice U8} {s : SolanaDigest}
    {ks : List Bytes} {r : Values} {stops : Stops} {data : Bytes} {z : Digest} {mid : List Bytes}
    {t : Exchange.Trace} {Q : ℕ} {att : Attempt v2Geometry Q}
    (src : SourceNK H pub o b s ks r)
    (ok : parseProof t att.script (Refine.bytes b.val) r.claims stops data = some z)
    (finalC : FinalEvidenceCanonNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (evals : ∀ v, LastRunNK H r s mid v → (∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) →
      let a := packet v2Geometry t att
      (CanonG v.f ∧ CanonG v.a ∧ CanonF v.q) ∧
      a.w .finalBatch = absF v.coin ∧
      (lastPoint v2Geometry m a.w = fun k => algebraMap F G (atCoin v.qs k)) ∧
      (completeAirNK pay.toStatement v2Geometry).finalEval
        (scaledMessages v2Geometry v2ScaledLayout a).final (lastPoint v2Geometry m a.w) = absG v.f ∧
      (completeAirNK pay.toStatement v2Geometry).finalEval
        (orderedLastWeight v2Geometry (completeAirNK pay.toStatement v2Geometry) m a.w r.lines)
        (lastPoint v2Geometry m a.w) = absG v.a + algebraMap F G (absF v.q * absF v.coin)) :
    let a := packet v2Geometry t att
    IOP.Sequential.running (fun j : Fin 6 => quad (a.body .finalRounds j.val))
      (lastPoint v2Geometry m a.w) (startLast v2Geometry a) 6 =
      (completeAirNK pay.toStatement v2Geometry).finalEval
        (scaledMessages v2Geometry v2ScaledLayout a).final (lastPoint v2Geometry m a.w) *
      (completeAirNK pay.toStatement v2Geometry).finalEval
        (orderedLastWeight v2Geometry (completeAirNK pay.toStatement v2Geometry) m a.w r.lines)
        (lastPoint v2Geometry m a.w) := by
  intro a
  obtain ⟨buf, coin, current, qs, f, u, q, enc, draw, cc, log, _, _, arr, cqs, test, eq, _⟩ := finalC
  obtain ⟨hcan, hbatch, hrounds, hmsg, hwt⟩ :=
    evals ⟨qs, coin, current, f, u, q⟩ ⟨buf, enc, draw, cc, log, arr, test, eq⟩ cqs
  have prod := last_comparison_nk test hcan.1 hcan.2.1 hcan.2.2 cc
  have len := src.wire.1.1
  rw [bytes_length] at len
  have ce : Refine.bytes r.cert.val = slice (Refine.bytes b.val) 64472 480 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ec, _⟩ := src.rel
    obtain ⟨d, ed, vd⟩ := leaf_slice b 64472#usize 64952#usize (by decide) (by simp [len])
    unfold sectionAt at ec
    rw [ec, Result.ok.injEq] at ed
    subst d
    exact vd
  have polys : (fun j : Fin 6 => quad (a.body .finalRounds j.val)) = finalPolys (Refine.bytes r.cert.val) := by
    funext i
    rw [finalPolys, ce]
    exact congrArg quad (final_body ok i)
  have start : startLast v2Geometry a = absG r.claim + absG r.rhs * algebraMap F G (absF coin) := by
    have same : a.body .finalBatch 0 = r.claims := claimBytes _ _ _ _ _ _ _ ok
    rw [startLast, same, src.claims₀, src.claims₁, hbatch, v2Geometry_e_eq, mul_comm (absG r.rhs)]
  rw [hmsg, hwt, polys, start, hrounds]
  exact eq.symm.trans prod

theorem cube_evaluate_folded_nk_eq {D : Geometry M F G} (hEmb : D.e = algebraMap F G)
    (hCircle : CircleBasisMatch D) (pay : Payment.Public) (w : Coins D m) :
    let pts : V2.ZK.Concrete.Points := ⟨w .masked, 0, 0, 0, 0, 0, 0⟩
    let ood := points D m w
    let ts : Fin 3 → F := fun k => match k.val with | 0 => ood.1 | 1 => ood.2.1 | _ => ood.2.2
    let rVal : ℕ → F := fun i => if hi : i < 6 then (w .finalRounds : Fin 6 → F) ⟨i, hi⟩ else 0
    let a0 : G := w .fold₀
    let a1 : G := w .fold₁
    let kap : F := w .kappa
    Cube.evaluate 6 (folded D (completeAirNK pay.toStatement D) m w) (lastPoint D m w) =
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
      weights D (completeAirNK pay.toStatement D) m w ((t, v), u) =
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
    simp only [Polynomial.eval_monomial, Fin.cons_zero, Fin.cons_succ, completeAirNK,
      Payment.pointWeights, hC, number_val_eq, hEmb,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Nat.reduceAdd, ↓reduceIte,
      Nat.reduceLT, Nat.reduceEqDiff, pow_zero, pow_one, mul_one]
    simp only [map_add, map_mul, map_pow]
    split_ifs <;> simp only [map_one, map_zero] <;> ring
  have hfold_val : IOP.folded D (completeAirNK pay.toStatement D) m w t =
      (4 : G)⁻¹ * (4 : G)⁻¹ *
      ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
        ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
          weights D (completeAirNK pay.toStatement D) m w ((t, v), u) := by
    unfold IOP.folded dual
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.reduceSub, Nat.reduceMod, pow_zero, pow_one, one_mul, div_eq_mul_inv]
    change (((weights D (completeAirNK pay.toStatement D) m w ((t, 0), 0) +
        a0 * weights D (completeAirNK pay.toStatement D) m w ((t, 0), 3) +
        a0 ^ 2 * weights D (completeAirNK pay.toStatement D) m w ((t, 0), 2) +
        a0 ^ 3 * weights D (completeAirNK pay.toStatement D) m w ((t, 0), 1)) * (4 : G)⁻¹) +
      a1 * ((weights D (completeAirNK pay.toStatement D) m w ((t, 3), 0) +
        a0 * weights D (completeAirNK pay.toStatement D) m w ((t, 3), 3) +
        a0 ^ 2 * weights D (completeAirNK pay.toStatement D) m w ((t, 3), 2) +
        a0 ^ 3 * weights D (completeAirNK pay.toStatement D) m w ((t, 3), 1)) * (4 : G)⁻¹) +
      a1 ^ 2 * ((weights D (completeAirNK pay.toStatement D) m w ((t, 2), 0) +
        a0 * weights D (completeAirNK pay.toStatement D) m w ((t, 2), 3) +
        a0 ^ 2 * weights D (completeAirNK pay.toStatement D) m w ((t, 2), 2) +
        a0 ^ 3 * weights D (completeAirNK pay.toStatement D) m w ((t, 2), 1)) * (4 : G)⁻¹) +
      a1 ^ 3 * ((weights D (completeAirNK pay.toStatement D) m w ((t, 1), 0) +
        a0 * weights D (completeAirNK pay.toStatement D) m w ((t, 1), 3) +
        a0 ^ 2 * weights D (completeAirNK pay.toStatement D) m w ((t, 1), 2) +
        a0 ^ 3 * weights D (completeAirNK pay.toStatement D) m w ((t, 1), 1)) * (4 : G)⁻¹)) * (4 : G)⁻¹ = _
    ring
  rw [hfold_val]
  simp_rw [hwt]
  ring

/-! ## 2. `AbsorbedMatchNK`, `early_absorbed_match_nk`, and `SupertraceCoinsNK` -/

structure AbsorbedMatchNK (H : Bytes → Block) (ks : List Bytes)
    {l : List (Fin (pin8Ks ks).reverse.length)}
    (log : Recorded (Refine.history (pin8H H) (pin8Ks ks)) basisF l)
    (b : Slice U8) (s : SolanaDigest) (r : Values) : Prop where
  ood : ∃ last tail d27 u v w a b' c,
    d27 = H (row27 last tail) ∧
    First H d27 0#u8 0 a u ∧ First H d27 1#u8 0 b' v ∧ First H d27 2#u8 0 c w ∧
    Different u v w ∧ r.p.z = triple u v w ∧
    absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 27 = value d27
  affine : ∃ d30, BatchPrefix H d30 r.g 30 ∧
    absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 30 = value d30
  kappa : ∃ d31, absF r.p.kappa = ordinaryCoin H d31 ∧
    absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 31 = value d31
  fold₀ : ∃ d32, absG r.u = pairedCoin (H (drawKey d32 0)) (H (drawKey d32 1)) ∧
    absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 32 = value d32
  fold₁ : ∃ d33, absG r.v = pairedCoin (H (drawKey d33 0)) (H (drawKey d33 1)) ∧
    absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 33 = value d33
  residual : ∃ d35, absF r.p.rho = ordinaryCoin H d35 ∧
    absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 35 = value d35
  final : ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
    FinalEvidenceNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
    ∀ v, LastRunNK H r s mid v →
      (∃ d49, absF v.coin = ordinaryCoin H d49 ∧
        absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 49 = value d49) ∧
      (∀ idx : Fin 6, ∃ dj, atCoin v.qs idx = ordinaryCoin H dj ∧
        absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) (50 + idx.val) = value dj)

theorem absorbed_at_nk {H : Bytes → Block} {ks pre mid : List Bytes} {b : Slice U8} {s : SolanaDigest}
    {r : Values} {stops : Stops} {l : List (Fin (pin8Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin8H H) (pin8Ks ks)) basisF l} {j : Script ks.reverse.length}
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (np : pre.length = preparedSize stops) (nm : mid.length = 21)
    (hpair_r : r.p.alpha.val = [r.u, r.v])
    (pb : PrepBlocks H pre stops r.p r.g) (pos : Positions stops j)
    (same : ∀ p ∈ (.copy, 0) :: rows.map stageOf,
      input (Refine.history (pin8H H) (pin8Ks ks)) (script log p.1 p.2).pos =
      input (Refine.history (pin8H H) (pin8Ks ks))
        (castScript (by simp [pin8Ks] : ks.reverse.length = (pin8Ks ks).reverse.length) j p.1 p.2).pos) :
    AbsorbedMatchNK H ks log b s r := by
  have hlenEq : ks.reverse.length = (pin8Ks ks).reverse.length := by simp [pin8Ks]
  let sk : Script (pin8Ks ks).reverse.length := script log
  let k0 : Script ks.reverse.length := castScript hlenEq.symm sk
  have same0 : ∀ p ∈ (.copy, 0) :: rows.map stageOf,
      input (Refine.history H ks) (k0 p.1 p.2).pos =
      input (Refine.history H ks) (j p.1 p.2).pos := by
    intro q hq
    have hq' : input (Refine.history (pin8H H) (pin8Ks ks)) (sk q.1 q.2).pos =
        input (Refine.history (pin8H H) (pin8Ks ks)) (castScript hlenEq j q.1 q.2).pos := same q hq
    rw [← mapTrace8_history, ← castScript_input hlenEq.symm _ sk,
        castScript_input hlenEq _ j, mapTrace8_input, mapTrace8_input] at hq'
    exact swapHeader8_injective hq'
  have habEq : ∀ row,
      output (Refine.history (pin8H H) (pin8Ks ks)) (sk (stageOf row).1 (stageOf row).2).pos =
      output (Refine.history H ks) (k0 (stageOf row).1 (stageOf row).2).pos := by
    intro row
    rw [← mapTrace8_history, ← castScript_output hlenEq.symm _ sk]
    exact mapTrace8_output (Refine.history H ks) (k0 (stageOf row).1 (stageOf row).2).pos
  let post := mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H
  have hks : ks = pre ++ post := by rw [order, List.append_assoc]
  have sameRow (row : ℕ) (hmem : row ∈ rows) :
      input (Refine.history H ks) (k0 (stageOf row).1 (stageOf row).2).pos =
      input (Refine.history H ks) (j (stageOf row).1 (stageOf row).2).pos :=
    same0 (stageOf row) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨row, hmem, rfl⟩))
  obtain ⟨_, _, slots, p49, p50⟩ := pos
  obtain ⟨p27, p30, p31, p32, p33, _, p35, _⟩ := slots
  constructor
  · obtain ⟨last, tail, u, v, w, ca, cb, cc, hreq, fa, fb, fc, diff, hpz⟩ := pb.ood post
    rw [← hks] at hreq
    refine ⟨last, tail, H (row27 last tail), u, v, w, ca, cb, cc, rfl, fa, fb, fc, diff, hpz, ?_⟩
    exact (habEq 27).trans (request_value hreq p27 (sameRow 27 (by decide)))
  · obtain ⟨k30, hreq, hpref⟩ := pb.affine post
    rw [← hks] at hreq
    exact ⟨H k30, hpref, (habEq 30).trans (request_value hreq p30 (sameRow 30 (by decide)))⟩
  · obtain ⟨k31, hreq, hkap⟩ := pb.kappa post
    rw [← hks] at hreq
    exact ⟨H k31, hkap, (habEq 31).trans (request_value hreq p31 (sameRow 31 (by decide)))⟩
  · obtain ⟨k32, u, v, hpair, hreq, hu⟩ := pb.fold₀ post
    rw [hpair_r, List.cons.injEq, List.cons.injEq] at hpair
    have hu' : u = r.u := hpair.1.symm
    rw [← hks] at hreq
    exact ⟨H k32, hu' ▸ hu, (habEq 32).trans (request_value hreq p32 (sameRow 32 (by decide)))⟩
  · obtain ⟨k33, u, v, hpair, hreq, hv⟩ := pb.fold₁ post
    rw [hpair_r, List.cons.injEq, List.cons.injEq] at hpair
    have hv' : v = r.v := hpair.2.1.symm
    rw [← hks] at hreq
    exact ⟨H k33, hv' ▸ hv, (habEq 33).trans (request_value hreq p33 (sameRow 33 (by decide)))⟩
  · obtain ⟨k35, hreq, hrho⟩ := pb.residual post
    rw [← hks] at hreq
    exact ⟨H k35, hrho, (habEq 35).trans (request_value hreq p35 (sameRow 35 (by decide)))⟩
  · intro pre' mid' order' fin' v lrun
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, nm', good', _⟩ := fin'
    have hpre_len : pre'.length = preparedSize stops := by
      have hlen1 := congrArg List.length order
      have hlen2 := congrArg List.length order'
      simp only [List.length_append] at hlen1 hlen2
      omega
    obtain ⟨data, henc, hcoin, _, hmid', hcoins, _, _⟩ := lrun
    let st : State := { state := r.p.state, hash := s }
    let key := absorbKey st ROW_CLAIMS (Array.to_slice data)
    let d49 := H key
    let st' : State := { st with state := H (suffix d49 2) }
    let start := absG r.claim + absG r.rhs * algebraMap F G (absF v.coin)
    let run := readFinal H (Refine.bytes r.cert.val) 6 0 st' start
    have h49_req : RequestAt ks (preparedSize stops) key := by
      refine ⟨pre', suffix d49 1 :: suffix d49 2 :: (run.calls ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H),
        ?_, hpre_len⟩
      rw [order', hmid']
      simp [st, key, d49, st', start, run]
    constructor
    · refine ⟨d49, hcoin, ?_⟩
      have hstage49 : stageOf 49 = (.finalBatch, 0) := by decide
      have hs49 := sameRow 49 (by decide)
      rw [hstage49] at hs49
      have hab := request_value h49_req p49 hs49
      change output (Refine.history (pin8H H) (pin8Ks ks)) (script log (stageOf 49).1 (stageOf 49).2).pos = value d49
      rw [habEq 49, hstage49]
      exact hab
    · intro idx
      have good0 : ∀ k < 6, WellFormed (slice (Refine.bytes r.cert.val) (80 * (0 + k)) 80) := by
        intro k hk; simpa using good' k hk
      have hord_run : ks = (pre' ++ [key, suffix d49 1, suffix d49 2]) ++
          run.calls ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H := by
        rw [order', hmid']
        simp [st, key, d49, st', start, run]
      obtain ⟨kj, hreqj, hcoinj⟩ := readFinal_at H (Refine.bytes r.cert.val) 6 0 st' start good0
        ks (pre' ++ [key, suffix d49 1, suffix d49 2])
        (callsOf (Observed.merged_merkle_f5 b r.p r.root s) H) hord_run idx.val idx.isLt
      rw [← hcoins] at hcoinj
      have hat : atCoin v.qs idx = ordinaryCoin H (H kj) := at_coin_get v.qs idx hcoinj
      have hlen_pref : (pre' ++ [key, suffix d49 1, suffix d49 2]).length + 3 * idx.val =
          preparedSize stops + 3 + 3 * idx.val := by
        simp [hpre_len]
      rw [hlen_pref] at hreqj
      have hmem : 50 + idx.val ∈ rows := by simp [rows]; omega
      have hstage : stageOf (50 + idx.val) = (.finalRounds, idx.val) := by
        simp only [stageOf, show 50 + idx.val - 50 = idx.val by omega]
        split_ifs <;> first | omega | rfl
      have hsj := sameRow (50 + idx.val) hmem
      rw [hstage] at hsj
      have hab := request_value hreqj (p50 idx.val idx.isLt) hsj
      refine ⟨H kj, hat, ?_⟩
      change output (Refine.history (pin8H H) (pin8Ks ks))
        (script log (stageOf (50 + idx.val)).1 (stageOf (50 + idx.val)).2).pos = value (H kj)
      rw [habEq (50 + idx.val), hstage]
      exact hab

private theorem castScript_foldlM_nk {Q₁ Q₂ : ℕ} (h : Q₁ = Q₂) (H : Bytes → Block) (ks : List Bytes)
    (j : Script Q₁) (x claims : Bytes) (stops : Stops) (rs : List ℕ) (st : Digest) :
    rs.foldlM (Sequential.step (Refine.history (pin8H H) (pin8Ks ks)) (castScript h j) x claims stops) st =
    rs.foldlM (Sequential.step (Refine.history H ks) j x claims stops) st := by
  subst h
  induction rs generalizing st with
  | nil => rw [List.foldlM_nil, List.foldlM_nil]
  | cons r' tl ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    have hstep : Sequential.step (Refine.history (pin8H H) (pin8Ks ks)) (castScript rfl j) x claims stops st r' =
        Sequential.step (Refine.history H ks) j x claims stops st r' := by
      rw [castScript_step, ← mapTrace8_history, step_mapTrace8]
    rw [hstep]
    cases Sequential.step (Refine.history H ks) j x claims stops st r' with
    | none => simp only [Option.bind_eq_bind, Option.bind_none]
    | some nxt => simp only [Option.bind_eq_bind, Option.bind_some]; exact ih nxt

theorem early_absorbed_match_nk {H : Bytes → Block} {ks : List Bytes} {x claims data : Bytes}
    {stops : Stops} {z : Digest} {l : List (Fin (pin8Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin8H H) (pin8Ks ks)) basisF l}
    {init : Bytes} {tagged rest : List Bytes} {last : Block}
    (hks : ks = (init :: tagged) ++ rest) (hnt : tagged.length = 81)
    (chain : TaggedChain H x 0 27 (H init) last tagged)
    (hinit : init = pin8Header ++ data ++ slice x 16 32)
    (ok : parseProof (Refine.history (pin8H H) (pin8Ks ks)) (script log) x claims stops data = some z) :
    ∀ r < 27, ∃ kr, tagged[3 * r]? = some kr ∧
      absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) r = value (H kr) := by
  have hlen_ks : 82 ≤ ks.length := by rw [hks]; simp [hnt]
  have hlenEq : ks.reverse.length = (pin8Ks ks).reverse.length := by simp [pin8Ks]
  let mkScript : Script ks.reverse.length := fun st idx =>
    let p : ℕ :=
      match st with
      | .copy => if idx = 0 then 0 else 1 + 3 * (idx - 1)
      | .theta => 13
      | .equality => 16 + 3 * idx
      | .mu => 46
      | .eta => 49
      | .masked => 52 + 3 * idx
      | _ => 0
    ⟨⟨if h : p < ks.reverse.length then p else 0, by
        split_ifs with h
        · exact h
        · rw [List.length_reverse]; omega⟩,
      value (H init), value (H init), []⟩
  have hmk_early : ∀ r < 27, (mkScript (stageOf r).1 (stageOf r).2).pos.val = 1 + 3 * r := by
    intro r hr
    have hlt : 1 + 3 * r < ks.reverse.length := by rw [List.length_reverse]; omega
    have hpos : (match (stageOf r).1 with
      | .copy => if (stageOf r).2 = 0 then 0 else 1 + 3 * ((stageOf r).2 - 1)
      | .theta => 13
      | .equality => 16 + 3 * (stageOf r).2
      | .mu => 46
      | .eta => 49
      | .masked => 52 + 3 * (stageOf r).2
      | _ => 0) = 1 + 3 * r := by
      interval_cases r <;> decide
    dsimp only [mkScript]
    rw [hpos, dite_eq_left hlt]
  have hsteps0 := chain.steps claims stops ks [init] rest (by simpa using hks) mkScript
    (fun r _ hr => by simpa using hmk_early r hr)
  have hsteps1 : (List.range' 0 27).foldlM
      (Sequential.step (Refine.history (pin8H H) (pin8Ks ks)) (castScript hlenEq mkScript) x claims stops)
      (value (H init)) = some (value last) :=
    (castScript_foldlM_nk hlenEq H ks mkScript x claims stops (List.range' 0 27) (value (H init))).trans hsteps0
  unfold parseProof at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, hfmt_ok, _, _, d0, hd0, hfold⟩ := ok
  have hpub_len : data.length = 2037 := by
    by_contra hne; simp [guard, hne] at hfmt_ok
  have hx_len : x.length = 65372 := by
    by_contra hne
    have hf : ¬ format x := fun h => hne h.1
    simp [guard, hf] at hfmt_ok
  have hroot_len : (slice x 16 32).length = 32 := by simp [slice, hx_len]
  have hsw : swapHeader8 init = header ++ data ++ slice x 16 32 := by
    rw [hinit]
    exact swapHeader8_pin8Initial data (slice x 16 32) hpub_len hroot_len
  rw [← hsw] at hd0
  have hd0_val : d0 = value (H init) := by
    have h1 := history_lookup_eq hd0
    simpa [pin8H, swapHeader8_involutive] using h1
  subst hd0_val
  have hrows_split : rows = List.range' 0 27 ++ (27 :: List.range' 30 6 ++ List.range' 49 7) := by
    decide
  rw [hrows_split, List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
  obtain ⟨u1, hfold1, _⟩ := hfold
  obtain ⟨hab_eq, _⟩ := foldlM_det hfold1 hsteps1
  intro r hr
  have hmem : r ∈ List.range' 0 27 := by simp; omega
  have hab_r := hab_eq r hmem
  have hkr_lt : 3 * r < tagged.length := by omega
  refine ⟨tagged[3 * r], List.getElem?_eq_getElem hkr_lt, ?_⟩
  have hreq : RequestAt ks (1 + 3 * r) tagged[3 * r] := by
    refine ⟨init :: tagged.take (3 * r), tagged.drop (3 * r + 1) ++ rest, ?_, by simp; omega⟩
    have hsplit : tagged = tagged.take (3 * r) ++ tagged[3 * r] :: tagged.drop (3 * r + 1) := by
      have := List.take_append_drop (3 * r) tagged
      rw [List.drop_eq_getElem_cons hkr_lt] at this
      exact this.symm
    rw [hks, List.cons_append]
    congr 1
    have hta : tagged ++ rest = (tagged.take (3 * r) ++ tagged[3 * r] :: tagged.drop (3 * r + 1)) ++ rest :=
      congrArg (· ++ rest) hsplit
    rw [List.append_assoc, List.cons_append] at hta
    exact hta
  rw [hab_r]
  have hout : output (Refine.history (pin8H H) (pin8Ks ks))
      (castScript hlenEq mkScript (stageOf r).1 (stageOf r).2).pos =
      output (Refine.history H ks) (mkScript (stageOf r).1 (stageOf r).2).pos := by
    rw [castScript_output, ← mapTrace8_history]
    exact mapTrace8_output (Refine.history H ks) (mkScript (stageOf r).1 (stageOf r).2).pos
  exact hout.trans (request_value hreq (hmk_early r hr) rfl)

structure SupertraceCoinsNK {Q : ℕ} (H : Bytes → Block)
    (b : Slice U8) (s : SolanaDigest) (ks : List Bytes) (r : Values)
    (t : Exchange.Trace) {l_t : List (Fin Q)} (log_t : Recorded t v2EquivFDec l_t)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome)
    (leaves : Leaves Bytes) : Prop where
  outside : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
            let pts := points v2Geometry m a.w
            pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2
  ood_onCircle : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
                 let pts := points v2Geometry m a.w
                 let ts : Fin 3 → F := fun k => match k.val with | 0 => pts.1 | 1 => pts.2.1 | _ => pts.2.2
                 ∀ k : Fin 3, ∃ pt, r.p.z.val[k.val]? = some pt ∧ onCircle (ts k) pt
  affine : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
           ∀ j : Fin 29, ∃ z, r.g.val[j.val + 1]? = some z ∧ CanonG z ∧
             (a.w .affineBatch : Coeff G) j = absG z
  kappa : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
          a.w .kappa = absF r.p.kappa
  fold₀ : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
          (a.w .fold₀ : G) = absG r.u
  fold₁ : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
          (a.w .fold₁ : G) = absG r.v
  residual : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
             a.w .residual = absF r.p.rho
  finalBatch : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
    ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidenceNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v, LastRunNK H r s mid v → a.w .finalBatch = absF v.coin
  finalRounds : let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
    ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidenceNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v, LastRunNK H r s mid v → ∀ j : Fin 6, (a.w .finalRounds : Fin 6 → F) j = atCoin v.qs j

private theorem v2PackingDec_affine_apply_symm_nk (c : Coeff G) (j : Fin 29) :
    c j = algebraMap F G ((inRounds v2EquivFDec v2Geometry v2PackingDec .affineBatch).symm c
        (⟨2 * j.val, by omega⟩ : Fin 58)) +
      AdjoinRoot.root (quadratic F) *
        algebraMap F G ((inRounds v2EquivFDec v2Geometry v2PackingDec .affineBatch).symm c
          (⟨2 * j.val + 1, by omega⟩ : Fin 58)) := by
  have h : (v2PackingDec .affineBatch) ((v2PackingDec .affineBatch).symm c) = c :=
    Equiv.apply_symm_apply (v2PackingDec .affineBatch) c
  calc c j = (v2PackingDec .affineBatch) ((v2PackingDec .affineBatch).symm c) j := by rw [h]
    _ = _ := by rw [inRounds_v2PackingDec]; exact pairToG_apply _ _

private theorem v2PackingDec_fold₀_apply_nk (f : Fin 2 → F) :
    (v2PackingDec .fold₀ f : G) =
      algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
  pairToG_apply (f 0) (f 1)

private theorem v2PackingDec_fold₁_apply_nk (f : Fin 2 → F) :
    (v2PackingDec .fold₁ f : G) =
      algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
  pairToG_apply (f 0) (f 1)

theorem supertrace_coins_nk {Q : ℕ} {H : Bytes → Block} {b : Slice U8} {s : SolanaDigest}
    {ks : List Bytes} {r : Values} {x data : Bytes} {stops : Stops} {z : Digest}
    {t : Exchange.Trace}
    {l₀ : List (Fin (pin8Ks ks).reverse.length)}
    {log₀ : Recorded (Refine.history (pin8H H) (pin8Ks ks)) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ pin8H H) (pin8Ks ks))
    (ok₀ : parseProof (Refine.history (pin8H H) (pin8Ks ks)) (script log₀) x r.claims stops data = some z)
    (ok_t : parseProof t (script log_t) x r.claims stops data = some z)
    (valid_t : StopsValid v2EquivFDec t (script log_t) stops)
    (hab_eq : ∀ row ∈ rows,
      absorbed t (script log_t) row = absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log₀) row)
    (ab : AbsorbedMatchNK H ks log₀ b s r)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome)
    (leaves : Leaves Bytes) :
    SupertraceCoinsNK H b s ks r t log_t success leaves := by
  let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have exec := Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hred_eq (w : Digest) : RO.reduce v2EquivFDec w = RO.reduce sampleBasis w := by
    rw [← basisF_eq_v2EquivFDec]; exact reduce_basis w
  obtain ⟨last, tail, d27, u, v, w, ca, cb, cc, _, fa, fb, fc, diff, hpz, hab27₀⟩ := ab.ood
  have hab27_t : absorbed t (script log_t) 27 = value d27 := (hab_eq 27 (by decide)).trans hab27₀
  have ho0 := ood_coord_supertrace ord uniq hc hsub ok₀ ok_t valid_t success leaves hab27₀ hab27_t
    (0 : Fin 3) 0#u8 rfl (pin8H_first fa)
  have ho1 := ood_coord_supertrace ord uniq hc hsub ok₀ ok_t valid_t success leaves hab27₀ hab27_t
    (1 : Fin 3) 1#u8 rfl (pin8H_first fb)
  have ho2 := ood_coord_supertrace ord uniq hc hsub ok₀ ok_t valid_t success leaves hab27₀ hab27_t
    (2 : Fin 3) 2#u8 rfl (pin8H_first fc)
  have hpts : points v2Geometry m a.w = (((v2PackingDec .ood).symm (a.w .ood) (0 : Fin 3)).val,
      ((v2PackingDec .ood).symm (a.w .ood) (1 : Fin 3)).val,
      ((v2PackingDec .ood).symm (a.w .ood) (2 : Fin 3)).val) := by
    unfold points; rcases a.w .ood with ⟨p1, p2, p3⟩; rfl
  have houtside : let pts := points v2Geometry m a.w
      pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2 := by
    dsimp only; rw [hpts, ho0, ho1, ho2]
    exact distinct_params (pin8H_first fa).2.2.2.2 (pin8H_first fb).2.2.2.2 (pin8H_first fc).2.2.2.2 diff
  have hood_onCircle : let pts := points v2Geometry m a.w
      let ts : Fin 3 → F := fun k => match k.val with | 0 => pts.1 | 1 => pts.2.1 | _ => pts.2.2
      ∀ k : Fin 3, ∃ pt, r.p.z.val[k.val]? = some pt ∧ onCircle (ts k) pt := by
    intro _ _ k
    fin_cases k
    · refine ⟨u, by rw [hpz]; rfl, ?_⟩
      change onCircle (points v2Geometry m a.w).1 u
      rw [hpts, ho0]; exact (pin8H_first fa).2.2.2.2
    · refine ⟨v, by rw [hpz]; rfl, ?_⟩
      change onCircle (points v2Geometry m a.w).2.1 v
      rw [hpts, ho1]; exact (pin8H_first fb).2.2.2.2
    · refine ⟨w, by rw [hpz]; rfl, ?_⟩
      change onCircle (points v2Geometry m a.w).2.2 w
      rw [hpts, ho2]; exact (pin8H_first fc).2.2.2.2
  obtain ⟨d30, hpref, hab30₀⟩ := ab.affine
  have hab30_t : absorbed t (script log_t) 30 = value d30 := (hab_eq 30 (by decide)).trans hab30₀
  have haffine : ∀ j : Fin 29, ∃ gv, r.g.val[j.val + 1]? = some gv ∧ CanonG gv ∧
      (a.w .affineBatch : Coeff G) j = absG gv := by
    intro j
    obtain ⟨gv, hgv, cgv, vgv⟩ := pin8H_batchPrefix hpref (j.val + 1) (by omega)
    refine ⟨gv, hgv, cgv, ?_⟩
    have hstream := exec.groups .affineBatch (by decide) (by decide)
    let k0 : Fin 58 := ⟨2 * j.val, by omega⟩
    let k1 : Fin 58 := ⟨2 * j.val + 1, by omega⟩
    obtain ⟨y0, hy0, r0⟩ := hstream k0
    obtain ⟨y1, hy1, r1⟩ := hstream k1
    have p0 := probe_affine_supertrace ord uniq hc hsub ok₀ ok_t k0 hab30₀ hab30_t
    have p1 := probe_affine_supertrace ord uniq hc hsub ok₀ ok_t k1 hab30₀ hab30_t
    have ey0 := Option.some.inj (hy0.symm.trans p0)
    have ey1 := Option.some.inj (hy1.symm.trans p1)
    rw [ey0] at r0; rw [ey1] at r1
    have hf := v2PackingDec_affine_apply_symm_nk (a.w .affineBatch) j
    have hr0 := r0.symm.trans (hred_eq _)
    have hr1 := r1.symm.trans (hred_eq _)
    have e0 : k0.val / 2 + 1 = j.val + 1 := by dsimp [k0]; omega
    have m0 : (k0.val % 2).toUInt8 = 0 := by
      have : k0.val % 2 = 0 := by dsimp [k0]; omega
      rw [this]; decide
    have e1 : k1.val / 2 + 1 = j.val + 1 := by dsimp [k1]; omega
    have m1 : (k1.val % 2).toUInt8 = 1 := by
      have : k1.val % 2 = 1 := by dsimp [k1]; omega
      rw [this]; decide
    change (a.w .affineBatch : Coeff G) j = absG gv
    rw [hf, hr0, hr1, e0, m0, e1, m1, vgv]
    unfold V2.Refine.weight
    rw [ite_eq_right (by omega), pairedCoin]
  obtain ⟨d31, hkap, hab31₀⟩ := ab.kappa
  have hab31_t : absorbed t (script log_t) 31 = value d31 := (hab_eq 31 (by decide)).trans hab31₀
  have hkappa : a.w .kappa = absF r.p.kappa := by
    obtain ⟨y, hy, ry⟩ := exec.groups .kappa (by decide) (by decide) (0 : Fin 1)
    have hs : Single .kappa := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .kappa) hs (0 : Fin 1) (0 : Fin 1) rfl hab31₀ hab31_t
    have ey := Option.some.inj (hy.symm.trans p)
    subst ey
    have ha : (a.w .kappa : F) = (inRounds v2EquivFDec v2Geometry v2PackingDec .kappa).symm (a.w .kappa) (0 : Fin 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .kappa) (a.w .kappa)).symm
    change (a.w .kappa : F) = absF r.p.kappa
    rw [ha, ← ry, hred_eq, hkap, ← pin8H_ordinaryCoin H d31, ordinaryCoin]
  obtain ⟨d35, hrho, hab35₀⟩ := ab.residual
  have hab35_t : absorbed t (script log_t) 35 = value d35 := (hab_eq 35 (by decide)).trans hab35₀
  have hresidual : a.w .residual = absF r.p.rho := by
    obtain ⟨y, hy, ry⟩ := exec.groups .residual (by decide) (by decide) (0 : Fin 1)
    have hs : Single .residual := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .residual) hs (0 : Fin 1) (0 : Fin 1) rfl hab35₀ hab35_t
    have ey := Option.some.inj (hy.symm.trans p)
    subst ey
    have ha : (a.w .residual : F) = (inRounds v2EquivFDec v2Geometry v2PackingDec .residual).symm (a.w .residual) (0 : Fin 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .residual) (a.w .residual)).symm
    change (a.w .residual : F) = absF r.p.rho
    rw [ha, ← ry, hred_eq, hrho, ← pin8H_ordinaryCoin H d35, ordinaryCoin]
  obtain ⟨d32, hu, hab32₀⟩ := ab.fold₀
  have hab32_t : absorbed t (script log_t) 32 = value d32 := (hab_eq 32 (by decide)).trans hab32₀
  have hfold₀ : (a.w .fold₀ : G) = absG r.u := by
    have hstream := exec.groups .fold₀ (by decide) (by decide)
    obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
    obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
    have p0 := probe_fold_supertrace ord uniq hc hsub ok₀ ok_t (r := 32) (.inl rfl) (i := .fold₀) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab32₀ hab32_t
    have p1 := probe_fold_supertrace ord uniq hc hsub ok₀ ok_t (r := 32) (.inl rfl) (i := .fold₀) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab32₀ hab32_t
    have ey0 := Option.some.inj (hy0.symm.trans p0)
    have ey1 := Option.some.inj (hy1.symm.trans p1)
    subst ey0 ey1
    let f : Fin 2 → F := (inRounds v2EquivFDec v2Geometry v2PackingDec .fold₀).symm (a.w .fold₀)
    have hf : (a.w .fold₀ : G) = algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .fold₀) (a.w .fold₀)).symm.trans (v2PackingDec_fold₀_apply_nk f)
    have hr0 : f 0 = RO.reduce sampleBasis (value (H (drawKey d32 0))) :=
      r0.symm.trans ((hred_eq _).trans (congrArg (fun b => RO.reduce sampleBasis (value b)) (pin8H_drawKey H d32 0)))
    have hr1 : f 1 = RO.reduce sampleBasis (value (H (drawKey d32 1))) :=
      r1.symm.trans ((hred_eq _).trans (congrArg (fun b => RO.reduce sampleBasis (value b)) (pin8H_drawKey H d32 1)))
    change (a.w .fold₀ : G) = absG r.u
    rw [hf, hr0, hr1, hu, pairedCoin]
  obtain ⟨d33, hv, hab33₀⟩ := ab.fold₁
  have hab33_t : absorbed t (script log_t) 33 = value d33 := (hab_eq 33 (by decide)).trans hab33₀
  have hfold₁ : (a.w .fold₁ : G) = absG r.v := by
    have hstream := exec.groups .fold₁ (by decide) (by decide)
    obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
    obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
    have p0 := probe_fold_supertrace ord uniq hc hsub ok₀ ok_t (r := 33) (.inr rfl) (i := .fold₁) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab33₀ hab33_t
    have p1 := probe_fold_supertrace ord uniq hc hsub ok₀ ok_t (r := 33) (.inr rfl) (i := .fold₁) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab33₀ hab33_t
    have ey0 := Option.some.inj (hy0.symm.trans p0)
    have ey1 := Option.some.inj (hy1.symm.trans p1)
    subst ey0 ey1
    let f : Fin 2 → F := (inRounds v2EquivFDec v2Geometry v2PackingDec .fold₁).symm (a.w .fold₁)
    have hf : (a.w .fold₁ : G) = algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .fold₁) (a.w .fold₁)).symm.trans (v2PackingDec_fold₁_apply_nk f)
    have hr0 : f 0 = RO.reduce sampleBasis (value (H (drawKey d33 0))) :=
      r0.symm.trans ((hred_eq _).trans (congrArg (fun b => RO.reduce sampleBasis (value b)) (pin8H_drawKey H d33 0)))
    have hr1 : f 1 = RO.reduce sampleBasis (value (H (drawKey d33 1))) :=
      r1.symm.trans ((hred_eq _).trans (congrArg (fun b => RO.reduce sampleBasis (value b)) (pin8H_drawKey H d33 1)))
    change (a.w .fold₁ : G) = absG r.v
    rw [hf, hr0, hr1, hv, pairedCoin]
  have hfinB : ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidenceNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v', LastRunNK H r s mid v' → a.w .finalBatch = absF v'.coin := by
    intro pre mid order fin v' lrun
    obtain ⟨d49, hcoin, hab49₀⟩ := (ab.final pre mid order fin v' lrun).1
    have hab49_t : absorbed t (script log_t) 49 = value d49 := (hab_eq 49 (by decide)).trans hab49₀
    obtain ⟨y, hy, ry⟩ := exec.groups .finalBatch (by decide) (by decide) (0 : Fin 1)
    have hs : Single .finalBatch := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .finalBatch) hs (0 : Fin 1) (0 : Fin 1) rfl hab49₀ hab49_t
    have ey := Option.some.inj (hy.symm.trans p)
    subst ey
    have ha : (a.w .finalBatch : F) = (inRounds v2EquivFDec v2Geometry v2PackingDec .finalBatch).symm (a.w .finalBatch) (0 : Fin 1) :=
      (Equiv.apply_symm_apply (v2PackingDec .finalBatch) (a.w .finalBatch)).symm
    change (a.w .finalBatch : F) = absF v'.coin
    rw [ha, ← ry, hred_eq, hcoin, ← pin8H_ordinaryCoin H d49, ordinaryCoin]
  have hfinR : ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidenceNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v', LastRunNK H r s mid v' → ∀ j : Fin 6, (a.w .finalRounds : Fin 6 → F) j = atCoin v'.qs j := by
    intro pre mid order fin v' lrun j
    obtain ⟨dj, hqj, habj₀⟩ := (ab.final pre mid order fin v' lrun).2 j
    have hmem : 50 + j.val ∈ rows := by simp [rows]; omega
    have habj_t : absorbed t (script log_t) (50 + j.val) = value dj := (hab_eq (50 + j.val) hmem).trans habj₀
    obtain ⟨y, hy, ry⟩ := exec.finalWords j
    have hs : Single .finalRounds := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .finalRounds) hs j (0 : Fin 1) rfl habj₀ habj_t
    have ey := Option.some.inj (hy.symm.trans p)
    subst ey
    rw [← ry, hred_eq, hqj, ← pin8H_ordinaryCoin H dj, ordinaryCoin]
  exact ⟨houtside, hood_onCircle, haffine, hkappa, hfold₀, hfold₁, hresidual, hfinB, hfinR⟩

/-! ## 3. Supertrace assembly for V2-PIN-8 (`source_log_with_queries_nk` .. `supertrace_folded_weight_nk`) -/

private theorem source_log_with_queries_nk {H : Bytes → Block} (h : SHA H)
    {pub o b s data} (inputs : PublicMatch pub o data)
    (ok : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      sha pub o b s = Result.ok (.Ok ())) :
    let ks := RequestsNK pub o b s H
    ∃ r : Values,
      SourceNK H pub o b s ks r ∧
      (∃ pre mid,
        ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H ∧
        FinalEvidenceCanonNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid) ∧
      ∃ (l : List (Fin (pin8Ks ks).reverse.length))
        (log : Recorded (Refine.history (pin8H H) (pin8Ks ks)) basisF l)
        (stops : Stops) (z : Digest),
        l.length ≤ 91 ∧
        parseProof (Refine.history (pin8H H) (pin8Ks ks)) (script log) (Refine.bytes b.val) r.claims stops data = some z ∧
        StopsValid basisF (Refine.history (pin8H H) (pin8Ks ks)) (script log) stops ∧
        ScanTest (Refine.history (pin8H H) (pin8Ks ks))
          (absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 34) stops.scan r.p.queries ∧
        AbsorbedMatchNK H ks log b s r ∧
        ∃ (st34 : State) (final_msg : Slice U8) (t5 : State) (l34 : List Bytes),
          final_msg.val.length < 2 ^ 32 ∧
          Returns H (Observed.TranscriptF5_queries st34 34#u8 final_msg) (.Ok r.p.queries, t5) l34 ∧
          l34.length = width34 stops ∧
          absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 34 =
            value (H (absorbKey st34 34#u8 final_msg)) ∧
          (∀ k ∈ l34, k ∈ ks ∧ k.length ≠ 2143) := by
  intro ks
  have valid := verifier_format_nk pub o b s ok
  have len := valid.1.1; rw [bytes_length] at len
  have hret := returns_verify_nk H pub o b s ok
  obtain ⟨p, g, msg, claim, rhs, geo, cert, w, root, rel, prepE, finE, treesE, order⟩ :=
    verifier_segments_nk H h pub o b s ks hret
  let pre := callsOf (plan_prep_nk pub o b s (Array.repeat 30#usize Decic.ZERO)) H
  let mid := callsOf (plan_final_nk p msg claim rhs geo cert s w) H
  have prep : Returns H (plan_prep_nk pub o b s (Array.repeat 30#usize Decic.ZERO)) (.Ok p, g) pre :=
    ⟨prepE, rfl⟩
  have finR : Returns H (plan_final_nk p msg claim rhs geo cert s w) (.Ok ()) mid :=
    ⟨finE, rfl⟩
  have ce : Refine.bytes cert.val = slice (Refine.bytes b.val) 64472 480 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ec, _⟩ := rel
    obtain ⟨a, ea, va⟩ := leaf_slice b 64472#usize 64952#usize (by decide) (by simp [len])
    unfold sectionAt at ec; rw [ec, Result.ok.injEq] at ea; subst a; exact va
  have cert_size : cert.val.length = 480 := by
    have e := congrArg List.length ce
    simp only [slice, List.length_take, List.length_drop, bytes_length, len] at e; exact e
  have phases := prep_phases_nk H h pub o b s _ _ p _ len prep
  have coins := prepared_coins h phases len
  have cp := prepared_canonical_nk H h pub o b s _ g p pre valid coins.1 prep
  have cr := relation_canonical coins rel
  obtain ⟨u, v, arr, cc, folds⟩ := two_folds valid rel cp coins.2.2.1
  have finC := final_evidence_canon_nk H h p msg claim rhs geo cert s w mid finR cc cr cert_size
  have fin := final_evidence_nk_of_canon finC
  have ord_assoc := order.trans (List.append_assoc _ _ _)
  obtain ⟨lines, good⟩ : ∃ lines, Sampled H ks b p.queries lines := by
    rw [ord_assoc]
    exact sampled_nk H h pub o b s _ _ p _ _ valid prep
  obtain ⟨cl, z, hcl_eq, _, c₀, c₁, finish⟩ := final_positions_nk fin cc cr _ ce _ _ _ order
  subst hcl_eq
  let r : Values := ⟨p, g, msg, claim, rhs, geo, cert, w, root, lines, u, v⟩
  have src : SourceNK H pub o b s ks r :=
    ⟨valid, coins, good, rel, ⟨cp, cc, cr⟩, arr, folds, c₀, c₁, pre, mid, order, prep, fin, treesE⟩
  obtain ⟨sz, head⟩ := initial_match_nk h inputs len prep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, nm, _⟩ := fin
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
  have z_seg := one_short h stops 35#u8 (by decide) (by simp) (frame35 (Refine.bytes b.val)) r35
  have u27 := o_seg scan
  have u34 := q_seg out
  have all := u27.cons (a_seg.cons (d_seg.cons (f_seg.cons (c_seg.cons (u34.cons z_seg.last)))))
  obtain ⟨u0, v0, w0, ca, cb, cc', fa, fb, fc, diff, hpz, _, hl27⟩ := outside_run h s last tail r27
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
  obtain ⟨_, _, _, ev34, _, _, _⟩ := query_schedule_ordered H h t₄ final_msg hlen_fm
  obtain ⟨_, hl34_eq⟩ := r34.same ev34
  have hl34_head : l34.head? = some (absorbKey t₄ 34#u8 final_msg) := by rw [hl34_eq]; rfl
  have hl34_ne2143 : ∀ k ∈ l34, k.length ≠ 2143 := by
    intro k hk
    rw [hl34_eq] at hk
    rcases List.mem_cons.mp hk with rfl | htl
    · unfold absorbKey Refine.frame
      have hd : (octets (value t₄.state)).length = 32 := List.length_ofFn
      have hle4 : (le32 final_msg.val.length).length = 4 := by unfold le32; rfl
      simp only [List.length_append, hd, List.length_cons, List.length_nil, hle4, bytes_length, lt_fm]
      omega
    · have hqlen : ∀ (n : ℕ) (d : Block) (k' : Bytes), k' ∈ queryCalls H n d → k'.length = 33 := by
        intro n
        induction n with
        | zero => intro _ _ hm; cases hm
        | succ n' ih =>
          intro d k' hm
          unfold queryCalls at hm
          rcases List.mem_cons.mp hm with rfl | hm1
          · unfold suffix octets; rw [List.length_append, List.length_ofFn]; rfl
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · unfold suffix octets; rw [List.length_append, List.length_ofFn]; rfl
            · exact ih _ _ hm2
      have h33 := hqlen _ _ k htl
      omega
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
      refine ⟨last, tail, u0, v0, w0, ca, cb, cc', ?_, fa, fb, fc, diff, hpz⟩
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
  let post := callsOf (Observed.merged_merkle_f5 b p root s) H
  have size_ks : preparedSize stops + 21 ≤ ks.length := by
    rw [order, List.length_append, List.length_append, nm, np]; omega
  obtain ⟨j, pos, _⟩ := make_positions stops ks.reverse.length (by simpa using size_ks) (fun _ _ => (0, 0, []))
  have save := pos
  obtain ⟨start, early, slots, f_pos, r50⟩ := pos
  have head' : ks.head? = some init := by
    rw [order, List.append_assoc]; change (pre ++ _).head? = _; rw [order_p]; rfl
  have rows₁ := chain.steps r.claims stops ks [init]
    ((l27 ++ seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35) ++ mid ++ post)
    (by rw [order]; change (pre ++ mid) ++ post = _; rw [order_p]; simp [List.append_assoc])
    j (fun i _ hi => early i hi)
  have seg : Segment H (Refine.bytes b.val) stops last p.state
      (l27 ++ seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35) (windows stops) := by
    rw [ps_eq]
    have all' := all
    simp only [List.append_assoc] at all' ⊢
    exact all'
  have rows₂ := seg r.claims ks (init :: tagged) (mid ++ post)
    (by rw [order]; change (pre ++ mid) ++ post = _; rw [order_p]; simp [List.append_assoc])
    j (by rw [List.length_cons, size_t]; exact slots)
  rw [← np] at f_pos r50
  have first_h : ks.head? = some (pin8Header ++ data ++ slice (Refine.bytes b.val) 16 32) := by
    rw [order, List.append_assoc]; change (pre ++ _).head? = _
    cases hpre : pre with
    | nil => simp [hpre] at head
    | cons k rest => simpa [hpre] using head
  have parsed := parse_rows_nk H (Refine.bytes b.val) r.claims ks stops j init last p.state z valid head'
    start rows₁ rows₂ (finish stops j f_pos r50) data sz (Option.some.inj (head'.symm.trans first_h))
  rw [mapTrace8_history] at parsed
  have hlenEq : ks.reverse.length = (pin8Ks ks).reverse.length := by simp [pin8Ks]
  let j' : Script (pin8Ks ks).reverse.length := castScript hlenEq j
  have parsed' : parseProof (Refine.history (pin8H H) (pin8Ks ks)) j' (Refine.bytes b.val) r.claims stops data = some z := by
    rw [castScript_parseProof]; exact parsed
  obtain ⟨l, log, short, same, okParse⟩ := recorded_parse (e := basisF) parsed'
  let sk : Script (pin8Ks ks).reverse.length := script log
  let k0 : Script ks.reverse.length := castScript hlenEq.symm sk
  have same0 : ∀ q ∈ (.copy, 0) :: rows.map stageOf,
      input (Refine.history H ks) (k0 q.1 q.2).pos =
      input (Refine.history H ks) (j q.1 q.2).pos := by
    intro q hq
    have hq' : input (Refine.history (pin8H H) (pin8Ks ks)) (sk q.1 q.2).pos =
        input (Refine.history (pin8H H) (pin8Ks ks)) (j' q.1 q.2).pos := same q hq
    rw [← mapTrace8_history, ← castScript_input hlenEq.symm _ sk,
        castScript_input hlenEq _ j, mapTrace8_input, mapTrace8_input] at hq'
    exact swapHeader8_injective hq'
  obtain ⟨validStops0, scanTest0⟩ := stops_at evStops (order.trans (List.append_assoc ..)) save same0
  have validStops : StopsValid basisF (Refine.history (pin8H H) (pin8Ks ks)) sk stops := by
    rw [← mapTrace8_history, ← castScript_stopsValid hlenEq.symm]
    exact stopsValid_mapTrace8 validStops0
  have scanTest : ScanTest (Refine.history (pin8H H) (pin8Ks ks))
      (absorbed (Refine.history (pin8H H) (pin8Ks ks)) sk 34) stops.scan p.queries := by
    rw [← mapTrace8_history, ← castScript_absorbed hlenEq.symm, absorbed_mapTrace8]
    exact scanTest_mapTrace8 scanTest0
  have ab := absorbed_at_nk order np nm arr pb save same (r := r)
  have hab34 : absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 34 =
      value (H (absorbKey t₄ 34#u8 final_msg)) := by
    have hreq34 : RequestAt ks (82 + width27 stops + 71) (absorbKey t₄ 34#u8 final_msg) := by
      have hks_exp : ks = ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33) ++
          l34 ++ (l35 ++ (mid ++ post)) := by
        rw [order]; change (pre ++ mid) ++ post = _; rw [order_p]; simp [List.append_assoc]
      rw [hks_exp]
      simpa only [List.append_assoc] using at_head hl34_head
        ((init :: tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33)
        (l35 ++ (mid ++ post)) (n := 82 + width27 stops + 71) (by
          rw [List.length_append, List.length_append, List.length_append, List.length_append,
            List.length_append, u27.1, List.length_cons, size_t, a_seg.1, d_seg.1, f_seg.1, c_seg.1])
    obtain ⟨_, _, _, _, _, p34, _, _⟩ := slots
    have hs34 := same0 (stageOf 34) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨34, by decide, rfl⟩))
    have hout34 : output (Refine.history (pin8H H) (pin8Ks ks)) (sk (stageOf 34).1 (stageOf 34).2).pos =
        output (Refine.history H ks) (k0 (stageOf 34).1 (stageOf 34).2).pos := by
      rw [← mapTrace8_history, ← castScript_output hlenEq.symm _ sk]
      exact mapTrace8_output (Refine.history H ks) (k0 (stageOf 34).1 (stageOf 34).2).pos
    exact hout34.trans (request_value hreq34 p34 hs34)
  have hsub34 : ∀ k ∈ l34, k ∈ ks ∧ k.length ≠ 2143 := by
    intro k hk
    refine ⟨?_, hl34_ne2143 k hk⟩
    rw [order]; change k ∈ (pre ++ mid) ++ post
    rw [order_p]; simp [hk]
  exact ⟨r, src, ⟨pre, mid, order, finC⟩, l, log, stops, z, short, okParse, validStops, scanTest, ab,
    t₄, final_msg, t₅, l34, hlen_fm, r34, u34.1, hab34, hsub34⟩

private theorem supertrace_leaves_and_nodes_nk {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {stops : Stops} {data : Bytes} {z : Digest} {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    (h : SHA H) (src : SourceNK H pub o b s ks r)
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hLeaf : LeafInjective t) (hsub : TraceContains t (value ∘ pin8H H) (pin8Ks ks))
    (ok_t : parseProof t (script log_t) (Refine.bytes b.val) r.claims stops data = some z)
    (scan_t : ScanTest t (absorbed t (script log_t) 34) stops.scan r.p.queries)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome) :
    ∃ leaves : Leaves Bytes,
      LeavesAt (Refine.bytes b.val) r.lines leaves ∧
      ∃ perm c₁ c₂ wv, Run.Nodes v2Geometry t
        (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
        (Refine.bytes b.val) perm c₁ c₂ wv := by
  obtain ⟨pre, mid, order, _, _, trees⟩ := src.phases
  have len := src.wire.1.1
  rw [bytes_length] at len
  rw [Observed.back_merged_merkle_f5] at trees
  obtain ⟨sorted, r0, r1, rf, _, _, _, _, _, _, merges₀⟩ :=
    exact_openings h s b (by omega) r.p r.root r.lines src.sample.1 trees (pre ++ mid)
  rw [← order] at merges₀
  obtain ⟨h0, h1, h2, m0, m1, mf, s0, s1, sf⟩ := merges₀
  have hsub' : ∀ p ∈ Refine.history (pin8H H) (pin8Ks ks), p ∈ t :=
    history_subtrace_of_contains hsub
  have m0' := merge_mapTrace8 m0; rw [mapTrace8_history] at m0'
  have m1' := merge_mapTrace8 m1; rw [mapTrace8_history] at m1'
  have mf' := merge_mapTrace8 mf; rw [mapTrace8_history] at mf'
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
  have roots := wire_roots_nk h src
  have geo := (source_geometry_nk src).2
  have hnodes0 := node_match (att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    merges_t (recorded_roots log_t ok_t)
    roots.first roots.second roots.folded perm ⟨align, consistent⟩ geo
  obtain ⟨c1, c2, c3, hnd⟩ := hnodes0
  exact ⟨leaves, consistent, perm, c1, c2, c3, hnd⟩

private theorem supertrace_semantic_running_nk {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l₀ : List (Fin (pin8Ks ks).reverse.length)}
    {log₀ : Recorded (Refine.history (pin8H H) (pin8Ks ks)) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes}
    (h : SHA H) (inputs : PublicMatch pub o data)
    (pay : Payment.Public)
    (hStmt : StatementMatch pub pay.toStatement)
    (hChunks : SliceAsChunks)
    (src : SourceNK H pub o b s ks r)
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ pin8H H) (pin8Ks ks))
    (ok₀ : parseProof (Refine.history (pin8H H) (pin8Ks ks)) (script log₀)
      (Refine.bytes b.val) r.claims stops data = some z)
    (ok_t : parseProof t (script log_t) (Refine.bytes b.val) r.claims stops data = some z)
    (hab_eq : ∀ row ∈ rows,
      absorbed t (script log_t) row = absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log₀) row) :
    let a := packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
      (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total 10 =
      terminal v2Geometry (completeAirNK pay.toStatement v2Geometry) m a.w
        (scaledMessages v2Geometry v2ScaledLayout a).answers := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  let a := packet v2Geometry t att
  have exec := Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hred_eq (w : Digest) : RO.reduce v2EquivFDec w = RO.reduce sampleBasis w := by
    rw [← basisF_eq_v2EquivFDec]; exact reduce_basis w
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨pre, mid, order, prep, _, _⟩ := src.phases
  obtain ⟨_, hhead⟩ := initial_match_nk h inputs len prep
  obtain ⟨sem_sl, initial, vals, last, tail_ks, esem, hpre_eq, ⟨hst⟩⟩ :=
    prep_has_state_terminal_nk h pub o b s _ r.g r.p pre len prep
  rcases hst with ⟨init, pos, sum, wide, tail, data27, s4, s5, rem_s, claims_arr, termVal, mask,
    eta, qmul, qadd, hks_st, hrows_st, htail_st, hparse_st, hdec_st, hs4_st, hchunks_st, htry_st,
    hterm_st, hmask_st, heta_st, hmul_st, hadd_st, heq_st⟩
  obtain ⟨u_sem, eu_sem, sz_sem, eq_sem⟩ := region b 16#usize 8040#usize 8024 (by decide) (by simp; omega)
  unfold sectionAt at esem
  rw [esem, Result.ok.injEq] at eu_sem
  subst u_sem
  have hinit_match : init = pin8Header ++ data ++ slice (Refine.bytes b.val) 16 32 := by
    have h1 : pre.head? = some init := by rw [hpre_eq, hks_st]; rfl
    exact Option.some.inj (h1.symm.trans hhead)
  obtain ⟨hpos_end, chain, hvals_rows⟩ := read_rows_samples h sem_sl sz_sem eq_sem s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  obtain ⟨csum, vsum⟩ := read_rows_running H h (Refine.bytes b.val) r.claims sem_sl sz_sem eq_sem s
    (H init) (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  have hks_eq : ks = (init :: callsOf (Observed.read_rows sem_sl s (H init)
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H) ++
      (tail_ks ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H) := by
    rw [order, hpre_eq, hks_st]; simp [List.append_assoc]
  have hab₀ := early_absorbed_match_nk hks_eq chain.size chain hinit_match ok₀
  have hrow_coin : ∀ (row : ℕ) (hrow : row < 27),
      ∃ kr, (callsOf (Observed.read_rows sem_sl s (H init)
          (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H)[3 * row]? = some kr ∧
        absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log₀) row = value (H kr) ∧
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
    rw [vq, ← pin8H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]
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
    exact ⟨q, hq, cq, by rw [vq, ← pin8H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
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
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin8H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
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
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin8H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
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
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin8H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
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
    exact ⟨q, hq, cq, by rw [vq, ← pin8H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]; rfl⟩
  have htail_bytes : Refine.bytes tail.val = rowRecord (Refine.bytes b.val) 27#u8 := by
    have hle : pos.val ≤ sem_sl.val.length := by omega
    have ht := htail_st
    simp only [semanticTail, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, hle, ↓reduceIte, Result.ok.injEq] at ht
    have htv : tail.val = sem_sl.val.drop pos.val := by rw [← ht]; simp [Slice.drop]
    rw [htv, Refine.bytes, List.map_drop, ← Refine.bytes, eq_sem, hpos_end]
    simp only [rowRecord, slice, recordOffset, tagged, List.drop_take, List.drop_drop]; rfl
  obtain ⟨hdata27, hdec120, _⟩ := last_record (Refine.bytes b.val) r.claims last tail data27 vals
    htail_bytes hparse_st hdec_st
  have hb27 : a.body .ood 0 = pieces (Refine.bytes b.val) r.claims 27 2400 :=
    boundBody t (script log_t) (Refine.bytes b.val) r.claims stops data z ok_t 27 [3] 2400
      (by decide) rfl (by decide)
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
  obtain ⟨cterm, vterm⟩ := terminal_f5w24_nk_refines pub pay hStmt claims_arr r.p.point_alpha wide termVal
    (a.w .copy) (a.w .theta) (a.w .equality) (a.w .mu) (a.w .masked)
    (fun i => (scaledMessages v2Geometry v2ScaledLayout a).answers (Fin.castLE (by decide : 4 ≤ 7) i))
    hterm_st hclaims_at halpha hwide_eq hwide_mu hwide_theta
    ⟨q0, q1, q2, q3, hq0, cq0, vq0.trans hcopy_unpack.1, hq1, cq1, vq1.trans hcopy_unpack.2.1,
      hq2, cq2, vq2.trans hcopy_unpack.2.2.1, hq3, cq3, vq3.trans hcopy_unpack.2.2.2⟩
  obtain ⟨qm, eqm, cqm, vqm⟩ := f_mul eta termVal ceta cterm
  rw [hmul_st, Result.ok.injEq] at eqm; subst eqm
  obtain ⟨qa, eqa, _, vqa⟩ := f_add mask qmul cmask cqm
  rw [hadd_st, Result.ok.injEq] at eqa; subst eqa
  have hbody16 : a.body .eta 0 = pieces (Refine.bytes b.val) r.claims 16 20 :=
    boundBody t (script log_t) (Refine.bytes b.val) r.claims stops data z ok_t 16 [2] 20
      (by decide) rfl (by decide)
  have hbody_m : ∀ j : Fin 10, a.body .masked j.val = pieces (Refine.bytes b.val) r.claims (17 + j.val) 540 := by
    intro j
    have hmem : 17 + j.val ∈ rows := by simp [rows]; omega
    have hshape : shape (17 + j.val) = some ([2], 540) := by
      have := j.isLt; interval_cases h : j.val <;> decide
    have hst_j : stageOf (17 + j.val) = (.masked, j.val) := by
      unfold stageOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; simp
    have hbb := boundBody t (script log_t) (Refine.bytes b.val) r.claims stops data z ok_t (17 + j.val)
      [2] 540 hmem hshape (by rw [hst_j]; exact j.isLt)
    rw [hst_j] at hbb; exact hbb
  have halpha_get : (fun j : Fin 10 => absF (r.p.point_alpha.val[j.val]?.getD Quintic.ZERO)) = a.w .masked := by
    funext j; obtain ⟨q, hq, _, vq⟩ := halpha j; rw [hq, Option.getD_some, vq]; rfl
  have hraw_eq : (fun j : Fin 10 => sem (a.body .masked j.val)) =
      (fun j : Fin 10 => sem (pieces (Refine.bytes b.val) r.claims (17 + j.val) 540)) := by
    funext j; rw [hbody_m j]
  have htot_eq : (scaledMessages v2Geometry v2ScaledLayout a).total = readF (pieces (Refine.bytes b.val) r.claims 16 20) 0 := by
    simp only [scaledMessages, hbody16]
  change IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
      (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total 10 =
      terminal v2Geometry (completeAirNK pay.toStatement v2Geometry) m a.w
        (scaledMessages v2Geometry v2ScaledLayout a).answers
  rw [hraw_eq, htot_eq, ← halpha_get, ← vsum, heq_st, vqa, vmask, vqm, veta, vterm]
  simp only [terminal, completeAirNK, terminalAtNK]; rfl

private theorem supertrace_masked_coins_nk {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l₀ : List (Fin (pin8Ks ks).reverse.length)}
    {log₀ : Recorded (Refine.history (pin8H H) (pin8Ks ks)) basisF l₀}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes}
    (h : SHA H) (inputs : PublicMatch pub o data) (src : SourceNK H pub o b s ks r)
    (ord : OrderedStates t Q) (uniq : Uncontested v2EquivFDec t Q)
    (hc : TraceConsistent t) (hsub : TraceContains t (value ∘ pin8H H) (pin8Ks ks))
    (ok₀ : parseProof (Refine.history (pin8H H) (pin8Ks ks)) (script log₀)
      (Refine.bytes b.val) r.claims stops data = some z)
    (ok_t : parseProof t (script log_t) (Refine.bytes b.val) r.claims stops data = some z)
    (hab_eq : ∀ row ∈ rows,
      absorbed t (script log_t) row = absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log₀) row) :
    let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
    ∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (att.w .masked : Fin 10 → F) j := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have exec := Online.execution v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hred_eq (w : Digest) : RO.reduce v2EquivFDec w = RO.reduce sampleBasis w := by
    rw [← basisF_eq_v2EquivFDec]; exact reduce_basis w
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨pre, mid, order, prep, _, _⟩ := src.phases
  obtain ⟨_, hhead⟩ := initial_match_nk h inputs len prep
  obtain ⟨sem_sl, initial, vals, last, tail_ks, esem, hpre_eq, ⟨hst⟩⟩ :=
    prep_has_state_terminal_nk h pub o b s _ r.g r.p pre len prep
  rcases hst with ⟨init, pos, sum, wide, _, _, _, _, _, _, _, _, _, _, _, hks_st, hrows_st, _⟩
  obtain ⟨u_sem, eu_sem, sz_sem, eq_sem⟩ := region b 16#usize 8040#usize 8024 (by decide) (by simp; omega)
  unfold sectionAt at esem
  rw [esem, Result.ok.injEq] at eu_sem; subst u_sem
  have hinit_match : init = pin8Header ++ data ++ slice (Refine.bytes b.val) 16 32 := by
    have h1 : pre.head? = some init := by rw [hpre_eq, hks_st]; rfl
    exact Option.some.inj (h1.symm.trans hhead)
  obtain ⟨_, chain, hvals_rows⟩ := read_rows_samples h sem_sl sz_sem eq_sem s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  have hks_eq : ks = (init :: callsOf (Observed.read_rows sem_sl s (H init)
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H) ++
      (tail_ks ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H) := by
    rw [order, hpre_eq, hks_st]; simp [List.append_assoc]
  have hab₀ := early_absorbed_match_nk hks_eq chain.size chain hinit_match ok₀
  dsimp only
  intro j
  obtain ⟨kr1, hkr1, _, ha1⟩ := hvals_rows (17 + j.val) (by omega)
  obtain ⟨q, hq, cq, vq⟩ := ha1 (by omega)
  obtain ⟨kr2, hkr2, habj₀⟩ := hab₀ (17 + j.val) (by omega)
  rw [hkr1, Option.some.injEq] at hkr2; subst kr2
  have hmem : 17 + j.val ∈ rows := by simp [rows]; omega
  have habj_t := (hab_eq (17 + j.val) hmem).trans habj₀
  obtain ⟨y, hy, ry⟩ := exec.semanticWords j
  have hs : Single .masked := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hp := probe_ordinary_supertrace ord uniq hc hsub ok₀ ok_t (i := .masked) hs j (0 : Fin 1) rfl habj₀ habj_t
  have ey := Option.some.inj (hy.symm.trans hp)
  subst ey
  exact ⟨q, by simpa [Nat.add_sub_cancel_left] using hq, cq,
    by rw [vq, ← pin8H_ordinaryCoin H (H kr1), ordinaryCoin, ← hred_eq, ry]⟩

private theorem supertrace_fold_inputs_nk {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes}
    (h : SHA H) (src : SourceNK H pub o b s ks r)
    (ok_t : parseProof t (script log_t) (Refine.bytes b.val) r.claims stops data = some z)
    (coins : SupertraceCoinsNK H b s ks r t log_t success leaves) :
    FoldInputs v2Geometry (packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)) r := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  let a := packet v2Geometry t att
  refine ⟨?_, coins.fold₀, coins.fold₁⟩
  rw [firstClaim_eq_commuted v2Geometry_e_eq a]
  obtain ⟨pre, mid, _, prep, _, _⟩ := src.phases
  have hval := prepared_claim_value_nk h src.wire src.coins.1 src.coins.2.2.2
    (fun j : Fin 29 => (a.w .affineBatch : Coeff G) j) coins.affine prep
  have hb27 : a.body .ood 0 = pieces (Refine.bytes b.val) [] 27 2400 := by
    have h1 := boundBody t (script log_t) (Refine.bytes b.val) r.claims stops data z ok_t 27
      [3] 2400 (by decide) rfl (by decide)
    change bodies t (script log_t) .ood 0 = pieces (Refine.bytes b.val) r.claims 27 2400 at h1
    rw [show a.body .ood 0 = bodies t (script log_t) .ood 0 from rfl, h1]; rfl
  have hb30 : a.body .affineBatch 0 = slice (Refine.bytes b.val) 8040 1800 :=
    boundBody t (script log_t) (Refine.bytes b.val) r.claims stops data z ok_t 30 [] 1800
      (by decide) rfl (by decide)
  have hb31 : a.body .kappa 0 = slice (Refine.bytes b.val) 9840 40 :=
    boundBody t (script log_t) (Refine.bytes b.val) r.claims stops data z ok_t 31 [] 40
      (by decide) rfl (by decide)
  have hkap : a.w .kappa = absF r.p.kappa := coins.kappa
  rw [hb27, hb30, hb31, hkap, hval]

private theorem supertrace_final_message_nk {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes} {pre mid : List Bytes} {v : LastValues}
    (hSlice : SliceContents) (hres64 : Reservation 64#usize) (pay : Payment.Public)
    (src : SourceNK H pub o b s ks r)
    (ok_t : parseProof t (script log_t) (Refine.bytes b.val) r.claims stops data = some z)
    (coins : SupertraceCoinsNK H b s ks r t log_t success leaves)
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (fin : FinalEvidenceNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (lrun : LastRunNK H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    let a := packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    CanonG v.f ∧
    a.w .finalBatch = absF v.coin ∧
    lastPoint v2Geometry m a.w = (fun j => algebraMap F G (atCoin v.qs j)) ∧
    (completeAirNK pay.toStatement v2Geometry).finalEval
      (scaledMessages v2Geometry v2ScaledLayout a).final (lastPoint v2Geometry m a.w) = absG v.f := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  let a := packet v2Geometry t att
  have hbatch : a.w .finalBatch = absF v.coin := coins.finalBatch pre mid order fin v lrun
  have hrounds : lastPoint v2Geometry m a.w = fun j => algebraMap F G (atCoin v.qs j) := by
    funext j
    change v2Geometry.e ((att.w .finalRounds : Fin 6 → F) j) = _
    rw [v2Geometry_e_eq, coins.finalRounds pre mid order fin v lrun j]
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
  have hmsg_bytes : Refine.bytes r.msg.val = slice (Refine.bytes b.val) 10392 2560 := by
    have len := src.wire.1.1; rw [bytes_length] at len
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, emsg, _⟩ := src.rel
    obtain ⟨s0, es0, _, hbytes0⟩ := region b 10392#usize 12952#usize 2560 (by simp) (by simp; omega)
    unfold sectionAt at emsg; rw [emsg, Result.ok.injEq] at es0; subst s0
    simpa [UScalar.ofNatCore_val_eq] using hbytes0
  have hmsg_ok : wordsOK (Refine.bytes r.msg.val) 2560 := by
    rw [hmsg_bytes]
    have h2 := checked_window _ _ 60 2560 src.wire.2.2 (by decide)
    simpa [slice, List.drop_take, List.drop_drop, List.take_take] using h2
  obtain ⟨cf, hfeval⟩ := final_message_at_g_refines r.msg hmsg_ok _ (atCoin v.qs) htab_val hf_run
  have hbody34 : a.body .queries 0 = Refine.bytes r.msg.val := by
    have hb34 := boundBody t (script log_t) (Refine.bytes b.val) r.claims stops data z ok_t 34 [] 2560
      (by decide) rfl (by decide)
    change bodies t (script log_t) .queries 0 = slice (Refine.bytes b.val) 10392 2560 at hb34
    rw [show a.body .queries 0 = bodies t (script log_t) .queries 0 from rfl, hb34, hmsg_bytes]
  refine ⟨cf, hbatch, hrounds, ?_⟩
  change Cube.evaluate 6 (Payload.decode (a.body .queries 0)) (lastPoint v2Geometry m a.w) = absG v.f
  rw [hbody34, hrounds, hfeval]

private theorem supertrace_folded_weight_nk {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {t : Exchange.Trace}
    {l_t : List (Fin Q)} {log_t : Recorded t v2EquivFDec l_t}
    {success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log_t i).isSome}
    {leaves : Leaves Bytes} {pre mid : List Bytes} {v : LastValues}
    (hres60 : Reservation 60#usize) (hres64 : Reservation 64#usize)
    (hSlice : SliceContents) (hMapF : ArrayMapFactor)
    (pay : Payment.Public) (src : SourceNK H pub o b s ks r)
    (coins : SupertraceCoinsNK H b s ks r t log_t success leaves)
    (hmasked : let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
      ∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
        absF q = (att.w .masked : Fin 10 → F) j)
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (fin : FinalEvidenceNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (lrun : LastRunNK H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    let a := packet v2Geometry t
      (Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves)
    CanonG v.a ∧
    Cube.evaluate 6 (folded v2Geometry (completeAirNK pay.toStatement v2Geometry) m a.w)
      (lastPoint v2Geometry m a.w) = absG v.a := by
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t log_t success leaves
  have hprod : ProductCheckNK r.p r.msg r.geo r.w v.qs v.coin v.current v.f v.a v.q := by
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
    at_table_g_nk_refines hMapF weights_w r.p.alpha r.p.kappa v.qs table digits
      ⟨att.w .masked, 0, 0, 0, 0, 0, 0⟩ ts rVal r.u r.v src.pair
      (src.coins.2.2.1 r.u (by rw [src.pair]; simp))
      (src.coins.2.2.1 r.v (by rw [src.pair]; simp))
      src.coins.1 hr_match htab_eq hdig_eq hwf_new hpts_new'
  rw [hat, Result.ok.injEq] at eout; subst out
  refine ⟨cout, ?_⟩
  show Cube.evaluate 6 (IOP.folded v2Geometry (completeAirNK pay.toStatement v2Geometry) m att.w)
    (lastPoint v2Geometry m att.w) = absG v.a
  rw [cube_evaluate_folded_nk_eq v2Geometry_e_eq v2Geometry_circleBasisMatch pay att.w, vout,
    coins.fold₀, coins.fold₁, coins.kappa]

private theorem scaled_packet_second_claim_nk {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {stops : Stops} {data : Bytes} {z : Digest} {t : Exchange.Trace}
    {att : Attempt v2Geometry Q}
    (src : SourceNK H pub o b s ks r)
    (ok : parseProof t att.script (Refine.bytes b.val) r.claims stops data = some z)
    (agree : FoldInputs v2Geometry (packet v2Geometry t att) r) :
    readG r.claims 0 = secondOut v2Geometry m
      (scaledMessages v2Geometry v2ScaledLayout (packet v2Geometry t att)) att.w := by
  have f : bodies t att.script .fold₀ 0 = slice (Refine.bytes b.val) 9880 240 :=
    boundBody _ _ _ _ _ _ _ ok 32 [] 240 (by decide) rfl (by decide)
  have g : bodies t att.script .fold₁ 0 = slice (Refine.bytes b.val) 10120 272 :=
    boundBody _ _ _ _ _ _ _ ok 33 [] 272 (by decide) rfl (by decide)
  rw [src.claims₀, src.folds]
  let a := packet v2Geometry t att
  change _ = (secondPoly v2Geometry a).val.eval (show G from a.w .fold₁)
  have e₀ : a.body .fold₀ 0 = _ := f
  have e₁ : a.body .fold₁ 0 = _ := g
  rw [secondPoly, firstPoly, e₀, e₁, agree.initial, agree.u, agree.v]
  rfl

private theorem scaled_ordered_certificate_nk (a : Packet v2Geometry)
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

private theorem scaled_ordered_semantic_nk (a : Packet v2Geometry) :
    Chain (fun i => ((scaledMessages v2Geometry v2ScaledLayout a).semantic i).val)
      (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total
      (IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
        (a.w .masked) (scaledMessages v2Geometry v2ScaledLayout a).total 10) :=
  IOP.Sequential.boundaries (n := 9) _ _ _

/-! ## 4. Top-level V2-PIN-8 verifier refinement (`emitted_accepts_nk`, `verifier_pin8_accepts_implies_acceptsNK`, `verifier_pin8_extracts_nk`) -/

/-- Decoder-parameterised version of `BookNK.orderedScaledOnlineAcceptedNK`, enabling
2-line transport from `(v2EquivFDec, v2PackingDec)` to `(v2EquivF_comp, v2Packing_comp)`
via `V2.Compose.comp_eq`. -/
def orderedScaledOnlineAcceptedNKAt (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game v2Geometry m)) {Q : ℕ}
    (z : Exchange.Trace) {l : List (Fin Q)}
    (log : Run.Recorded z e l)
    (ok : ∀ i, (Run.Online.readCoins e v2Geometry packing z log i).isSome)
    (leaves : Leaves Bytes) (p : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) (ord : Fin 21 → Line₁) : Prop :=
  let att := Run.Online.attempt e v2Geometry packing z log ok leaves
  parseProof z att.script x claims stops (publicBytes p env) ≠ none ∧
  traceScanTuple e z (att.script .queries 0).pos = some ord ∧
  (∃ perm c₁ c₂ wv, Run.Nodes v2Geometry z att x perm c₁ c₂ wv) ∧
  OrderedAccept v2Geometry (completeAirNK p.toStatement v2Geometry) m
    (scaledFill v2ScaledLayout (scaledClaim v2Geometry v2ScaledLayout z att).messages att.leaves)
    att.w ord

/-- **Top-level V2-PIN-8 forward verifier refinement (`emitted_accepts_nk`)**:
from an accepting call to the translated PIN-8 verifier `AspisV2Pin8.verify_unobserved_with_slices`
whose SHA-256 calls are contained in `t` and whose header-swapped trace `mapTrace8 t` is a clean
`Exchange.Lift`, derives strict leaf decoding, exact scan-order queries `r.lines`, and
`orderedScaledOnlineAcceptedNKAt v2EquivFDec v2PackingDec` for the 139-link split-key AIR
`completeAirNK`. Allocation success is the named premise `ExactReservations`. -/
theorem emitted_accepts_nk {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    (hStd : StdBoundary)
    {u : Exchange.User} {t : Exchange.Trace} {logL : Log Bytes (RO.Raw (v2 v2EquivFDec))}
    (v : Exchange.Lift v2EquivFDec u Q (mapTrace8 t) logL)
    (okL : Clean (fun _ _ _ => False) logL)
    (hsub : TraceContains t (value ∘ H) (RequestsNK pub o b s H))
    (ok : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      sha pub o b s = Result.ok (.Ok ())) :
    let ks := RequestsNK pub o b s H
    ∃ r : Values,
      SourceNK H pub o b s ks r ∧
      (∀ j : Fin 21,
        (decodeC1LeafStrict (openingsAt (Refine.bytes b.val) j).1).isSome ∧
        (decodeC2LeafStrict (openingsAt (Refine.bytes b.val) j).2.1).isSome ∧
        (decodeFoldLeafStrict (openingsAt (Refine.bytes b.val) j).2.2).isSome) ∧
      ∃ (l_t : List (Fin Q)) (log_t : Recorded (mapTrace8 t) v2EquivFDec l_t)
        (stops : Stops) (z : Digest),
        l_t.length ≤ 91 ∧
        parseProof (mapTrace8 t) (script log_t)
          (Refine.bytes b.val) r.claims stops (publicBytes pay env) = some z ∧
        ∃ (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec
            (mapTrace8 t) log_t i).isSome)
          (leaves : Leaves Bytes),
          let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec
            (mapTrace8 t) log_t success leaves
          Read v2EquivFDec v2Geometry (inRounds v2EquivFDec v2Geometry v2PackingDec)
            (mapTrace8 t)
            (Sequential.claim v2Geometry v2ScaledLayout.pathsLayout (mapTrace8 t) att) ∧
          ordered (mapTrace8 t) (script log_t) ∧
          traceScanTuple v2EquivFDec (mapTrace8 t) (script log_t .queries 0).pos =
            some r.lines ∧
          orderedScaledOnlineAcceptedNKAt v2EquivFDec v2PackingDec
            (mapTrace8 t) log_t success leaves pay env
            (Refine.bytes b.val) r.claims stops r.lines := by
  intro ks
  obtain ⟨r, src, ⟨preC, midC, orderC, finalC⟩, l₀, log₀, stops, z,
    short₀, parsed₀, validStops₀, scanTest₀, ab,
    st34, final_msg, t5, l34, hlen_fm, r34, hlen34, hab34₀, hsub34⟩ :=
    source_log_with_queries_nk h inputs ok
  let t' := mapTrace8 t
  have hsub' : TraceContains t' (value ∘ pin8H H) (pin8Ks ks) := traceContains_mapTrace8 hsub
  have hlen_t : t'.length = Q := lift_length v
  have hc : TraceConsistent t' := lift_consistent v
  have ord : OrderedStates t' Q := orderedStates_of_clean_lift v okL
  have uniq : Uncontested v2EquivFDec t' Q := uncontested_of_clean_lift v
  have hLeaf : LeafInjective t' := leafInjective_of_clean_lift v okL
  have hlift : ∃ (l_t : List (Fin Q)) (log_t : Recorded t' v2EquivFDec l_t),
      l_t.length ≤ 91 ∧
      parseProof t' (script log_t) (Refine.bytes b.val) r.claims stops (publicBytes pay env) = some z ∧
      StopsValid v2EquivFDec t' (script log_t) stops ∧
      ScanTest t' (absorbed t' (script log_t) 34) stops.scan r.p.queries ∧
      ∀ row ∈ rows,
        absorbed t' (script log_t) row = absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log₀) row := by
    have haux : ∀ (ks' : List Bytes) (heq : ks' = pin3Ks (pin8Ks ks))
        (l' : List (Fin ks'.reverse.length))
        (log' : Recorded (Refine.history (pin8H H) ks') basisF l'),
        l'.length ≤ 91 →
        parseProof (Refine.history (pin8H H) ks') (script log') (Refine.bytes b.val) r.claims stops (publicBytes pay env) = some z →
        StopsValid basisF (Refine.history (pin8H H) ks') (script log') stops →
        ScanTest (Refine.history (pin8H H) ks') (absorbed (Refine.history (pin8H H) ks') (script log') 34) stops.scan r.p.queries →
        TraceContains t' (value ∘ pin8H H) ks' →
        ∃ (l_t : List (Fin Q)) (log_t : Recorded t' v2EquivFDec l_t),
          l_t.length ≤ 91 ∧
          parseProof t' (script log_t) (Refine.bytes b.val) r.claims stops (publicBytes pay env) = some z ∧
          StopsValid v2EquivFDec t' (script log_t) stops ∧
          ScanTest t' (absorbed t' (script log_t) 34) stops.scan r.p.queries ∧
          ∀ row ∈ rows,
            absorbed t' (script log_t) row = absorbed (Refine.history (pin8H H) ks') (script log') row := by
      rintro _ rfl l' log' hs' hp' hv' hsc' hsub0
      have rd : OnlineProof.Reader (pin8H H) (pin8Ks ks) (Refine.bytes b.val) (publicBytes pay env) r l' log' stops z :=
        ⟨hs', hp', hv', hsc'⟩
      obtain ⟨l_t, log_t, hlen_lt, hparse_t, hvalid_t, hscan_t, hsame⟩ :=
        supertrace_lift_reader (H := pin8H H) (ks := pin8Ks ks) hlen_t hc hsub0 rd
      exact ⟨l_t, log_t, hlen_lt, hparse_t, hvalid_t, hscan_t, fun row hrow =>
        (hsame (stageOf row) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))).2⟩
    exact haux (pin8Ks ks) (by unfold pin3Ks Pin3Wire.swapHeader; exact (List.map_id _).symm)
      l₀ log₀ short₀ parsed₀ validStops₀ scanTest₀ hsub'
  obtain ⟨l_t, log_t, hlen_lt, hparse_t, hvalid_t, hscan_t, hab_eq⟩ := hlift
  have success := reservations_read ord uniq hparse_t hvalid_t v2Geometry v2PackingDec
  obtain ⟨leaves, consistent, nodes⟩ :=
    supertrace_leaves_and_nodes_nk h src ord uniq hLeaf hsub' hparse_t hscan_t success
  let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec t' log_t success leaves
  let a := packet v2Geometry t' att
  have coins := supertrace_coins_nk ord uniq hc hsub' parsed₀ hparse_t hvalid_t hab_eq ab success leaves
  have hmasked := supertrace_masked_coins_nk (success := success) (leaves := leaves) h inputs src ord uniq hc hsub' parsed₀ hparse_t hab_eq
  have hcalls34 : ∀ k ∈ l34, (Pin3Wire.swapHeader k, value (H k)) ∈ t' := by
    intro k hk
    obtain ⟨hmem_ks, hne2143⟩ := hsub34 k hk
    have hmem_t := hsub k hmem_ks
    have hfix : swapHeader8 k = k := swapHeader8_of_len_ne hne2143
    have hpin3 : Pin3Wire.swapHeader k = k := rfl
    rw [hpin3]
    exact List.mem_map.mpr ⟨(k, value (H k)), hmem_t, by simp [hfix]⟩
  have htrace_scan : traceScanTuple v2EquivFDec t' (script log_t .queries 0).pos = some r.lines :=
    traceScanTuple_eq_lines h src.sample.1 ord uniq hc hparse_t st34 final_msg hlen_fm t5 l34 r34
      hlen34 ((hab_eq 34 (by decide)).trans hab34₀) hcalls34
  obtain ⟨hread, hord⟩ := Online.checked v2EquivFDec v2Geometry v2PackingDec v2ScaledLayout.pathsLayout
    t' log_t success leaves _ _ _ _ _ hparse_t
  have hstrict : ∀ j : Fin 21,
      (decodeC1LeafStrict (openingsAt (Refine.bytes b.val) j).1).isSome ∧
      (decodeC2LeafStrict (openingsAt (Refine.bytes b.val) j).2.1).isSome ∧
      (decodeFoldLeafStrict (openingsAt (Refine.bytes b.val) j).2.2).isSome :=
    parseProof_strict_openings hparse_t
  have hpay := supertrace_semantic_running_nk (success := success) (leaves := leaves) h inputs pay hStmt hStd.sliceAsChunks src
    ord uniq hc hsub' parsed₀ hparse_t hab_eq
  have hfoldIn := supertrace_fold_inputs_nk h src hparse_t coins
  have hclaim0 : readG r.claims 0 = secondOut v2Geometry m (scaledMessages v2Geometry v2ScaledLayout a) att.w :=
    scaled_packet_second_claim_nk src hparse_t hfoldIn
  obtain ⟨hline, hclaim1⟩ := scaled_ordered_line_endpoint_nk src
    (scaledMessages v2Geometry v2ScaledLayout a) leaves att.w consistent
    coins.affine coins.fold₀ coins.fold₁ coins.residual
  have finC_ev := final_evidence_nk_of_canon finalC
  have hprod := scaled_ordered_product_endpoint_nk (att := att) src hparse_t finalC fun v' lrun cqs => by
    obtain ⟨cf, hbatch, hrounds, hmsgEval⟩ :=
      supertrace_final_message_nk hStd.sliceContents hRes.1 pay src hparse_t coins orderC finC_ev lrun cqs
    obtain ⟨cq, hqEval⟩ :=
      scaled_ordered_query_weight_nk hRes.1 hStd.arrayMapWiden pay src a.w coins.residual
        (coins.finalRounds preC midC orderC finC_ev v' lrun) lrun cqs
    obtain ⟨ca, hfoldEval⟩ :=
      supertrace_folded_weight_nk hRes.2 hRes.1 hStd.sliceContents hStd.arrayMapFactor pay src
        coins hmasked orderC finC_ev lrun cqs
    have hwtEval : (completeAirNK pay.toStatement v2Geometry).finalEval
        (orderedLastWeight v2Geometry (completeAirNK pay.toStatement v2Geometry) m a.w r.lines)
        (lastPoint v2Geometry m a.w) =
        absG v'.a + algebraMap F G (absF v'.q * absF v'.coin) := by
      rw [orderedLastWeight_eval_split_nk, hfoldEval, hqEval, hbatch, v2Geometry_e_eq, map_mul, mul_comm]
    exact ⟨⟨cf, ca, cq⟩, hbatch, hrounds, hmsgEval, hwtEval⟩
  have hsame_cl : a.body .finalBatch 0 = r.claims := claimBytes _ _ _ _ _ _ _ hparse_t
  have hcert_eq := scaled_ordered_certificate_nk a r.lines
    (by rw [hsame_cl]; exact hclaim0) (by rw [hsame_cl]; exact hclaim1)
  have hacc : OrderedAccept v2Geometry (completeAirNK pay.toStatement v2Geometry) m
      (scaledFill v2ScaledLayout (scaledClaim v2Geometry v2ScaledLayout t' att).messages att.leaves)
      att.w r.lines := by
    change OrderedAccept v2Geometry (completeAirNK pay.toStatement v2Geometry) m
      (scaledMessages v2Geometry v2ScaledLayout a) a.w r.lines
    refine ⟨?_, coins.outside, fourth four_ne _ _, fourth four_ne _ _, hline, ?_⟩
    · rw [← hpay]; exact scaled_ordered_semantic_nk a
    · rw [← hprod]; exact hcert_eq
  exact ⟨r, src, hstrict, l_t, log_t, stops, z, hlen_lt, hparse_t,
    success, leaves, hread, hord, htrace_scan,
    ⟨by change parseProof t' (script log_t) (Refine.bytes b.val) r.claims stops (publicBytes pay env) ≠ none
        rw [hparse_t]; simp, htrace_scan, nodes, hacc⟩⟩

/-- Specialisation of `emitted_accepts_nk` under the 9-definition `library4.py`
`FunsExternal.lean` instantiation, discharging `StdBoundary` via `stdBoundary_library4`. -/
theorem emitted_accepts_nk_library4 {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    {u : Exchange.User} {t : Exchange.Trace} {logL : Log Bytes (RO.Raw (v2 v2EquivFDec))}
    (v : Exchange.Lift v2EquivFDec u Q (mapTrace8 t) logL)
    (okL : Clean (fun _ _ _ => False) logL)
    (hsub : TraceContains t (value ∘ H) (RequestsNK pub o b s H))
    (ok : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      sha pub o b s = Result.ok (.Ok ())) :
    let ks := RequestsNK pub o b s H
    ∃ r : Values,
      SourceNK H pub o b s ks r ∧
      (∀ j : Fin 21,
        (decodeC1LeafStrict (openingsAt (Refine.bytes b.val) j).1).isSome ∧
        (decodeC2LeafStrict (openingsAt (Refine.bytes b.val) j).2.1).isSome ∧
        (decodeFoldLeafStrict (openingsAt (Refine.bytes b.val) j).2.2).isSome) ∧
      ∃ (l_t : List (Fin Q)) (log_t : Recorded (mapTrace8 t) v2EquivFDec l_t)
        (stops : Stops) (z : Digest),
        l_t.length ≤ 91 ∧
        parseProof (mapTrace8 t) (script log_t)
          (Refine.bytes b.val) r.claims stops (publicBytes pay env) = some z ∧
        ∃ (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec
            (mapTrace8 t) log_t i).isSome)
          (leaves : Leaves Bytes),
          let att := Online.attempt v2EquivFDec v2Geometry v2PackingDec
            (mapTrace8 t) log_t success leaves
          Read v2EquivFDec v2Geometry (inRounds v2EquivFDec v2Geometry v2PackingDec)
            (mapTrace8 t)
            (Sequential.claim v2Geometry v2ScaledLayout.pathsLayout (mapTrace8 t) att) ∧
          ordered (mapTrace8 t) (script log_t) ∧
          traceScanTuple v2EquivFDec (mapTrace8 t) (script log_t .queries 0).pos =
            some r.lines ∧
          orderedScaledOnlineAcceptedNKAt v2EquivFDec v2PackingDec
            (mapTrace8 t) log_t success leaves pay env
            (Refine.bytes b.val) r.claims stops r.lines :=
  emitted_accepts_nk h pay env inputs hStmt hRes stdBoundary_library4 v okL hsub ok

private abbrev PackNK (e : Fin orderF ≃ F) := Packing (v2 e) (Game v2Geometry m)

/-- **Deliverable 1 headline (PIN-8 verifier accepts → `BookNK.acceptsNK`)**:
every accepting call to the translated PIN-8 verifier (`AspisV2Pin8`) whose SHA-256
calls lie in `t` (with clean `Exchange.Lift` on `mapTrace8 t`) satisfies `BookNK.acceptsNK`
at `(v2EquivF_comp, v2Packing_comp)` for the 139-link split-key AIR `completeAirNK`. -/
theorem verifier_pin8_accepts_implies_acceptsNK {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (hVal : Payment.validate pay = some pay.toStatement)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    {u : Exchange.User} {t : Exchange.Trace} {logL : Log Bytes (RO.Raw (v2 v2EquivF_comp))}
    (v : Exchange.Lift v2EquivF_comp u Q (mapTrace8 t) logL)
    (okL : Clean (fun _ _ _ => False) logL)
    (hsub : TraceContains t (value ∘ H) (RequestsNK pub o b s H))
    (ok : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      sha pub o b s = Result.ok (.Ok ())) :
    ∃ (claims : Bytes) (order : Fin 21 → Line₁) (stops : Stops),
      V2Model.NK.Book.acceptsNK Q (mapTrace8 t) ⟨pay, env, Refine.bytes b.val, claims, order, stops⟩ := by
  have he : v2EquivF_comp = v2EquivFDec := Equiv.ext Referee.v2EquivF_comp_eq_v2EquivFDec
  -- Transport `(v, okL)` from `v2EquivF_comp` to `v2EquivFDec`
  have hLiftDec : ∃ logD : Log Bytes (RO.Raw (v2 v2EquivFDec)),
      Nonempty (Exchange.Lift v2EquivFDec u Q (mapTrace8 t) logD) ∧ Clean (fun _ _ _ => False) logD := by
    let P : (e : Fin orderF ≃ F) → Prop := fun e =>
      ∃ log' : Log Bytes (RO.Raw (v2 e)),
        Nonempty (Exchange.Lift e u Q (mapTrace8 t) log') ∧ Clean (fun _ _ _ => False) log'
    change P v2EquivFDec
    rw [← he]
    exact ⟨logL, ⟨v⟩, okL⟩
  obtain ⟨logD, ⟨vD⟩, okD⟩ := hLiftDec
  obtain ⟨r, _, _, l_t, log_t, stops, _, _, _, success, leaves, _, _, _, haccDec⟩ :=
    emitted_accepts_nk_library4 h pay env inputs hStmt hRes vD okD hsub ok
  refine ⟨r.claims, r.lines, stops, hVal, ?_⟩
  let goal : Sigma PackNK → Prop := fun ef =>
    ∃ (l : List (Fin Q)) (log : Run.Recorded (mapTrace8 t) ef.1 l)
      (okS : ∀ i, (Run.Online.readCoins ef.1 v2Geometry ef.2 (mapTrace8 t) log i).isSome)
      (lvs : Leaves Bytes),
      orderedScaledOnlineAcceptedNKAt ef.1 ef.2 (mapTrace8 t) log okS lvs
        pay env (Refine.bytes b.val) r.claims stops r.lines
  change goal ⟨v2EquivF_comp, v2Packing_comp⟩
  rw [V2.Compose.comp_eq]
  exact ⟨l_t, log_t, success, leaves, haccDec⟩

/-- **Deliverable 1 extraction corollary (`verifier_pin8_extracts_nk`)**:
on any clean split-key byte-oracle trace `BookNK.coveredNK u Q (mapTrace8 t)`, every
accepting call to the translated PIN-8 verifier (`AspisV2Pin8`) extracts a valid
139-link `baseNK` witness `w : Witness M` and valid `SpendWitnessNK` (`SpendNK`). -/
theorem verifier_pin8_extracts_nk {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (hVal : Payment.validate pay = some pay.toStatement)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    {u : Exchange.User} {t : Exchange.Trace}
    (clean : V2Model.NK.Book.coveredNK u Q (mapTrace8 t))
    (hsub : TraceContains t (value ∘ H) (RequestsNK pub o b s H))
    (ok : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      sha pub o b s = Result.ok (.Ok ())) :
    ∃ w : Witness M, V2Model.NK.Book.ExtractsNK pay env Q (mapTrace8 t) (Refine.bytes b.val) w := by
  obtain ⟨logL, ⟨v⟩, okBad⟩ := clean
  have okClean : Clean (fun _ _ _ => False) logL := RO.unmarked okBad
  obtain ⟨claims, order, stops, hAcc⟩ :=
    verifier_pin8_accepts_implies_acceptsNK h pay env hVal inputs hStmt hRes v okClean hsub ok
  exact V2Model.NK.Book.recoverNK ⟨logL, ⟨v⟩, okBad⟩ hAcc

#print axioms cube_evaluate_folded_nk_eq
#print axioms supertrace_coins_nk
#print axioms emitted_accepts_nk
#print axioms emitted_accepts_nk_library4
#print axioms verifier_pin8_accepts_implies_acceptsNK
#print axioms verifier_pin8_extracts_nk

end V2.NKRefine.Verifier
