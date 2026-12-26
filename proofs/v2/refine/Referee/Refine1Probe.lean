import QuinticInverse
import DecicProduct
import Boundary
import Fold
import CheckedNodes

/-!
Independent referee probes for V2 verifier refinement pass 1 (`docs/v2-128/refine/*.lean`).

Part 1 (`m31_add_noncanon_counterexample`, `validPair_iff_wordsOK40`,
  `field_and_codec_nonvacuity_and_malformed_probe`):
  - Proves `M31.add P P = Result.ok P` with `¬ CanonM31 P`, confirming `CanonM31` is a genuinely
    necessary invariant for `m31_add_refines`.
  - Proves `validPair x ↔ wordsOK x 40`, linking `Pair.lean`'s helper predicate to `Model.lean`.
  - Witnesses non-vacuity of `CanonM31`, `CanonF`, `CanonG` on concrete boundary and non-trivial
    inputs, instantiates field arithmetic, inverses, and encoders, and verifies malformed-byte
    rejection (`m31_decode`, `f_decode`, `g_decode`) on short slices (19 and 39 bytes) and
    non-canonical limbs (`= p`) in both the lower and upper halves.

Part 2 (`merkle_parent_and_checked_nonvacuity_probe`, `authenticate_21_nonvacuity_probe`):
  - Jointly instantiates `new_node`, `paired_checked`, `lone_checked` (even and odd), `truncated`,
    and `path_checked` on concrete `PrefixedNode` buffers, indices, sibling slices, and traces.
  - Witnesses `V2.Sound.RO.Exchange.Strict.Run.authenticate` on a concrete 21-level `Merge`.

Part 3 (`block_step_tagged_rows_vacuous`, `transcript_reader_and_fold_nonvacuity_probe`):
  - Proves that `frameBytes x claims r.val ≠ some (frame r data)` for EVERY tagged semantic row
    `r.val ≤ 27`, showing `Reader.block_step` is vacuous on all 28 tagged rows and only applies to
    untagged ordinary rows (`{31, 35, 49, 50, 51, 52, 53, 54, 55}`).
  - Jointly instantiates `block_step` on ordinary row `35#u8`, plus `scalar_g` and `fold_squeeze`
    on rows `32#u8` and `33#u8`.

Part 4 (`query_word7_boundary_probe`, `stateless_hash_nonlogging_probe`):
  - Witnesses the full word-7 boundary sequence (`query_step` at `n = 20, i = 7` -> `at_boundary`
    returning `done = false` at `n = 21, i = 8` -> `trailing_block` advancing state at `iter < 8`),
    plus `scan_step` (at `J = U32`, not `Line₁ = Fin (2^21)`), `exhausted`, and `trailing_scan`.
  - Witnesses that `trailing_block` succeeds under stateless `SHA H` even when the discarded
    output key `suffix d 1` is absent from the trace (`scanBlocks` returns `none`).
-/

namespace V2.Referee.Refine1
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Refine
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

private theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.wrapping_add a b = c := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_add_val_eq, UScalar.size_def, h]
  exact Nat.mod_eq_of_lt c.hBounds

/-- `M31.add` on non-canonical inputs `(P, P)` returns non-canonical `P`, confirming that
`CanonM31` is a real precondition rather than an artifact. -/
theorem m31_add_noncanon_counterexample :
    aspis_core.field.M31.add aspis_core.field.P aspis_core.field.P = Result.ok aspis_core.field.P ∧
    ¬ CanonM31 aspis_core.field.P := by
  have hp : aspis_core.field.P.val = 2147483647 := emitted_P_val
  have hsum : (U32.wrapping_add aspis_core.field.P aspis_core.field.P).val = 4294967294 := by
    rw [u32_add_no_wrap _ _ (by omega)]; omega
  have hge : aspis_core.field.P ≤ U32.wrapping_add aspis_core.field.P aspis_core.field.P := by
    change aspis_core.field.P.val ≤ (U32.wrapping_add aspis_core.field.P aspis_core.field.P).val
    omega
  have hsub : U32.wrapping_sub (U32.wrapping_add aspis_core.field.P aspis_core.field.P)
      aspis_core.field.P = aspis_core.field.P := by
    apply UScalar.val_eq_imp
    rw [u32_sub_no_wrap _ _ hge, hsum, hp]
  refine ⟨?_, ?_⟩
  · unfold aspis_core.field.M31.add
    simp only [bind_lift, ge_iff_le, hge, ↓reduceIte, hsub]
  · unfold CanonM31
    rw [emitted_P_val]
    exact lt_irrefl p

/-- `Pair.lean`'s helper `validPair` is equivalent to `Model.lean`'s `wordsOK x 40`. -/
theorem validPair_iff_wordsOK40 (x : Bytes) : validPair x ↔ wordsOK x 40 := by
  constructor
  · rintro ⟨hlen, hlo, hhi⟩
    refine ⟨hlen, fun i hi => ?_⟩
    change i < 10 at hi
    by_cases h5 : i < 5
    · have h := hlo.2 i h5
      have eq : Payload.word (x.take 20) (4 * i) = Payload.word x (4 * i) := by
        simp only [Payload.word, List.getElem?_take]
        simp [show 4 * i < 20 by omega, show 4 * i + 1 < 20 by omega,
              show 4 * i + 2 < 20 by omega, show 4 * i + 3 < 20 by omega]
      rwa [eq] at h
    · have h := hhi.2 (i - 5) (by omega)
      have eq : Payload.word (x.drop 20) (4 * (i - 5)) = Payload.word x (4 * i) := by
        simp only [Payload.word, List.getElem?_drop]
        have e0 : 20 + 4 * (i - 5) = 4 * i := by omega
        have e1 : 20 + (4 * (i - 5) + 1) = 4 * i + 1 := by omega
        have e2 : 20 + (4 * (i - 5) + 2) = 4 * i + 2 := by omega
        have e3 : 20 + (4 * (i - 5) + 3) = 4 * i + 3 := by omega
        rw [e0, e1, e2, e3]
      rwa [eq] at h
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, ⟨by simp [hlen], fun i hi => ?_⟩, ⟨by simp [hlen], fun i hi => ?_⟩⟩
    · change i < 5 at hi
      have h := hall i (by omega)
      have eq : Payload.word (x.take 20) (4 * i) = Payload.word x (4 * i) := by
        simp only [Payload.word, List.getElem?_take]
        simp [show 4 * i < 20 by omega, show 4 * i + 1 < 20 by omega,
              show 4 * i + 2 < 20 by omega, show 4 * i + 3 < 20 by omega]
      rwa [eq]
    · change i < 5 at hi
      have h := hall (i + 5) (by omega)
      have eq : Payload.word (x.drop 20) (4 * i) = Payload.word x (4 * (i + 5)) := by
        simp only [Payload.word, List.getElem?_drop]
        have e0 : 20 + 4 * i = 4 * (i + 5) := by omega
        have e1 : 20 + (4 * i + 1) = 4 * (i + 5) + 1 := by omega
        have e2 : 20 + (4 * i + 2) = 4 * (i + 5) + 2 := by omega
        have e3 : 20 + (4 * i + 3) = 4 * (i + 5) + 3 := by omega
        rw [e0, e1, e2, e3]
      rwa [eq]

private def sampleMaxM31 : U32 := 2147483646#u32
private def sampleF : Quintic := five 1#u32 2#u32 3#u32 4#u32 sampleMaxM31
private def sampleG : Decic := { lo := sampleF, hi := five 5#u32 0#u32 0#u32 0#u32 1#u32 }

private theorem canon_sampleMaxM31 : CanonM31 sampleMaxM31 := by
  unfold CanonM31 sampleMaxM31 p; decide

private theorem canon_sampleF : CanonF sampleF := by
  refine ⟨?_, ?_, ?_, ?_, canon_sampleMaxM31⟩ <;> (unfold CanonM31 sampleF five limb p; decide)

private theorem canon_sampleG : CanonG sampleG := by
  refine ⟨canon_sampleF, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold CanonM31 sampleG five limb p; decide)

/-- Non-vacuity of field arithmetic, inverses, encoders, and malformed-byte rejection across
`M31`, `Quintic`, and `Decic`. -/
theorem field_and_codec_nonvacuity_and_malformed_probe (laws : OptionLaws) :
    (∃ z, aspis_core.field.M31.add sampleMaxM31 sampleMaxM31 = Result.ok z ∧ CanonM31 z) ∧
    (∃ z, m31_inv sampleMaxM31 = Result.ok z ∧ CanonM31 z ∧ absM31 z = (absM31 sampleMaxM31)⁻¹) ∧
    (∃ z, Quintic.mul sampleF sampleF = Result.ok z ∧ CanonF z) ∧
    (∃ r, inv_f Quintic.ZERO = Result.ok r ∧ r = none) ∧
    (∃ z, inv_f sampleF = Result.ok (some z) ∧ CanonF z ∧ absF z = (absF sampleF)⁻¹) ∧
    (∃ z, Decic.mul sampleG sampleG = Result.ok z ∧ CanonG z ∧ absG z = absG sampleG * absG sampleG) ∧
    (∃ a, Decic.to_le_bytes sampleG = Result.ok a ∧ bytes a.val = modelG (absG sampleG)) ∧
    aspis_core.field.M31.from_le_bytes (Array.make 4#usize [255#u8, 255#u8, 255#u8, 127#u8]) =
      Result.ok none ∧
    Quintic.from_le_bytes (Array.to_slice (Array.repeat 19#usize 0#u8)) = Result.ok none ∧
    Quintic.from_le_bytes (Array.to_slice (Array.make 20#usize
      [255#u8, 255#u8, 255#u8, 127#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])) = Result.ok none ∧
    Decic.from_le_bytes (Array.to_slice (Array.repeat 39#usize 0#u8)) = Result.ok none ∧
    Decic.from_le_bytes (Array.to_slice (Array.make 40#usize
      [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
       0#u8, 0#u8, 0#u8, 0#u8,
       255#u8, 255#u8, 255#u8, 127#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])) = Result.ok none := by
  obtain ⟨z1, e1, c1, _⟩ := m31_add_refines sampleMaxM31 sampleMaxM31 canon_sampleMaxM31 canon_sampleMaxM31
  obtain ⟨z2, e2, c2, r2⟩ := m31_inverse sampleMaxM31 canon_sampleMaxM31
  obtain ⟨z3, e3, c3, _⟩ := f_mul sampleF sampleF canon_sampleF canon_sampleF
  have cz0 : CanonF Quintic.ZERO := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold CanonM31 Quintic.ZERO limb p; decide)
  obtain ⟨r0, er0, mr0, _⟩ := f_inverse Quintic.ZERO cz0
  have r0_none : r0 = none := by
    rw [abs_zero, ite_eq_left rfl] at mr0
    cases r0 with
    | none => rfl
    | some _ => simp at mr0
  have sf_ne : absF sampleF ≠ 0 := by
    intro h
    have h0 := (zero_iff sampleF canon_sampleF).mpr h
    have h1 := congrArg (fun l => l[0]?) h0
    simp [sampleF, five, Quintic.ZERO] at h1
  obtain ⟨rf, erf, mrf, crf⟩ := f_inverse sampleF canon_sampleF
  rw [ite_eq_right sf_ne] at mrf
  cases rf with
  | none => simp at mrf
  | some zf =>
    have hzf_abs : absF zf = (absF sampleF)⁻¹ := Option.some.inj mrf
    have hzf_c : CanonF zf := crf zf rfl
    obtain ⟨zg, eg, cg, rg⟩ := g_mul sampleG sampleG canon_sampleG canon_sampleG
    obtain ⟨ag, eag, rag⟩ := g_model_encode sampleG canon_sampleG
    obtain ⟨rm, erm, mrm, _⟩ := m31_decode (Array.make 4#usize [255#u8, 255#u8, 255#u8, 127#u8])
    have hm_none : rm = none := by
      have hp : ¬ Payload.word (bytes (Array.make 4#usize [255#u8, 255#u8, 255#u8, 127#u8]).val) 0 < p := by
        unfold Payload.word bytes byte p; decide
      rw [ite_eq_right hp] at mrm
      cases rm with
      | none => rfl
      | some _ => simp at mrm
    obtain ⟨rf19, erf19, mrf19, _⟩ := f_decode (Array.to_slice (Array.repeat 19#usize 0#u8))
    have hf19_none : rf19 = none := by
      have hne : ¬ wordsOK (bytes (Array.to_slice (Array.repeat 19#usize 0#u8)).val) 20 := by
        intro hw; have hl := hw.1; simp [bytes] at hl
      rw [ite_eq_right hne] at mrf19
      cases rf19 with | none => rfl | some _ => simp at mrf19
    let bad20 := Array.to_slice (Array.make 20#usize
      [255#u8, 255#u8, 255#u8, 127#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
    obtain ⟨rf20, erf20, mrf20, _⟩ := f_decode bad20
    have hf20_none : rf20 = none := by
      have hne : ¬ wordsOK (bytes bad20.val) 20 := by
        intro hw
        have h0 := hw.2 0 (by decide)
        revert h0
        unfold bad20 Payload.word bytes byte p; decide
      rw [ite_eq_right hne] at mrf20
      cases rf20 with | none => rfl | some _ => simp at mrf20
    obtain ⟨rg39, erg39, mrg39, _⟩ := g_decode laws (Array.to_slice (Array.repeat 39#usize 0#u8))
    have hg39_none : rg39 = none := by
      have hne : ¬ validPair (bytes (Array.to_slice (Array.repeat 39#usize 0#u8)).val) := by
        intro hw; have hl := hw.1; simp [bytes] at hl
      rw [ite_eq_right hne] at mrg39
      cases rg39 with | none => rfl | some _ => simp at mrg39
    let bad40 := Array.to_slice (Array.make 40#usize
      [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
       0#u8, 0#u8, 0#u8, 0#u8,
       255#u8, 255#u8, 255#u8, 127#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
       0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
    obtain ⟨rg40, erg40, mrg40, _⟩ := g_decode laws bad40
    have hg40_none : rg40 = none := by
      have hne : ¬ validPair (bytes bad40.val) := by
        rw [validPair_iff_wordsOK40]
        intro hw
        have h5 := hw.2 5 (by decide)
        revert h5
        unfold bad40 Payload.word bytes byte p; decide
      rw [ite_eq_right hne] at mrg40
      cases rg40 with | none => rfl | some _ => simp at mrg40
    exact ⟨⟨z1, e1, c1⟩, ⟨z2, e2, c2, r2⟩, ⟨z3, e3, c3⟩, ⟨r0, er0, r0_none⟩,
      ⟨zf, erf, hzf_c, hzf_abs⟩, ⟨zg, eg, cg, rg⟩, ⟨ag, eag, rag⟩,
      hm_none ▸ erm, hf19_none ▸ erf19, hf20_none ▸ erf20, hg39_none ▸ erg39, hg40_none ▸ erg40⟩

private def validLeafBytes : Bytes := [0x10, 0x72] ++ List.replicate 192 0

private theorem validLeafBytes_leaf : leaf validLeafBytes := by
  right
  refine ⟨?_, Or.inr rfl⟩
  rw [validLeafBytes, List.length_append, List.length_replicate]
  rfl

/-- Joint non-vacuity of `new_node`, `paired_checked`, `lone_checked` (even and odd), `truncated`,
and `path_checked` on concrete `PrefixedNode` buffers and traces. -/
theorem merkle_parent_and_checked_nonvacuity_probe
    (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) :
    let dLeaf := H validLeafBytes
    let a := value dLeaf
    let log : Trace := [event H (branch a a), event H validLeafBytes]
    (∃ pn : PrefixedNode, PrefixedNode.new_parent_prefixed = Result.ok pn ∧ tag pn) ∧
    (∃ src dst ix buf ix' dst',
      parent_level_loop.body sha s 2#usize 0#usize src (Array.to_slice (Array.repeat 0#usize 0#u8))
        ix 0#usize buf dst 0#usize 0#usize =
        Result.ok (.cont (ix', 0#usize, buf, dst', 2#usize, 1#usize)) ∧
      AtNode log ix' dst' 0#usize 0 1 validLeafBytes ∧
      AtNode log ix' dst' 0#usize 1 1 validLeafBytes) ∧
    (∃ src dst ix buf ix' buf' dst',
      parent_level_loop.body sha s 1#usize 32#usize src (Array.to_slice dLeaf)
        ix 0#usize buf dst 0#usize 0#usize =
        Result.ok (.cont (ix', 32#usize, buf', dst', 1#usize, 1#usize)) ∧
      tag buf' ∧ AtNode log ix' dst' 0#usize 0 1 validLeafBytes) ∧
    (∃ src dst ix buf ix' buf' dst',
      parent_level_loop.body sha s 1#usize 32#usize src (Array.to_slice dLeaf)
        ix 0#usize buf dst 0#usize 0#usize =
        Result.ok (.cont (ix', 32#usize, buf', dst', 1#usize, 1#usize)) ∧
      tag buf' ∧ AtNode log ix' dst' 0#usize 1 1 validLeafBytes) ∧
    (∃ src dst ix buf dst',
      parent_level_loop.body sha s 1#usize 16#usize src (Array.to_slice (Array.repeat 16#usize 0#u8))
        ix 0#usize buf dst 0#usize 0#usize =
        Result.ok (.done (ix, 0#usize, buf, dst', 0#usize, 0#usize))) ∧
    Checked log (climb H 0 a (fun _ => a) 1) (Strict.Run.path 0 1) validLeafBytes := by
  dsimp only
  let dLeaf := H validLeafBytes
  let a := value dLeaf
  let log : Trace := [event H (branch a a), event H validLeafBytes]
  obtain ⟨pn, hpn, htag⟩ := new_node
  let nodeA := replaceD pn dLeaf
  have hpref : Prefixed nodeA a := write_prefixed pn dLeaf htag
  let src : Buffer := Array.repeat 21#usize nodeA
  let dst : Buffer := Array.repeat 21#usize pn
  have hsrc : ∀ k : Usize, k.val < 21 → get21 src k = nodeA := by
    intro k hk
    rw [get21, show src.val = List.replicate 21 nodeA from Array.repeat_val _ _,
        List.getElem?_replicate, ite_eq_left hk]
    rfl
  have hdst0 : tag (get21 dst 0#usize) := by
    have h0 : get21 dst 0#usize = pn := by
      rw [get21, show dst.val = List.replicate 21 pn from Array.repeat_val _ _,
          List.getElem?_replicate, ite_eq_left (by decide)]
      rfl
    rw [h0]; exact htag
  have hchk0 : Checked log a (Strict.Run.path 0 0) validLeafBytes :=
    ⟨validLeafBytes_leaf, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have hchk1 : Checked log a (Strict.Run.path 1 0) validLeafBytes := hchk0
  have hhit : event H (branch a a) ∈ log := List.mem_cons_self
  have hinc0 : inc 0#usize = 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hadd02 : Usize.wrapping_add 0#usize 2#usize = 2#usize := usize_add_eq 0#usize 2#usize 2#usize rfl
  have hnext0 : nextAt 0#usize = 32#usize := usize_add_eq 0#usize 32#usize 32#usize rfl
  have hlen0 : Slice.len (Array.to_slice (Array.repeat 0#usize 0#u8)) = 0#usize :=
    UScalar.val_eq_imp _ _ (by simp [Slice.len, Array.val_to_slice])
  have hlen32 : Slice.len (Array.to_slice dLeaf) = 32#usize :=
    UScalar.val_eq_imp _ _ (by simp [Slice.len, Array.val_to_slice])
  have hlen16 : Slice.len (Array.to_slice (Array.repeat 16#usize 0#u8)) = 16#usize :=
    UScalar.val_eq_imp _ _ (by simp [Slice.len, Array.val_to_slice])
  -- 1. paired_checked
  let ixPair : Keys := put (put (Array.repeat 21#usize 0#u32) 0#usize 0#u32) 1#usize 1#u32
  have hixP0 : get21 ixPair 0#usize = 0#u32 := by
    simp [ixPair, get21, put, Array.set_val_eq]
  have hixP1 : get21 ixPair 1#usize = 1#u32 := by
    simp [ixPair, get21, put, Array.set_val_eq]
  have hp_eq : parent (get21 ixPair (inc 0#usize)) = parent (get21 ixPair 0#usize) := by
    rw [hinc0, hixP0, hixP1]; decide
  obtain ⟨ixP', dstP', epP, haP0, haP1⟩ := paired_checked H hash s 2#usize 0#usize src dst
    (Array.to_slice (Array.repeat 0#usize 0#u8)) ixPair pn 0#usize 0#usize
    (by decide) (by decide) (by decide) (by rw [hinc0]; decide) hp_eq a a
    (by rw [hsrc 0#usize (by decide)]; exact hpref)
    (by rw [hinc0, hsrc 1#usize (by decide)]; exact hpref)
    (by rw [hinc0, hixP0, hixP1]; decide)
    hdst0 log 0 1 0 validLeafBytes validLeafBytes
    (by rw [hixP0]; rfl)
    (by rw [hinc0, hixP1]; rfl)
    hchk0 hchk1 hhit
  rw [hlen0, hadd02, hinc0] at epP
  -- 2. lone_checked (even: cur = 0)
  let ixEven : Keys := Array.repeat 21#usize 0#u32
  have hixE0 : get21 ixEven 0#usize = 0#u32 := by
    rw [get21, show ixEven.val = List.replicate 21 0#u32 from Array.repeat_val _ _,
        List.getElem?_replicate, ite_eq_left (by decide)]
    rfl
  have hsib_bytes : bytes (((Array.to_slice dLeaf).val.drop (0#usize).val).take 32) = octets a := by
    have hd : dLeaf.val.length = 32 := dLeaf.property
    simp [Array.val_to_slice, List.take_of_length_le hd.le, a, octets_value]
  have hnot1 : ¬ inc 0#usize < 1#usize := by rw [hinc0]; decide
  obtain ⟨ixE', bufE', dstE', epE, htE, haE⟩ := lone_checked H hash s 1#usize 0#usize src dst
    (Array.to_slice dLeaf) ixEven pn 0#usize 0#usize
    (by decide) (by decide) (by decide) (fun h => absurd h hnot1)
    (by simp [Array.val_to_slice]) a a
    (by rw [hsrc 0#usize (by decide)]; exact hpref)
    hsib_bytes htag hdst0 log 0 0 validLeafBytes
    (by rw [hixE0]; rfl) hchk0
    (by rw [hixE0]; simpa [sideKey] using hhit)
  rw [hlen32, hnext0, hinc0] at epE
  -- 3. lone_checked (odd: cur = 1)
  let ixOdd : Keys := Array.repeat 21#usize 1#u32
  have hixO0 : get21 ixOdd 0#usize = 1#u32 := by
    rw [get21, show ixOdd.val = List.replicate 21 1#u32 from Array.repeat_val _ _,
        List.getElem?_replicate, ite_eq_left (by decide)]
    rfl
  obtain ⟨ixO', bufO', dstO', epO, htO, haO⟩ := lone_checked H hash s 1#usize 0#usize src dst
    (Array.to_slice dLeaf) ixOdd pn 0#usize 0#usize
    (by decide) (by decide) (by decide) (fun h => absurd h hnot1)
    (by simp [Array.val_to_slice]) a a
    (by rw [hsrc 0#usize (by decide)]; exact hpref)
    hsib_bytes htag hdst0 log 1 0 validLeafBytes
    (by rw [hixO0]; rfl) hchk1
    (by rw [hixO0]; simpa [sideKey] using hhit)
  rw [hlen32, hnext0, hinc0] at epO
  -- 4. truncated
  obtain ⟨dstT', epT⟩ := truncated s 1#usize 0#usize src dst
    (Array.to_slice (Array.repeat 16#usize 0#u8)) ixEven pn 0#usize 0#usize
    (by decide) (by decide) (by decide) (fun h => absurd h hnot1)
    (by rw [hnext0, hlen16]; decide)
  rw [hlen16] at epT
  -- 5. path_checked
  have hpc := path_checked H log 0 validLeafBytes (fun _ => a) (fun _ => 0#u32) 1
    validLeafBytes_leaf (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun k hk => by interval_cases k; rfl)
    (fun k hk => by interval_cases k; simpa [climb, sideKey] using hhit)
  exact ⟨⟨pn, hpn, htag⟩, ⟨src, dst, ixPair, pn, ixP', dstP', epP, haP0, haP1⟩,
    ⟨src, dst, ixEven, pn, ixE', bufE', dstE', epE, htE, haE⟩,
    ⟨src, dst, ixOdd, pn, ixO', bufO', dstO', epO, htO, haO⟩,
    ⟨src, dst, ixEven, pn, dstT', epT⟩, hpc⟩

private def uniformChain (H : Bytes → Block) (a0 : Digest) : ℕ → Digest
  | 0 => a0
  | n + 1 => value (H (branch (uniformChain H a0 n) (uniformChain H a0 n)))

/-- Non-vacuity of the ported 21-level `Merge` structure and `authenticate` theorem in `Model.lean`. -/
theorem authenticate_21_nonvacuity_probe (H : Bytes → Block) :
    ∃ (t : Trace) (u : Strict.Run.Locations) (data : Fin 21 → Bytes) (root : Digest),
      ∀ j : Fin 21, Checked t root (Strict.Run.path (u j) 21) (data j) := by
  let a0 : Digest := value (H validLeafBytes)
  let t : Trace :=
    (validLeafBytes, a0) ::
    (List.range 21).map (fun n =>
      (branch (uniformChain H a0 n) (uniformChain H a0 n), uniformChain H a0 (n + 1)))
  let u : Strict.Run.Locations := fun j => j.val
  let data : Fin 21 → Bytes := fun _ => validLeafBytes
  let layers : Strict.Run.Layers := fun n _ => uniformChain H a0 n
  have hmerge : Strict.Run.Merge t u data (uniformChain H a0 21) layers := by
    refine ⟨fun j => by have := j.isLt; change j.val < 2^21; omega,
      fun j => ⟨validLeafBytes_leaf, List.mem_cons_self⟩,
      fun n hn i _ => ?_, rfl⟩
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)
  exact ⟨t, u, data, uniformChain H a0 21, fun j => Strict.Run.authenticate hmerge j⟩

private theorem frameBytes_ne_untagged {r : U8} {x claims : Bytes} {data : Slice U8}
    {tag : Bytes} {n : ℕ} (hs : shape r.val = some (tag, n))
    (htag : tag.length = 1) (hb : tag[0]? ≠ some ((n + 1).toUInt8)) :
    frameBytes x claims r.val ≠ some (frame r data) := by
  intro heq
  unfold frameBytes at heq
  rw [hs] at heq
  simp only [Option.bind_eq_bind, Option.bind_some] at heq
  by_cases hcond : (r.val ≤ 27 → slice x (recordOffset r.val) 5 = tag ++ le32 n) ∧
      (pieces x claims r.val n).length = n ∧
      (r.val ≠ 4 → if r.val = 33 then wordsOK ((pieces x claims r.val n).drop 32) 240
                   else wordsOK (pieces x claims r.val n) n)
  · rw [ite_eq_left hcond] at heq
    have hbytes := Option.some.inj heq
    have hlen := congrArg List.length hbytes
    have hb2 := congrArg (fun l => l[2]?) hbytes
    simp only [frame, le32, bytes, List.length_append, List.length_cons, List.length_nil,
      List.length_map, htag, hcond.2.1] at hlen
    have hdlen : data.val.length = n + 1 := by omega
    obtain ⟨t0, rfl⟩ := List.length_eq_one_iff.mp htag
    simp only [frame, le32, hdlen, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero] at hb2
    exact hb hb2
  · rw [ite_eq_right hcond] at heq
    cases heq

/-- `Reader.block_step`'s framing hypothesis `frameBytes x claims r.val = some (frame r data)` is
unsatisfiable (vacuous) on EVERY tagged semantic row `r.val ≤ 27`, because `frameBytes` emits a
1-byte tag before `le32 n` whereas `frame` omits the tag. -/
theorem block_step_tagged_rows_vacuous (r : U8) (hr : r.val ≤ 27)
    (x claims : Bytes) (data : Slice U8) :
    frameBytes x claims r.val ≠ some (frame r data) := by
  have hshape :
      (shape r.val = some ([0], 0)) ∨
      (shape r.val = some ([1], 32)) ∨
      (shape r.val = some ([2], 20)) ∨
      (shape r.val = some ([2], 540)) ∨
      (shape r.val = some ([3], 2400)) := by
    unfold shape
    interval_cases r.val <;> simp
  rcases hshape with hs | hs | hs | hs | hs
  · exact frameBytes_ne_untagged hs rfl (by decide)
  · exact frameBytes_ne_untagged hs rfl (by decide)
  · exact frameBytes_ne_untagged hs rfl (by decide)
  · exact frameBytes_ne_untagged hs rfl (by decide)
  · exact frameBytes_ne_untagged hs rfl (by decide)

/-- Joint non-vacuity of `Reader.block_step` on ordinary untagged row `35#u8`, plus `Fold.scalar_g`
and `Fold.fold_squeeze` on rows `32#u8` and `33#u8`. -/
theorem transcript_reader_and_fold_nonvacuity_probe
    (H : Bytes → Block) (h : SHA H) (st : State) :
    let empty : Slice U8 := Array.to_slice (Array.repeat 0#usize 0#u8)
    let stops : Stops := { outside := fun _ => 0, scan := 0 }
    let keys := blockKeys H st 35#u8 empty
    let b : Script keys.length := fun _ _ => { pos := ⟨0, by simp [keys, blockKeys]⟩, prev := 0, root := 0, path := [] }
    (∃ d next,
      TranscriptF5.block sha st 35#u8 empty = Result.ok (d, next) ∧
      (keys.map (event H)).lookup (suffix (H (absorbKey st 35#u8 empty)) 1) = some (value d) ∧
      step (keys.map (event H)) b [] [] stops (value st.state) 35 = some (value next.state)) ∧
    (∀ (r : U8) (nz : Bool),
      r.val = 32 ∨ r.val = 33 →
      let d := H (absorbKey st r empty)
      let fkeys := [suffix d 2, drawKey d 1, drawKey d 0]
      TranscriptF5.scalar_g sha st r empty nz = (do
        let q ← samplePair nz (H (drawKey d 0)) (H (drawKey d 1))
        Result.ok (q, { st with state := H (suffix d 2) })) ∧
      squeezeRow (fkeys.map (event H)) stops r.val (value d) = some (value (H (suffix d 2)))) := by
  intro empty stops keys b
  have hlen : empty.val.length < 2^32 := by simp [empty]
  have hfr : frameBytes [] [] (35#u8).val = some (frame 35#u8 empty) := by
    apply ordinary_frame [] [] 35#u8 empty 0 (by decide) (by decide)
    · simp [pieces, empty, bytes]
    · exact ⟨by simp [empty, bytes], fun i hi => by omega⟩
    · decide
  have hstep := block_step H h st 35#u8 empty hlen [] [] stops hfr
    (by decide) keys [] [] (by simp [keys]) b rfl
  refine ⟨hstep, fun r nz hr => ?_⟩
  refine ⟨scalar_g H h st r empty hlen nz, ?_⟩
  apply fold_squeeze H (H (absorbKey st r empty)) stops r.val hr
  · intro i
    fin_cases i
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

private def makeKeys20 : Keys :=
  Array.make 21#usize
    [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
     10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32, 0#u32]

private def makeBlockWord7Eq20 : Block :=
  Array.make 32#usize
    [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
     0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
     0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
     0#u8, 0#u8, 0#u8, 0#u8, 20#u8, 0#u8, 0#u8, 0#u8]

/-- Concrete witness of the word-7 boundary quirk: accepting the 21st distinct query at word 7
transitions to `(n = 21, i = 8)`, where `at_boundary` returns `done = false`, and the next outer
iteration (`trailing_block`, `iter < 8`) advances the transcript state one extra time without
adding a query. Also checks `scan_step` (note `J = U32`, not `Fin (2^21)`). -/
theorem query_word7_boundary_probe
    (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (buf : Array U8 33#usize) (old d : Block) :
    (queryWord makeBlockWord7Eq20 7#usize).val = 20 ∧
    (∃ a' n',
      TranscriptF5.queries_loop0_loop0.body makeBlockWord7Eq20 makeKeys20 20#usize 7#usize 7#usize =
        Result.ok (.cont (a', n', 8#usize, 8#usize)) ∧
      seen a' n' = seen makeKeys20 20#usize ++ [queryWord makeBlockWord7Eq20 7#usize] ∧
      TranscriptF5.queries_loop0_loop0 a' 21#usize 8#usize makeBlockWord7Eq20 8#usize =
        Result.ok (a', 21#usize, 8#usize, false) ∧
      TranscriptF5.queries_loop0.body sha s a' 21#usize 8#usize buf old d 1#usize =
        Result.ok (.done (a', 21#usize, H (suffix d 2))) ∧
      TranscriptF5.queries_loop0.body sha s a' 21#usize 8#usize buf old d 8#usize =
        Result.ok (.done (a', 21#usize, d))) ∧
    (∃ a' n',
      TranscriptF5.queries_loop0_loop0.body makeBlockWord7Eq20 makeKeys20 20#usize 7#usize 7#usize =
        Result.ok (.cont (a', n', 8#usize, 8#usize)) ∧
      Partial.scan 1 (fun _ : Fin 1 => some (queryWord makeBlockWord7Eq20 7#usize))
          (seen makeKeys20 20#usize).toFinset =
        Partial.scan 0 (Fin.tail (fun _ : Fin 1 => some (queryWord makeBlockWord7Eq20 7#usize)))
          (seen a' n').toFinset) := by
  have hqv : (queryWord makeBlockWord7Eq20 7#usize).val = 20 := by
    rw [query_val]
    unfold makeBlockWord7Eq20 Payload.word bytes byte
    decide
  have hnotmem : queryWord makeBlockWord7Eq20 7#usize ∉ seen makeKeys20 20#usize := by
    intro hm
    have hvals : (queryWord makeBlockWord7Eq20 7#usize).val ∈ (seen makeKeys20 20#usize).map UScalar.val :=
      List.mem_map_of_mem hm
    rw [hqv] at hvals
    revert hvals
    unfold seen makeKeys20
    decide
  have hinc7 : inc 7#usize = 8#usize := usize_add_eq 7#usize 1#usize 8#usize rfl
  obtain ⟨a', n', eq1, hseen⟩ := query_step makeBlockWord7Eq20 makeKeys20 20#usize 7#usize 7#usize
    (by decide) (by decide) (by decide)
  rw [ite_eq_right hnotmem] at hseen
  rw [hinc7] at eq1
  obtain ⟨a2, n2, eq2, hscan⟩ := scan_step makeBlockWord7Eq20 makeKeys20 20#usize 7#usize 7#usize
    (by decide) (by decide) (by decide) (m := 0)
    (fun _ : Fin 1 => some (queryWord makeBlockWord7Eq20 7#usize)) rfl
  rw [hinc7] at eq2
  exact ⟨hqv, ⟨a', n', eq1, hseen, at_boundary makeBlockWord7Eq20 a' 8#usize,
    trailing_block H h s a' 8#usize 1#usize buf old d (by decide),
    exhausted s a' 21#usize 8#usize buf old d⟩, ⟨a2, n2, eq2, hscan⟩⟩

/-- Stateless `SHA H` non-logging probe: `trailing_block` succeeds and returns the advanced state
`H (suffix d 2)` even when the discarded output key `suffix d 1` is absent from the trace `keys`,
causing `scanBlocks` in `Model.lean` to return `none`. -/
theorem stateless_hash_nonlogging_probe
    (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (draws : Usize) (buf : Array U8 33#usize) (old d : Block) :
    let keys : List Bytes := [suffix d 2]
    TranscriptF5.queries_loop0.body sha s a 21#usize draws buf old d 0#usize =
      Result.ok (.done (a, 21#usize, H (suffix d 2))) ∧
    scanBlocks (keys.map (event H)) 1 (value d) = none := by
  refine ⟨trailing_block H h s a draws 0#usize buf old d (by decide), ?_⟩
  have hne : suffix d 1 ≠ suffix d 2 := by
    intro heq
    have h1 := List.append_cancel_left heq
    simp at h1
  have hbeq : (suffix d 1 == suffix d 2) = false := beq_eq_false_iff_ne.mpr hne
  change (do guard (presentHash [(suffix d 2, value (H (suffix d 2)))] (value d) [1])
             let next ← advance [(suffix d 2, value (H (suffix d 2)))] (value d) [2]
             scanBlocks [(suffix d 2, value (H (suffix d 2)))] 0 next) = none
  have hph : presentHash [(suffix d 2, value (H (suffix d 2)))] (value d) [1] = false := by
    change (List.lookup (suffix d 1) [(suffix d 2, value (H (suffix d 2)))]).isSome = false
    rw [List.lookup, hbeq]
    rfl
  rw [hph]
  rfl

#print axioms m31_add_noncanon_counterexample
#print axioms validPair_iff_wordsOK40
#print axioms field_and_codec_nonvacuity_and_malformed_probe
#print axioms merkle_parent_and_checked_nonvacuity_probe
#print axioms authenticate_21_nonvacuity_probe
#print axioms block_step_tagged_rows_vacuous
#print axioms transcript_reader_and_fold_nonvacuity_probe
#print axioms query_word7_boundary_probe
#print axioms stateless_hash_nonlogging_probe
end
end V2.Referee.Refine1
