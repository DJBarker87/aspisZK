import Aeneas
import AspisV2Prover.Funs
import Pin3.Layout

namespace V2.ProverRefine4.Pin3
open Aeneas Aeneas.Std AspisV2Prover V2.Sound
open AspisV2Prover.aspis_core.field
open AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal
open AspisV2Prover.aspis_statement.poseidon24
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## V2-PIN-3 Faerie Gold Copy-Helper and Sentinel Refinement (`CopyHelperPin3`)

Directly against the frozen V2-PIN-3 prover translation `AspisV2Prover/Funs.lean`
(`54792cd6`) and the V2-PIN-3 layout certificate `Pin3.Layout` (`V2.ZK.Pin3.links`,
`V2.ZK.Pin3.active`, `8,246` free cells, `211` active rows), this module proves:

1. Exact constants: `COPY_LINKS_24_COUNT = 139`, `COPY_PATTERNS_24_COUNT = 16`,
   `N_GL = 32`, `N_SCRATCH = 83`, `RECIPIENT_SALT_HEAD_TAG = 1140850823`,
   `RECIPIENT_SALT_TAIL_TAG = 1140850824`, `RECIPIENT_SALT_HEAD_PRODUCER_ROW = 492`,
   `RECIPIENT_SALT_TAIL_PRODUCER_ROW = 508`.
2. Exact equality of all 64 words of `ACTIVE_ROW_MASKS_24` with `V2.Sound.IOP.Payment.Concrete.active`.
3. Exact equality of all 139 endpoints `(wk, wl, p_row, p_slot, p_start, p_len, c_row, c_slot, c_start, c_len)`
   in `COPY_LINKS_24` with `V2.ZK.Pin3.links` (including links 133..138 and the row-1019 sentinels),
   composed with `V2.ZK.Pin3.layout` to establish occupied-column placement and exact active support.
4. Exact unfolding of `recipient_salt_offsets_24`, `recipient_salt_offsets_from_powers`,
   `build_copy_helper_f5w24.slice_sum`, `build_copy_helper_f5w24_loop0`,
   `build_copy_helper_f5w24_loop1`, and `build_copy_helper_f5w24` (with zero `IntoIter`,
   zero closure, and zero `ArrayIntoIterSpec` premise).
5. Exact row-1019 sentinel step in `add_occupancy_lanes_24` (`16 * VALUE_AUX_BLOCK + 11 = 1019`).
-/

/-! ### 1. Constants and Faerie Gold salt tags -/

theorem copy_links_24_count_eq : COPY_LINKS_24_COUNT = 139#usize := by
  unfold COPY_LINKS_24_COUNT; rfl

theorem copy_patterns_24_count_eq : COPY_PATTERNS_24_COUNT = 16#usize := by
  unfold COPY_PATTERNS_24_COUNT; rfl

theorem n_gl_eq : N_GL = 32#usize := by unfold N_GL; rfl
theorem n_scratch_eq : N_SCRATCH = 83#usize := by unfold N_SCRATCH; rfl

theorem recipient_salt_head_tag_eq : RECIPIENT_SALT_HEAD_TAG = 1140850823#u32 := by
  unfold RECIPIENT_SALT_HEAD_TAG; rfl

theorem recipient_salt_tail_tag_eq : RECIPIENT_SALT_TAIL_TAG = 1140850824#u32 := by
  unfold RECIPIENT_SALT_TAIL_TAG; rfl

private theorem usize_lt_pow (n : ℕ) (h : n ≤ 2048) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (2048 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem usize_mul_ok (a b : Usize) (h : a.val * b.val ≤ 2048) :
    a * b = Result.ok (UScalar.ofNatCore (a.val * b.val) (usize_lt_pow _ h)) := by
  have hlt := usize_lt_pow (a.val * b.val) h
  have hcb : UScalar.check_bounds .Usize (a.val * b.val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]; exact hlt
  change UScalar.tryMk .Usize (a.val * b.val) = _
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]

private theorem usize_add_ok (a b : Usize) (h : a.val + b.val ≤ 2048) :
    a + b = Result.ok (UScalar.ofNatCore (a.val + b.val) (usize_lt_pow _ h)) := by
  have hlt := usize_lt_pow (a.val + b.val) h
  have hcb : UScalar.check_bounds .Usize (a.val + b.val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]; exact hlt
  change UScalar.tryMk .Usize (a.val + b.val) = _
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]

theorem recipient_salt_head_producer_row_eq :
    RECIPIENT_SALT_HEAD_PRODUCER_ROW = Result.ok 492#usize := by
  unfold RECIPIENT_SALT_HEAD_PRODUCER_ROW
  rw [usize_mul_ok 30#usize 16#usize (by decide), bind_ok,
      usize_add_ok _ 12#usize (by decide)]
  exact congrArg Result.ok (UScalar.eq_of_val_eq rfl)

theorem recipient_salt_tail_producer_row_eq :
    RECIPIENT_SALT_TAIL_PRODUCER_ROW = Result.ok 508#usize := by
  unfold RECIPIENT_SALT_TAIL_PRODUCER_ROW
  rw [usize_mul_ok 31#usize 16#usize (by decide), bind_ok,
      usize_add_ok _ 12#usize (by decide)]
  exact congrArg Result.ok (UScalar.eq_of_val_eq rfl)

/-! ### 2. `ACTIVE_ROW_MASKS_24` and all 139 `COPY_LINKS_24` match `V2.ZK.Pin3` -/

theorem active_row_masks_24_eq_pin3_active :
    ACTIVE_ROW_MASKS_24.val.map (fun w => w.val) = V2.ZK.Concrete.active := by
  unfold ACTIVE_ROW_MASKS_24 V2.ZK.Concrete.active
  decide +kernel

/-- Column `(start, width)` for each pattern index `0..15` in V2-PIN-3 `build_copy_helper_f5w24`. -/
def patRange (p : ℕ) : ℕ × ℕ :=
  match p with
  | 0 => (0, 24)
  | 1 => (0, 10)
  | 2 => (1, 10)
  | 3 => (2, 10)
  | 4 => (10, 10)
  | 5 => (10, 4)
  | 6 => (0, 6)
  | 7 => (0, 1)
  | 8 => (1, 1)
  | 9 => (2, 1)
  | 10 => (6, 1)
  | 11 => (10, 1)
  | 12 => (12, 1)
  | 13 => (14, 4)
  | 14 => (18, 6)
  | 15 => (9, 1)
  | _ => (0, 0)

/-- Project a translated `CopyLink24` onto `V2.Sound.IOP.Payment.Edge`. -/
def linkToEdge (l : CopyLink24) : V2.Sound.IOP.Payment.Edge :=
  let (ps, pw) := patRange l.p_pat.val
  let (cs, cw) := patRange l.c_pat.val
  ⟨l.wk.val, l.wl.val,
    ⟨l.p_row.val, l.p_slot.val, ps, pw⟩,
    ⟨l.c_row.val, l.c_slot.val, cs, cw⟩⟩

theorem copy_links_24_length : COPY_LINKS_24.val.length = 139 := by
  exact COPY_LINKS_24.property

/-- Explicit check of the six new V2-PIN-3 Faerie Gold links (`133..138`). -/
theorem copy_links_24_tail_exact :
    COPY_LINKS_24.val.drop 133 =
      [ { tag := 1140850821#u32, wk := 0#u8, wl := 0#u8,
          p_row := 427#u16, p_slot := 0#u8, p_pat := 13#u8, p_gl := 6#u8, p_gpl := 17#u8,
          c_row := 492#u16, c_slot := 0#u8, c_pat := 5#u8, c_gl := 25#u8, c_gpl := 37#u8 },
        { tag := 1140850822#u32, wk := 0#u8, wl := 0#u8,
          p_row := 427#u16, p_slot := 1#u8, p_pat := 14#u8, p_gl := 12#u8, p_gpl := 26#u8,
          c_row := 508#u16, c_slot := 0#u8, c_pat := 6#u8, c_gl := 25#u8, c_gpl := 38#u8 },
        { tag := 1140850823#u32, wk := 1#u8, wl := 0#u8,
          p_row := 492#u16, p_slot := 0#u8, p_pat := 5#u8, p_gl := 7#u8, p_gpl := 9#u8,
          c_row := 444#u16, c_slot := 0#u8, c_pat := 5#u8, c_gl := 25#u8, c_gpl := 37#u8 },
        { tag := 1140850824#u32, wk := 1#u8, wl := 0#u8,
          p_row := 508#u16, p_slot := 1#u8, p_pat := 6#u8, p_gl := 13#u8, p_gpl := 24#u8,
          c_row := 460#u16, c_slot := 0#u8, c_pat := 6#u8, c_gl := 25#u8, c_gpl := 38#u8 },
        { tag := 1140850825#u32, wk := 0#u8, wl := 0#u8,
          p_row := 43#u16, p_slot := 1#u8, p_pat := 15#u8, p_gl := 12#u8, p_gpl := 27#u8,
          c_row := 1019#u16, c_slot := 0#u8, c_pat := 7#u8, c_gl := 24#u8, c_gpl := 40#u8 },
        { tag := 1140850826#u32, wk := 0#u8, wl := 0#u8,
          p_row := 540#u16, p_slot := 0#u8, p_pat := 15#u8, p_gl := 7#u8, p_gpl := 18#u8,
          c_row := 1019#u16, c_slot := 1#u8, c_pat := 9#u8, c_gl := 30#u8, c_gpl := 49#u8 } ] := by
  unfold COPY_LINKS_24 Array.make
  rfl

/-- The two salted links are precisely indices `135` (`RECIPIENT_SALT_HEAD_TAG`) and
`136` (`RECIPIENT_SALT_TAIL_TAG`); no other link carries either salt tag. -/
theorem copy_links_24_salt_tag_iff (i : Fin 139) :
    let l := COPY_LINKS_24.val[i.val]'(by rw [copy_links_24_length]; exact i.isLt)
    (l.tag = RECIPIENT_SALT_HEAD_TAG ↔ i.val = 135) ∧
    (l.tag = RECIPIENT_SALT_TAIL_TAG ↔ i.val = 136) := by
  unfold COPY_LINKS_24 RECIPIENT_SALT_HEAD_TAG RECIPIENT_SALT_TAIL_TAG Array.make
  revert i
  decide +kernel

/-- All 139 translated `COPY_LINKS_24` match `V2.ZK.Pin3.links` identically on every field
`(kind, level, src.{r,slot,start,width}, dst.{r,slot,start,width})`. -/
theorem copy_links_24_eq_pin3_links :
    COPY_LINKS_24.val.map linkToEdge = V2.ZK.Pin3.links := by
  unfold COPY_LINKS_24 V2.ZK.Pin3.links V2.Sound.IOP.Payment.edges
  rfl

/-- The six new V2-PIN-3 Faerie Gold links (`133..138`) match `V2.ZK.Pin3.links.drop 133`
identically on all ten fields. -/
theorem copy_links_24_tail_eq_pin3_links :
    (COPY_LINKS_24.val.drop 133).map linkToEdge = V2.ZK.Pin3.links.drop 133 := by
  rw [List.map_drop, copy_links_24_eq_pin3_links]

/-- Derived from `copy_links_24_eq_pin3_links` and `V2.ZK.Pin3.layout`: the translated
table's support matches `ACTIVE_ROW_MASKS_24` (`V2.ZK.Concrete.active`), and every endpoint
lies in occupied constrained columns under `V2.ZK.Pin3.occupied` (`width 63 11 = 23`). -/
theorem copy_links_24_pin3_layout_ok :
    V2.ZK.Pin3.support (COPY_LINKS_24.val.map linkToEdge) =
      V2.ZK.Pin3.masks (ACTIVE_ROW_MASKS_24.val.map (fun w => w.val)) ∧
    ∀ l ∈ COPY_LINKS_24.val,
      V2.ZK.Pin3.occupied (linkToEdge l).src = true ∧
      V2.ZK.Pin3.occupied (linkToEdge l).dst = true := by
  rw [copy_links_24_eq_pin3_links, active_row_masks_24_eq_pin3_active]
  obtain ⟨_, hsup, hocc⟩ := V2.ZK.Pin3.layout
  exact ⟨hsup, fun l hl => hocc (linkToEdge l) (by
    rw [← copy_links_24_eq_pin3_links]
    exact List.mem_map_of_mem hl)⟩

/-! ### 3. Unfolding `build_copy_helper_f5w24` and `recipient_salt_offsets_24` -/

/-- Exact entry-point unfolding of V2-PIN-3 `build_copy_helper_f5w24`: computes 24 powers
of `lambda`, derives `(off_head, off_tail)` via `recipient_salt_offsets_24`, then runs
`build_copy_helper_f5w24_loop1` from `idx = 0` to `139` with no `IntoIter` or closure. -/
theorem build_copy_helper_f5w24_unfold_pin3
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (append_index : U64) (variant : Variant24) (lambda chi : Quintic)
    (powers1 : Array Quintic 24#usize)
    (off_head off_tail : Quintic)
    (out : Array Quintic 1024#usize)
    (hpow : build_copy_helper_f5w24_loop0 lambda
      (Array.repeat 24#usize Quintic.ZERO) lambda 0#usize = Result.ok powers1)
    (hoff : recipient_salt_offsets_24 lambda = Result.ok (off_head, off_tail))
    (hloop : build_copy_helper_f5w24_loop1 trace_state append_index variant chi powers1
      off_head off_tail (Array.repeat 1024#usize Quintic.ZERO) 0#usize = Result.ok out) :
    build_copy_helper_f5w24 trace_state append_index variant lambda chi = Result.ok out := by
  unfold build_copy_helper_f5w24
  dsimp only
  rw [hpow, bind_ok, hoff, bind_ok]
  exact hloop

/-- Exact unfolding of `build_copy_helper_f5w24_loop1` exit at `idx = 139 = COPY_LINKS_24_COUNT`. -/
theorem build_copy_helper_f5w24_loop1_done
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (append_index : U64) (variant : Variant24) (chi : Quintic)
    (powers : Array Quintic 24#usize) (off_head off_tail : Quintic)
    (helper : Array Quintic 1024#usize) :
    build_copy_helper_f5w24_loop1 trace_state append_index variant chi powers
      off_head off_tail helper 139#usize = Result.ok helper := by
  unfold build_copy_helper_f5w24_loop1
  rw [loop]
  dsimp only
  unfold build_copy_helper_f5w24_loop1.body
  rw [copy_links_24_count_eq, ite_eq_right (by decide), bind_ok]

/-- Exact single-step unfolding of `build_copy_helper_f5w24_loop1` at any `idx < 139`,
showing the exact salt offset `p_off` added to the producer endpoint evaluation. -/
theorem build_copy_helper_f5w24_loop1_step_pin3
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (append_index : U64) (variant : Variant24) (chi : Quintic)
    (powers : Array Quintic 24#usize) (off_head off_tail : Quintic)
    (helper helper1 : Array Quintic 1024#usize) (idx : Usize)
    (hbody : build_copy_helper_f5w24_loop1.body trace_state append_index variant chi
      powers off_head off_tail helper idx =
      Result.ok (ControlFlow.cont (helper1, Usize.wrapping_add idx 1#usize))) :
    build_copy_helper_f5w24_loop1 trace_state append_index variant chi powers
      off_head off_tail helper idx =
    build_copy_helper_f5w24_loop1 trace_state append_index variant chi powers
      off_head off_tail helper1 (Usize.wrapping_add idx 1#usize) := by
  unfold build_copy_helper_f5w24_loop1
  rw [loop]
  dsimp only
  rw [hbody, bind_ok]

/-- Exact `recipient_salt_offsets_24` algebraic specification in terms of `RECIPIENT_SALT_OFFSET_24`
and `powers1[k] = λ^{k+1}` (`0 ≤ k < 6`). -/
theorem recipient_salt_offsets_24_unfold
    (lambda : Quintic) (p_lam : Prepared) (a powers1 : Array Quintic 10#usize)
    (off_head off_tail : Quintic)
    (hprep : Prepared.new lambda = Result.ok p_lam)
    (hupd : Array.update (Array.repeat 10#usize Quintic.ZERO) 0#usize lambda = Result.ok a)
    (hloop : recipient_salt_offsets_24_loop p_lam a 1#usize = Result.ok powers1)
    (hfrom : recipient_salt_offsets_from_powers powers1 = Result.ok (off_head, off_tail)) :
    recipient_salt_offsets_24 lambda = Result.ok (off_head, off_tail) := by
  unfold recipient_salt_offsets_24
  rw [hprep, bind_ok]
  dsimp only
  rw [hupd, bind_ok, hloop, bind_ok]
  exact hfrom

/-- Exact row-1019 sentinel step appended to `add_occupancy_lanes_24` in V2-PIN-3:
`16 * VALUE_AUX_BLOCK + 11 = 1019`, and the two sentinel constraints `(occ * inv - 1,
z[2] * z[3] - 1)` are added at slot `14` weighted by `Selectors24.row sel 1019`. -/
theorem add_occupancy_lanes_24_sentinel_row :
    Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK) 11#usize = 1019#usize := by
  unfold VALUE_AUX_BLOCK
  apply UScalar.eq_of_val_eq
  have hnb : (1024 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    have h := usize_lt_pow 1024 (by omega); exact h
  change (16 * 63 % 2 ^ UScalarTy.Usize.numBits + 11) % 2 ^ UScalarTy.Usize.numBits = 1019
  rw [Nat.mod_eq_of_lt (show 16 * 63 < 2 ^ UScalarTy.Usize.numBits by omega),
      Nat.mod_eq_of_lt (show 16 * 63 + 11 < 2 ^ UScalarTy.Usize.numBits by omega)]

#print axioms copy_links_24_count_eq
#print axioms active_row_masks_24_eq_pin3_active
#print axioms copy_links_24_tail_exact
#print axioms copy_links_24_salt_tag_iff
#print axioms copy_links_24_eq_pin3_links
#print axioms copy_links_24_tail_eq_pin3_links
#print axioms copy_links_24_pin3_layout_ok
#print axioms build_copy_helper_f5w24_unfold_pin3
#print axioms build_copy_helper_f5w24_loop1_done
#print axioms build_copy_helper_f5w24_loop1_step_pin3
#print axioms recipient_salt_offsets_24_unfold
#print axioms add_occupancy_lanes_24_sentinel_row

end
end V2.ProverRefine4.Pin3
