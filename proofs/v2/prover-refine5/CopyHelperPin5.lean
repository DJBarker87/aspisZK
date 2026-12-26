import Aeneas
import AspisV2Prover.Funs
import Priv3.Pin3.Layout

namespace V2.ProverRefine5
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

/-! ## V2-PIN-5 Option B3 Copy-Helper and Occupancy Refinement (`CopyHelperPin5`)

Directly against the pinned V2-PIN-5 prover translation `AspisV2Prover/Funs.lean`
(`6dd16b61`) and the V2-PIN-5 layout certificate `Priv3.Pin3.Layout` (`V2.ZK3.Pin3.links`,
`V2.ZK3.Concrete.active`, `8,246` free cells, `213` active rows, `138` links, `12` patterns),
this module proves:

1. Exact constants: `COPY_LINKS_24_COUNT = 138`, `COPY_PATTERNS_24_COUNT = 12`,
   `N_GL = 29`, `N_SCRATCH = 74`.
2. Exact equality of all 64 words of `ACTIVE_ROW_MASKS_24` with `V2.ZK3.Concrete.active`.
3. Exact equality of all 138 endpoints in `COPY_LINKS_24` with `V2.ZK3.Pin3.links`,
   composed with `V2.ZK3.Pin3.layout` to establish occupied-column placement and exact active support.
4. Exact unfolding of `build_copy_helper_f5w24` and `build_copy_helper_f5w24_loop1`
   (no `IntoIter`, no closure, no `ArrayIntoIterSpec`, no `recipient_salt_offsets_24`).
5. Exact Option B3 row-1017 occupancy index `16 * VALUE_AUX_BLOCK + 9 = 1017` in
   `add_occupancy_lanes_24` (rows `1018` and `1019` removed).
-/

/-! ### 1. Option B3 constants -/

theorem copy_links_24_count_eq : COPY_LINKS_24_COUNT = 138#usize := by
  unfold COPY_LINKS_24_COUNT; rfl

theorem copy_patterns_24_count_eq : COPY_PATTERNS_24_COUNT = 12#usize := by
  unfold COPY_PATTERNS_24_COUNT; rfl

theorem n_gl_eq : N_GL = 29#usize := by unfold N_GL; rfl
theorem n_scratch_eq : N_SCRATCH = 74#usize := by unfold N_SCRATCH; rfl

private theorem usize_lt_pow (n : ℕ) (h : n ≤ 2048) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (2048 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

/-! ### 2. `ACTIVE_ROW_MASKS_24` and all 138 `COPY_LINKS_24` match `V2.ZK3.Pin3` -/

theorem active_row_masks_24_eq_pin5_active :
    ACTIVE_ROW_MASKS_24.val.map (fun w => w.val) = V2.ZK3.Concrete.active := by
  unfold ACTIVE_ROW_MASKS_24 V2.ZK3.Concrete.active
  decide +kernel

/-- Column `(start, width)` for each pattern index `0..11` in V2-PIN-5 `build_copy_helper_f5w24`. -/
def patRange (p : ℕ) : ℕ × ℕ :=
  match p with
  | 0 => (0, 24)
  | 1 => (0, 10)
  | 2 => (1, 10)
  | 3 => (10, 10)
  | 4 => (10, 4)
  | 5 => (0, 6)
  | 6 => (0, 1)
  | 7 => (1, 1)
  | 8 => (2, 1)
  | 9 => (6, 1)
  | 10 => (10, 1)
  | 11 => (22, 1)
  | _ => (0, 0)

/-- Project a translated `CopyLink24` onto `V2.Sound.IOP.Payment.Edge`. -/
def linkToEdge (l : CopyLink24) : V2.Sound.IOP.Payment.Edge :=
  let (ps, pw) := patRange l.p_pat.val
  let (cs, cw) := patRange l.c_pat.val
  ⟨l.wk.val, l.wl.val,
    ⟨l.p_row.val, l.p_slot.val, ps, pw⟩,
    ⟨l.c_row.val, l.c_slot.val, cs, cw⟩⟩

theorem copy_links_24_length : COPY_LINKS_24.val.length = 138 :=
  COPY_LINKS_24.property

/-- All 138 translated `COPY_LINKS_24` match `V2.ZK3.Pin3.links` identically on every field. -/
theorem copy_links_24_eq_pin5_links :
    COPY_LINKS_24.val.map linkToEdge = V2.ZK3.Pin3.links := by
  unfold COPY_LINKS_24 V2.ZK3.Pin3.links
  rfl

/-- Derived from `copy_links_24_eq_pin5_links` and `V2.ZK3.Pin3.layout`: the translated
table's support matches `ACTIVE_ROW_MASKS_24` (`V2.ZK3.Concrete.active`), and every endpoint
lies in occupied constrained columns under `V2.ZK3.Pin3.occupied`. -/
theorem copy_links_24_pin5_layout_ok :
    V2.ZK3.Pin3.support (COPY_LINKS_24.val.map linkToEdge) =
      V2.ZK3.Pin3.masks (ACTIVE_ROW_MASKS_24.val.map (fun w => w.val)) ∧
    ∀ l ∈ COPY_LINKS_24.val,
      V2.ZK3.Pin3.occupied (linkToEdge l).src = true ∧
      V2.ZK3.Pin3.occupied (linkToEdge l).dst = true := by
  rw [copy_links_24_eq_pin5_links, active_row_masks_24_eq_pin5_active]
  obtain ⟨_, hsup, hocc⟩ := V2.ZK3.Pin3.layout
  exact ⟨hsup, fun l hl => hocc (linkToEdge l) (by
    rw [← copy_links_24_eq_pin5_links]
    exact List.mem_map_of_mem hl)⟩

/-! ### 3. Unfolding V2-PIN-5 `build_copy_helper_f5w24` -/

/-- Exact entry-point unfolding of V2-PIN-5 Option D1/B3 `build_copy_helper_f5w24`:
computes 24 powers of `lambda`, then runs `build_copy_helper_f5w24_loop1` from `idx = 0`
to `138` with no `IntoIter`, no closure, and no `recipient_salt_offsets_24`. -/
theorem build_copy_helper_f5w24_unfold_pin5
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (append_index : U64) (variant : Variant24) (lambda chi : Quintic)
    (powers1 : Array Quintic 24#usize)
    (out : Array Quintic 1024#usize)
    (hpow : build_copy_helper_f5w24_loop0 lambda
      (Array.repeat 24#usize Quintic.ZERO) lambda 0#usize = Result.ok powers1)
    (hloop : build_copy_helper_f5w24_loop1 trace_state append_index variant chi powers1
      (Array.repeat 1024#usize Quintic.ZERO) 0#usize = Result.ok out) :
    build_copy_helper_f5w24 trace_state append_index variant lambda chi = Result.ok out := by
  unfold build_copy_helper_f5w24
  dsimp only
  rw [hpow, bind_ok]
  exact hloop

/-- Exact unfolding of `build_copy_helper_f5w24_loop1` exit at `idx = 138 = COPY_LINKS_24_COUNT`. -/
theorem build_copy_helper_f5w24_loop1_done
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (append_index : U64) (variant : Variant24) (chi : Quintic)
    (powers : Array Quintic 24#usize)
    (helper : Array Quintic 1024#usize) :
    build_copy_helper_f5w24_loop1 trace_state append_index variant chi powers
      helper 138#usize = Result.ok helper := by
  unfold build_copy_helper_f5w24_loop1
  rw [loop]
  dsimp only
  unfold build_copy_helper_f5w24_loop1.body
  rw [copy_links_24_count_eq, ite_eq_right (by decide), bind_ok]

/-- Exact single-step unfolding of `build_copy_helper_f5w24_loop1` at any `idx < 138`. -/
theorem build_copy_helper_f5w24_loop1_step_pin5
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (append_index : U64) (variant : Variant24) (chi : Quintic)
    (powers : Array Quintic 24#usize)
    (helper helper1 : Array Quintic 1024#usize) (idx : Usize)
    (hbody : build_copy_helper_f5w24_loop1.body trace_state append_index variant chi
      powers helper idx =
      Result.ok (ControlFlow.cont (helper1, Usize.wrapping_add idx 1#usize))) :
    build_copy_helper_f5w24_loop1 trace_state append_index variant chi powers
      helper idx =
    build_copy_helper_f5w24_loop1 trace_state append_index variant chi powers
      helper1 (Usize.wrapping_add idx 1#usize) := by
  unfold build_copy_helper_f5w24_loop1
  rw [loop]
  dsimp only
  rw [hbody, bind_ok]

/-- Exact Option B3 row-1017 input-occupancy step in `add_occupancy_lanes_24`:
`16 * VALUE_AUX_BLOCK + 9 = 1017` (rows `1018` and `1019` are removed under Option B3). -/
theorem add_occupancy_lanes_24_input_row :
    Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK) 9#usize = 1017#usize := by
  unfold VALUE_AUX_BLOCK
  apply UScalar.eq_of_val_eq
  have hnb : (1024 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow 1024 (by omega)
  change (16 * 63 % 2 ^ UScalarTy.Usize.numBits + 9) % 2 ^ UScalarTy.Usize.numBits = 1017
  rw [Nat.mod_eq_of_lt (show 16 * 63 < 2 ^ UScalarTy.Usize.numBits by omega),
      Nat.mod_eq_of_lt (show 16 * 63 + 9 < 2 ^ UScalarTy.Usize.numBits by omega)]

#print axioms copy_links_24_count_eq
#print axioms copy_patterns_24_count_eq
#print axioms n_gl_eq
#print axioms n_scratch_eq
#print axioms active_row_masks_24_eq_pin5_active
#print axioms copy_links_24_eq_pin5_links
#print axioms copy_links_24_pin5_layout_ok
#print axioms build_copy_helper_f5w24_unfold_pin5
#print axioms build_copy_helper_f5w24_loop1_done
#print axioms build_copy_helper_f5w24_loop1_step_pin5
#print axioms add_occupancy_lanes_24_input_row

end
end V2.ProverRefine5
