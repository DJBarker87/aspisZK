import ProverAspis.Funs
import ComposeArithmetic23P
import Scan
import PlatformWord

/-!
# Compiled Counterexamples for `gm-r2ljoin` (`R2LJoinNoPoleCounterexample`)

Two compiled, axiom-clean counterexamples documenting why the five parts do not
fit into `AttemptOutcomeTarget` for `rowQuickInput` (`ComposeArithmetic23P.instance23`):

1. **Genuine code-vs-model difference at Stage 6 (`no_pole` vs `helper23`)**:
   - Emitted Rust (`crates/aspis-r1-cost-probe/src/host_semantic.rs:487-572`, under `r1p-check`)
     checks `row_clear` on ALL four slots `(side ∈ {0,1}, slot ∈ {0,1})` of every copy-active
     row, regardless of slot weight (`lean_copy_row_values` initializes unused slots to
     `QM31.ZERO`). Because there are 215 copy-active rows (`430` slots per side) and only
     `POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 = 136` copy links, every real compiled payment has
     unused zero-valued active slots, so at `chi = QM31.ZERO` emitted `host_semantic.no_pole`
     returns `ok (.Ok false)` and `host_semantic.build_with_material.closure_1` returns
     `ok (.Err r1_wire.Error.ActivePole)` (mapped by `semantic_error` to `verifier.Error.Rejected`).
   - Privacy model (`lean/ComposeArithmetic23P.lean:570-580`, `helperClear23` / `helper23`)
     checks ONLY slots with nonzero weight (`producerWeights k ≠ 0` / `consumerWeights k ≠ 0`).
     Whenever no weighted active slot equals `0`, `helper23` at `chi = Semantic.zero` returns
     `.ok ... ≠ .error .activePole`.

2. **Unconstrained `earlyGuard` parameter in `R2LAsm3QuickFinal`**:
   - `arithmetic423 ... egTrue` and `arithmetic423 ... egFalse` disagree at every `alpha`, so
     `AttemptOutcomeTarget` cannot hold universally over arbitrary `eg : List Q4 → Bool`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Join

open Aeneas Aeneas.Std ProverAspis
open PVSim PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic18P PTOP.LinkModel

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited (Array aspis_core.field.QM31 2#usize) :=
  ⟨Array.repeat 2#usize aspis_core.field.QM31.ZERO⟩
abbrev RowSides := Array (Array aspis_core.field.QM31 2#usize) 2#usize
local instance : Inhabited RowSides :=
  ⟨Array.repeat 2#usize (Array.repeat 2#usize aspis_core.field.QM31.ZERO)⟩

/-! ## 1. Primitive Helpers (Zero External Axioms, Zero Library Rows) -/

/-- Standard platform word-width alias (redefined as `I1.PlatformWord64`). -/
abbrev Platform64 : Prop := I1.PlatformWord64

private theorem spec_to_ok {α : Type} {r : Aeneas.Std.Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec r P) : ∃ x, r = Aeneas.Std.Result.ok x ∧ P x := by
  cases r with
  | ret value => exact ⟨value, rfl, (Aeneas.Std.WP.spec_ok value).mp h⟩
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
  | vis effect k => exact (Aeneas.Std.WP.spec_vis effect k |>.mp h).elim

private theorem arr_idx_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < a.val.length) :
    ∃ x, Array.index_usize a i = .ok x ∧ x = a.val[i.val]'hi :=
  spec_to_ok (Array.index_usize_spec a i hi)

private theorem slice_idx_ok {T : Type} (s : Slice T) (i : Usize)
    (hi : i.val < s.val.length) :
    ∃ x, Slice.index_usize s i = .ok x ∧ x = s.val[i.val]'hi :=
  spec_to_ok (Slice.index_usize_spec s i hi)

private theorem usize_wrapping_add_1 (_platform : Platform64) (x : Usize)
    (hx : x.val + 1 < 1000000) :
    (Std.Usize.wrapping_add x 1#usize).val = x.val + 1 :=
  PlatformWord.usize_wrapping_add_one x (by omega)

private theorem u32_wrapping_add_1 (x : U32) (hx : x.val + 1 < 1000000) :
    (Std.U32.wrapping_add x 1#u32).val = x.val + 1 := by
  have h1 : (1#u32).val = 1 := by decide
  have hwrap : (Std.U32.wrapping_add x 1#u32).val =
      (x.val + (1#u32).val) % 2 ^ 32 := by
    simp [Std.U32.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size_def, UScalarTy.numBits]
  rw [hwrap, h1]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_and_15_eq (x : U32) (r : Nat) (hxr : x.val = r) :
    (x &&& 15#u32) = U32.ofNatCore (r % 16) (by change r % 16 < 2 ^ 32; omega) := by
  apply UScalar.eq_of_val_eq
  rw [U32.ofNatCore_val_eq]
  have hval : (x &&& 15#u32).val = x.val &&& (15#u32).val :=
    BitVec.toNat_and x.bv (15#u32).bv
  have h15 : (15#u32).val = 2 ^ 4 - 1 := by decide
  rw [hval, h15, hxr]
  exact Nat.and_two_pow_sub_one_eq_mod r 4

private theorem usize_wrapping_shr_4_val (_platform : Platform64) (x : Usize) :
    (Std.Usize.wrapping_shr x 4#u32).val = x.val / 16 :=
  PlatformWord.usize_wrapping_shr_val x 4#u32 (by decide)

open Aeneas.Std.Result (ok)

private def qm31Beq (a b : aspis_core.field.QM31) : Bool :=
  (a.c0.a == b.c0.a) && (a.c0.b == b.c0.b) && (a.c1.a == b.c1.a) && (a.c1.b == b.c1.b)

private theorem qm31Beq_eq_true_iff (a b : aspis_core.field.QM31) :
    qm31Beq a b = true ↔ a = b := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  unfold qm31Beq
  simp [Bool.and_eq_true]

private theorem qm31_eq_beq (a b : aspis_core.field.QM31) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b = ok (qm31Beq a b) := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  unfold aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq qm31Beq
  simp only [bind_ok]
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;>
    by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;>
    simp [h0, h1, h2, h3]

private theorem qm31_ne_beq (a b : aspis_core.field.QM31) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b =
      ok (!(qm31Beq a b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  change (do let b1 ← aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b; ok (!b1)) = _
  rw [qm31_eq_beq]
  simp [bind_tc_eq, bind_ok]

/-! ## 2. Emitted `row_clear`, `masked_row_clear`, `rows_clear`, `no_pole` Reject Any Matching Slot -/

private theorem row_clear_inner_spec (platform : Platform64)
    (sides : RowSides)
    (chi : aspis_core.field.QM31)
    (side : Usize) (hside : side.val < 2) (cl0 : Bool) :
    ∃ b, host_semantic.row_clear_loop0_loop0 sides chi cl0 side 0#usize = ok b ∧
      (b = true ↔ cl0 = true ∧
        ∀ t : Nat, t < 2 → chi ≠ (sides.val[side.val]!).val[t]!) := by
  have h2 : (2#usize).val = 2 := rfl
  have h0 : (0#usize).val = 0 := rfl
  have hslen : sides.val.length = 2 := by simpa [h2] using sides.property
  have hsp : host_semantic.row_clear_loop0_loop0 sides chi cl0 side 0#usize ⦃ b =>
      b = true ↔ cl0 = true ∧ ∀ t : Nat, t < 2 → chi ≠ (sides.val[side.val]!).val[t]! ⦄ := by
    unfold host_semantic.row_clear_loop0_loop0
    apply loop.spec_decr_nat
      (fun st : Bool × Usize => 2 - st.2.val)
      (fun st => st.2.val ≤ 2 ∧
        (st.1 = true ↔ cl0 = true ∧ ∀ t : Nat, t < st.2.val → chi ≠ (sides.val[side.val]!).val[t]!))
    · rintro ⟨cl, slot⟩ ⟨hslot, hinv⟩
      dsimp only at hslot hinv
      unfold host_semantic.row_clear_loop0_loop0.body
      by_cases hlt : slot < 2#usize
      · have hlt_v : slot.val < 2 := by
          have h1 : slot.val < (2#usize).val := hlt
          omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨a, ha, haval⟩ := arr_idx_ok sides side (by omega)
        have halen : a.val.length = 2 := by simpa [h2] using a.property
        obtain ⟨q, hq, hqval⟩ := arr_idx_ok a slot (by omega)
        have hstep := usize_wrapping_add_1 platform slot (by omega)
        simp only [ha, hq, qm31_ne_beq, lift, bind_ok, Aeneas.Std.WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        have hq_eq : q = (sides.val[side.val]!).val[slot.val]! := by
          rw [hqval, ← getElem!_pos a.val slot.val (by omega), haval,
            getElem!_pos sides.val side.val (by omega)]
        rw [hq_eq]
        constructor
        · intro hboth
          have hcl : cl = true := (Bool.and_eq_true _ _).mp hboth |>.1
          have hne : chi ≠ (sides.val[side.val]!).val[slot.val]! := by
            have hd := (Bool.and_eq_true _ _).mp hboth |>.2
            intro heq
            have hbt := (qm31Beq_eq_true_iff _ _).mpr heq
            rw [hbt] at hd; exact Bool.false_ne_true hd
          refine ⟨(hinv.mp hcl).1, fun t ht => ?_⟩
          by_cases hts : t < slot.val
          · exact (hinv.mp hcl).2 t hts
          · have hteq : t = slot.val := by omega
            subst hteq; exact hne
        · rintro ⟨hcl0, hall⟩
          apply (Bool.and_eq_true _ _).mpr
          refine ⟨hinv.mpr ⟨hcl0, fun t ht => hall t (by omega)⟩, ?_⟩
          cases hbq : qm31Beq chi (sides.val[side.val]!).val[slot.val]! with
          | false => rfl
          | true => exact False.elim (hall slot.val (by omega) ((qm31Beq_eq_true_iff _ _).mp hbq))
      · have hlt' : ¬ (slot.val < (2#usize).val) := hlt
        have hge : slot.val = 2 := by omega
        simp only [hlt, ↓reduceIte, Aeneas.Std.WP.spec_ok]
        rw [hge] at hinv
        exact hinv
    · dsimp only
      refine ⟨by omega, ?_⟩
      simp [h0]
  exact spec_to_ok hsp

/-- Exact characterization of emitted `host_semantic.row_clear`: returns `ok true` iff `chi`
differs from ALL 4 slots `(side < 2, slot < 2)`, weights ignored. -/
theorem row_clear_spec (platform : Platform64)
    (sides : RowSides)
    (chi : aspis_core.field.QM31) :
    ∃ b, host_semantic.row_clear sides chi = ok b ∧
      (b = true ↔ ∀ s < 2, ∀ t < 2, chi ≠ (sides.val[s]!).val[t]!) := by
  have h2 : (2#usize).val = 2 := rfl
  have h0 : (0#usize).val = 0 := rfl
  have hsp : host_semantic.row_clear sides chi ⦃ b =>
      b = true ↔ ∀ s < 2, ∀ t < 2, chi ≠ (sides.val[s]!).val[t]! ⦄ := by
    unfold host_semantic.row_clear host_semantic.row_clear_loop0
    apply loop.spec_decr_nat
      (fun st : Bool × Usize => 2 - st.2.val)
      (fun st => st.2.val ≤ 2 ∧
        (st.1 = true ↔ ∀ s < st.2.val, ∀ t < 2, chi ≠ (sides.val[s]!).val[t]!))
    · rintro ⟨cl, side⟩ ⟨hside, hinv⟩
      dsimp only at hside hinv
      unfold host_semantic.row_clear_loop0.body
      by_cases hlt : side < 2#usize
      · have hlt_v : side.val < 2 := by
          have h1 : side.val < (2#usize).val := hlt
          omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨c1, hc1, hc1_iff⟩ := row_clear_inner_spec platform sides chi side hlt_v cl
        have hstep := usize_wrapping_add_1 platform side (by omega)
        simp only [hc1, lift, bind_ok, Aeneas.Std.WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        constructor
        · intro hc1t s hs t ht
          obtain ⟨hcl, hall⟩ := hc1_iff.mp hc1t
          by_cases hss : s < side.val
          · exact (hinv.mp hcl) s hss t ht
          · have hseq : s = side.val := by omega
            subst hseq; exact hall t ht
        · intro hall
          apply hc1_iff.mpr
          refine ⟨hinv.mpr (fun s hs t ht => hall s (by omega) t ht),
            fun t ht => hall side.val (by omega) t ht⟩
      · have hlt' : ¬ (side.val < (2#usize).val) := hlt
        have hge : side.val = 2 := by omega
        simp only [hlt, ↓reduceIte, Aeneas.Std.WP.spec_ok]
        rw [hge] at hinv
        exact hinv
    · dsimp only
      refine ⟨by omega, ?_⟩
      simp [h0]
  exact spec_to_ok hsp

/-- Emitted `host_semantic.row_clear` returns `ok false` whenever ANY of the 4 slots equals `chi`. -/
theorem row_clear_false_of_slot_eq (platform : Platform64)
    (sides : RowSides)
    (chi : aspis_core.field.QM31)
    (hslot : ∃ s < 2, ∃ t < 2, chi = (sides.val[s]!).val[t]!) :
    host_semantic.row_clear sides chi = ok false := by
  obtain ⟨b, hb, hiff⟩ := row_clear_spec platform sides chi
  cases b with
  | false => exact hb
  | true =>
    exfalso
    obtain ⟨s, hs, t, ht, heq⟩ := hslot
    exact hiff.mp rfl s hs t ht heq

/-- Emitted `host_semantic.rows_clear` returns `ok false` whenever ANY copy-active row `r < 1024`
has ANY slot `(s < 2, t < 2)` equal to `chi` (in particular an unused `QM31.ZERO` slot at
`chi = QM31.ZERO`). -/
theorem rows_clear_false_of_active_slot_eq (platform : Platform64)
    (values : alloc.vec.Vec RowSides)
    (masks : Array U16 64#usize) (chi : aspis_core.field.QM31)
    (hvals : values.val.length = 1024)
    (r : Nat) (hr : r < 1024)
    (hactive : (masks.val[r / 16]! &&&
      (Std.U16.wrapping_shl 1#u16 (U32.ofNatCore (r % 16) (by change r % 16 < 2 ^ 32; omega)))) ≠ 0#u16)
    (hslot : ∃ s < 2, ∃ t < 2, chi = ((values.val[r]!).val[s]!).val[t]!) :
    host_semantic.rows_clear values masks chi = ok false := by
  have h64 : (64#usize).val = 64 := rfl
  have h0u : (0#usize).val = 0 := rfl
  have h032 : (0#u32).val = 0 := by decide
  have hm_len : masks.val.length = 64 := by simpa [h64] using masks.property
  have hsp : host_semantic.rows_clear values masks chi ⦃ b => b = false ⦄ := by
    unfold host_semantic.rows_clear host_semantic.rows_clear_loop
    apply loop.spec_decr_nat
      (fun st : Bool × Usize × U32 => 1024 - st.2.1.val)
      (fun st => st.2.1.val ≤ 1024 ∧ st.2.2.val = st.2.1.val ∧ (r < st.2.1.val → st.1 = false))
    · rintro ⟨cl, row, row32⟩ ⟨hrow_le, h32_eq, hpast⟩
      unfold host_semantic.rows_clear_loop.body
      by_cases hlt : row < alloc.vec.Vec.len values
      · have hlt_v : row.val < 1024 := by
          have : row.val < values.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨a, ha, haval⟩ := slice_idx_ok values.slice row (by change row.val < values.val.length; omega)
        have hva : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice RowSides)
            values row = ok a := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.index, alloc.vec.Vec.deref] using ha
        have hshr_eq := usize_wrapping_shr_4_val platform row
        let idx64 := Std.Usize.wrapping_shr row 4#u32
        have hidx64_lt : idx64.val < 64 := by rw [hshr_eq]; omega
        obtain ⟨m, hm, hmval⟩ := arr_idx_ok masks idx64 (by omega)
        have hmc_tot : ∃ b, host_semantic.masked_row_clear masks a row row32 chi = ok b ∧
            (row.val = r → b = false) := by
          unfold host_semantic.masked_row_clear
          simp only [lift, bind_ok]
          rw [hm]
          simp only [lift, bind_ok]
          split_ifs with hz
          · refine ⟨true, rfl, fun hrr => ?_⟩
            exfalso
            have hm_eq : m = masks.val[r / 16]! := by
              rw [hmval, getElem!_pos masks.val (r / 16) (by omega)]
              congr 1; rw [hshr_eq, hrr]
            dsimp only at h32_eq
            have hand_eq := u32_and_15_eq row32 r (by omega)
            rw [hm_eq, hand_eq] at hz
            exact hactive hz
          · obtain ⟨b, hb, _⟩ := row_clear_spec platform a chi
            refine ⟨b, hb, fun hrr => ?_⟩
            have ha_eq : a = values.val[r]! := by
              rw [haval]
              change values.val[row.val] = values.val[r]!
              rw [getElem!_pos values.val r (by omega)]
              congr 1
            rw [ha_eq] at hb
            have hfalse := row_clear_false_of_slot_eq platform values.val[r]! chi hslot
            rw [hfalse] at hb
            have hspec : ok false ⦃ x => x = false ⦄ := (Aeneas.Std.WP.spec_ok false).mpr rfl
            rw [hb] at hspec
            exact (Aeneas.Std.WP.spec_ok b).mp hspec
        obtain ⟨b, hb, hbf⟩ := hmc_tot
        dsimp only at hrow_le h32_eq hpast
        have hstep := usize_wrapping_add_1 platform row (by omega)
        have hstep32 := u32_wrapping_add_1 row32 (by omega)
        simp only [hva, hb, lift, bind_ok, Aeneas.Std.WP.spec_ok]
        refine ⟨⟨by omega, by omega, fun hrnext => ?_⟩, by omega⟩
        by_cases hlt_r : r < row.val
        · rw [hpast hlt_r]; rfl
        · have hreq : row.val = r := by omega
          rw [hbf hreq, Bool.and_false]
      · dsimp only at hrow_le h32_eq hpast
        have hnotlt : ¬ (row.val < values.val.length) := by simpa [alloc.vec.Vec.len] using hlt
        have hge : row.val = 1024 := by omega
        simp only [hlt, ↓reduceIte, Aeneas.Std.WP.spec_ok]
        exact hpast (by omega)
    · dsimp only
      refine ⟨by omega, by omega, fun h => ?_⟩
      exfalso; omega
  obtain ⟨b, hb, hbf⟩ := spec_to_ok hsp
  rw [hbf] at hb
  exact hb

/-- Under `lean_copy_row_values` returning a 1024-row table with an unused `QM31.ZERO` slot on any
copy-active row (true of EVERY compiled payment, as `136` copy links < `430` active producer slots),
emitted `host_semantic.no_pole` returns `ok (.Ok false)` and `host_semantic.build_with_material`'s
helper closure returns `ok (.Err r1_wire.Error.ActivePole)` at `chi = QM31.ZERO`. -/
theorem build_with_material_closure1_active_pole_at_zero
    {H T1 : Type} (dig : aspis_core.digest.Digest32 H) (comm : host_semantic.Commitments T1)
    (platform : Platform64)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (lambda : aspis_core.field.QM31)
    (values : alloc.vec.Vec RowSides)
    (masks : Array U16 64#usize)
    (hlcv : host_semantic.lean_copy_row_values compiled.trace lambda = ok (.Ok values))
    (hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok masks))
    (hvals : values.val.length = 1024)
    (r : Nat) (hr : r < 1024)
    (hactive : (masks.val[r / 16]! &&&
      (Std.U16.wrapping_shl 1#u16 (U32.ofNatCore (r % 16) (by change r % 16 < 2 ^ 32; omega)))) ≠ 0#u16)
    (hzero_slot : ∃ s < 2, ∃ t < 2, aspis_core.field.QM31.ZERO = ((values.val[r]!).val[s]!).val[t]!) :
    host_semantic.no_pole compiled lambda aspis_core.field.QM31.ZERO = ok (.Ok false) ∧
    (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error.call_once
      dig comm (compiled, pub) (lambda, aspis_core.field.QM31.ZERO) =
        ok (.Err r1_wire.Error.ActivePole)) := by
  have hrc := rows_clear_false_of_active_slot_eq platform values masks aspis_core.field.QM31.ZERO
    hvals r hr hactive hzero_slot
  have hnp : host_semantic.no_pole compiled lambda aspis_core.field.QM31.ZERO = ok (.Ok false) := by
    unfold host_semantic.no_pole
    rw [hlcv]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [hmasks]
    simp only [bind_ok, core.result.Result.map_err]
    rw [hrc]
    simp only [bind_ok]
  refine ⟨hnp, ?_⟩
  unfold host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error.call_once
  simp [hnp, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

/-! ## 3. Direct Disagreement with Privacy Model `ComposeArithmetic23P.helper23` at `chi = 0` -/

/-- **Counterexample Theorem 1 (Genuine Code-vs-Model Difference at Stage 6)**:
At `chi = 0` (`Semantic.zero` / `QM31.ZERO`), whenever no nonzero-weight copy slot on any
copy-active row evaluates to `0` (as verified on the real fixtures in
`crates/aspis-r1-cost-probe/src/prover_retry_tests.rs:219-248`):
- the privacy model's `ComposeArithmetic23P.helper23` returns `.ok ...` (NOT `.error .activePole`),
- while emitted Rust `host_semantic.no_pole` returns `ok (.Ok false)` and
  `host_semantic.build_with_material`'s helper closure returns `ok (.Err r1_wire.Error.ActivePole)`. -/
theorem helper23_disagrees_with_emitted_no_pole_at_zero
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (layout : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g
      (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (rep : _root_.Equiv Semantic.Q F)
    (hrep0 : rep Semantic.zero = 0)
    (pre : PTOP.EarlyRows.Columns F 10)
    (index : Nat) (variant : R0P.Variant)
    (lambda_model : Semantic.Q)
    (hweighted_nonzero : ∀ r : TraceRows, R0P.CopyActiveRow (R0P.rowOf r) →
      let row := PTOP.TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val, by omega⟩ r)
        (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) (rep lambda_model) index variant
      (∀ k, row.producerWeights k ≠ 0 → (0 : F) ≠ row.producerValues k) ∧
      (∀ k, row.consumerWeights k ≠ 0 → (0 : F) ≠ row.consumerValues k))
    {H T1 : Type} (dig : aspis_core.digest.Digest32 H) (comm : host_semantic.Commitments T1)
    (platform : Platform64)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (lambda_rust : aspis_core.field.QM31)
    (values : alloc.vec.Vec RowSides)
    (masks : Array U16 64#usize)
    (hlcv : host_semantic.lean_copy_row_values compiled.trace lambda_rust = ok (.Ok values))
    (hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok masks))
    (hvals : values.val.length = 1024)
    (r : Nat) (hr : r < 1024)
    (hactive : (masks.val[r / 16]! &&&
      (Std.U16.wrapping_shl 1#u16 (U32.ofNatCore (r % 16) (by change r % 16 < 2 ^ 32; omega)))) ≠ 0#u16)
    (hzero_slot : ∃ s < 2, ∃ t < 2, aspis_core.field.QM31.ZERO = ((values.val[r]!).val[s]!).val[t]!) :
    -- Model ACCEPTS (returns .ok, NOT .error .activePole):
    (∃ raw, PTOP.ComposeArithmetic23P.helper23 pivot g layout rep pre index variant
      lambda_model Semantic.zero = .ok raw) ∧
    -- Emitted Rust REJECTS with ActivePole:
    (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error.call_once
      dig comm (compiled, pub) (lambda_rust, aspis_core.field.QM31.ZERO) =
        ok (.Err r1_wire.Error.ActivePole)) := by
  refine ⟨?_, (build_with_material_closure1_active_pole_at_zero dig comm platform compiled pub
    lambda_rust values masks hlcv hmasks hvals r hr hactive hzero_slot).2⟩
  have hclear : PTOP.ComposeArithmetic23P.helperClear23 pre index variant (rep lambda_model)
      (rep Semantic.zero) := by
    rw [hrep0]
    exact hweighted_nonzero
  unfold PTOP.ComposeArithmetic23P.helper23
  split_ifs with h
  · exact ⟨_, rfl⟩
  · exact False.elim (h hclear)

/-! ## 4. Counterexample Theorem 2: Unconstrained `earlyGuard` in `R2LAsm3QuickFinal` -/

/-- **Counterexample Theorem 2 (Too-Broad Statement in `R2LAsm3QuickFinal`)**:
`R2LAsm3QuickFinal.emitted_many_payments_quick_real` quantifies universally over
`(eg : List Q4 → Bool)`. At `eg₁ := fun _ => true` vs `eg₂ := fun _ => false`,
`ComposeArithmetic23P.arithmetic423`'s `extraMaskOk` takes opposite Boolean values on every
`alpha : List Q4`, whereas the emitted prover runs one fixed round-9 predicate
(`check_extra_mask_challenges`, `prover.rs:1429-1436`). -/
theorem earlyGuard_unfixed_disagrees
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F)
    (layout : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g
      (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (words : CanonicalWords18 base)
    (tower : TowerBasis base)
    (rep : _root_.Equiv Semantic.Q F)
    (pre : PTOP.EarlyRows.Columns F 10)
    (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
    (alpha : List Semantic.Q) :
    (PTOP.ComposeArithmetic23P.arithmetic423 pivot g base layout words tower rep pre index variant
      terminal (fun _ => true)).extraMaskOk alpha ≠
    (PTOP.ComposeArithmetic23P.arithmetic423 pivot g base layout words tower rep pre index variant
      terminal (fun _ => false)).extraMaskOk alpha := by
  simp [PTOP.ComposeArithmetic23P.arithmetic423]

#print axioms row_clear_spec
#print axioms row_clear_false_of_slot_eq
#print axioms rows_clear_false_of_active_slot_eq
#print axioms build_with_material_closure1_active_pole_at_zero
#print axioms helper23_disagrees_with_emitted_no_pole_at_zero
#print axioms earlyGuard_unfixed_disagrees

end PTOP.R2L.Join
end
