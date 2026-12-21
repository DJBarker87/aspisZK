import rev.RevFormat

/-!
# Reverse refinement: Stage 1a (`read_state_f5_with_slices`)

This module proves the reverse direction for the entire semantic prefix stage
(`read_state_f5_with_slices`), reusing the forward arithmetic and loop-refinement lemmas from
`SemanticRunningRefine.lean`, `TerminalRefine.lean`, `CopyPairRefine.lean`, `TagCalls.lean`,
and `Allocation.lean`:

1. Trace-sound probe evaluation (`probe_ordinary_traceSound`, `probe_fold_traceSound`,
   `probe_affine_traceSound`) generalizing `CoinDeterminism.lean` from `Refine.history H ks` to
   any trace `t` satisfying `TraceSound H t`.
2. Canonical injectivity for `Decic` (`absG_injective`) and `Quintic` equality (`quintic_ne_false`).
3. Total evaluation of `wide_round_f5`, `read_row`, `read_rows`,
   `evaluate_pair_with_selectors_24`, and `terminal_f5w24`.
4. Stage 1a reverse theorem (`read_state_f5_with_slices_rev`).
-/

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open aspis_statement.pool_v1.f5w24_terminal aspis_statement.pool_v1.f5w24_copy
open aspis_statement.pool_v1.f5w24_poseidon
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry

/-! ### 1. Explicit `core.mem.drop` boundary, canonical injectivity, and trace-sound probes -/

/-- Explicit boundary premise for the single opaque `core.mem.drop` call inside
`evaluate_pair_with_selectors_24` (`AspisV2/Funs.lean`, line 37267). -/
def DropScratchRawOk : Prop :=
  ∀ v : alloc.vec.Vec (Array U64 5#usize), core.mem.drop v = Result.ok ()

theorem absG_injective {x y : Decic} (hx : CanonG x) (hy : CanonG y) (heq : absG x = absG y) :
    x = y := by
  have hp : decicPair (fun j : Fin 2 => if j.val = 0 then absF x.lo else absF x.hi) =
      decicPair (fun j : Fin 2 => if j.val = 0 then absF y.lo else absF y.hi) := by
    rw [decicPair_absG, decicPair_absG, heq]
  have hfun := decicPair.injective hp
  have hlo : absF x.lo = absF y.lo := by simpa using congrFun hfun 0
  have hhi : absF x.hi = absF y.hi := by simpa using congrFun hfun 1
  cases x; cases y
  exact congrArg₂ Decic.mk (absF_injective hx.1 hy.1 hlo) (absF_injective hx.2 hy.2 hhi)

theorem quintic_ne_false (x : Quintic) :
    core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic x x =
      Result.ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, quintic_test]

theorem TraceSound.output_eq {H : Bytes → Block} {Q : ℕ} {t : Exchange.Trace}
    (ht : TraceSound H t) (hsz : t.length = Q) (pos : Fin Q) :
    output t pos = value (H (input t pos)) := by
  have hlt : Q - (pos.val + 1) < t.length := by omega
  have he : entry t pos = some t[Q - (pos.val + 1)] := by
    unfold entry
    rw [List.head?_drop, List.getElem?_eq_getElem hlt]
  simp only [output, input, he, Option.getD_some]
  exact ht.getElem hlt

theorem probe_ordinary_traceSound {H : Bytes → Block} {Q : ℕ} {t : Exchange.Trace}
    (ht : TraceSound H t) {x c pub : Bytes} {s : Stops} {z : RO.Digest} {l : List (Fin Q)}
    {log : Run.Recorded t bF l}
    (ord : OrderedStates t Q) (uniq : Uncontested bF t Q)
    (ok : parseProof t (script log) x c s pub = some z)
    {i : Test} (single : Single i) (k : Fin (v2 bF i).count)
    (j : Fin (width i)) (hj : j.val = 0)
    {d : Block} (hab : absorbed t (script log) (ordinaryRow i k.val) = value d) :
    probe bF t (script log i (coord i k.val)).pos i k j =
      some (value (H (suffix d 1))) := by
  obtain ⟨mem, hr, stage, adr, eq⟩ := ordinary_table (e := bF) i single k
  obtain ⟨o, u, hsq⟩ := row_origin ord log ok mem
  obtain ⟨a, b, d', f, g⟩ := hr
  simp only [squeezeRow, a, b, d', f, g, or_self, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, _⟩ := hsq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (guarded gu)
  have hval : v = value (H (suffix d 1)) := by
    have := ht.lookup hv
    rw [hab] at this
    simpa [suffix, octets_value] using this
  have p := OnlineProof.read_at ord uniq (at_first o) (by decide) (tail := []) (by decide)
    (addr_eq bF k j stage (by rw [hj]; exact adr)) hv
  rw [hval] at p
  have shift := congrArg (fun q => (script log q.1 q.2).pos) eq
  dsimp only at shift
  unfold startPos at p
  split_ifs at p shift <;> rw [← shift] <;> exact p

theorem probe_fold_traceSound {H : Bytes → Block} {Q : ℕ} {t : Exchange.Trace}
    (ht : TraceSound H t) {x c pub : Bytes} {s : Stops} {z : RO.Digest} {l : List (Fin Q)}
    {log : Run.Recorded t bF l}
    (ord : OrderedStates t Q) (uniq : Uncontested bF t Q)
    (ok : parseProof t (script log) x c s pub = some z)
    {r : ℕ} (hr : r = 32 ∨ r = 33) {i : Test} (stage : (stageOf r).1 = i)
    (k : Fin (v2 bF i).count) (lt : k.val < 2)
    (j : Fin (width i)) (hj : j.val = 0)
    {d : Block} (hab : absorbed t (script log) r = value d) :
    probe bF t (startPos (script log) r) i k j =
      some (value (H (drawKey d k.val.toUInt8))) := by
  obtain ⟨o, u, hsq⟩ := row_origin ord log ok (r := r) (by rcases hr with rfl | rfl <;> decide)
  simp only [squeezeRow, show r ≠ 34 by omega, show r ≠ 27 by omega, show r ≠ 30 by omega,
    hr, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, _⟩ := hsq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (guarded gu ⟨k.val, lt⟩)
  have hval : v = value (H (drawKey d k.val.toUInt8)) := by
    have := ht.lookup hv
    rw [hab] at this
    simpa [drawKey, octets_value] using this
  have adr : position r [1, k.val.toUInt8] 0 = some (k.val, j.val) := by
    simp only [position, hr, ↓reduceIte, UInt8.toNat_ofNat_of_lt' (show k.val < 256 by omega), hj]
  have p := OnlineProof.read_at ord uniq (at_first o) (by decide) (tail := [k.val.toUInt8]) (by simp)
    (addr_eq bF k j stage adr) hv
  rw [hval] at p
  exact p

theorem probe_affine_traceSound {H : Bytes → Block} {Q : ℕ} {t : Exchange.Trace}
    (ht : TraceSound H t) {x c pub : Bytes} {s : Stops} {z : RO.Digest} {l : List (Fin Q)}
    {log : Run.Recorded t bF l}
    (ord : OrderedStates t Q) (uniq : Uncontested bF t Q)
    (ok : parseProof t (script log) x c s pub = some z)
    (k : Fin 58) {d : Block} (hab : absorbed t (script log) 30 = value d) :
    probe bF t (script log .affineBatch 0).pos .affineBatch k (0 : Fin 1) =
      some (value (H (affineKey d (k.val / 2 + 1) (k.val % 2).toUInt8))) := by
  obtain ⟨o, u, hsq⟩ := row_origin ord log ok (r := 30) (by decide)
  simp only [squeezeRow, show ¬(30 : ℕ) = 34 by decide, show ¬(30 : ℕ) = 27 by decide, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, _⟩ := hsq
  let i : Fin 29 := ⟨k.val / 2, by omega⟩
  let j : Fin 2 := ⟨k.val % 2, by omega⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (guarded gu i j)
  have hval : v = value (H (affineKey d (k.val / 2 + 1) (k.val % 2).toUInt8)) := by
    have := ht.lookup hv
    rw [hab] at this
    simpa [affineKey, octets_value] using this
  have adr : position 30 [1, (i.val + 1).toUInt8, j.val.toUInt8] 0 = some (k.val, 0) := by
    simp only [position, show ¬(30 : ℕ) = 27 by decide, ↓reduceIte,
      UInt8.toNat_ofNat_of_lt' (show i.val + 1 < 256 by omega),
      UInt8.toNat_ofNat_of_lt' (show j.val < 256 by omega)]
    rw [ite_eq_left ⟨trivial, by omega, j.isLt⟩]
    unfold i j
    simp only [Nat.add_sub_cancel]
    rw [show 2 * (k.val / 2) + k.val % 2 = k.val by omega]
  have p := OnlineProof.read_at ord uniq (at_first o) (by decide)
    (tail := [(i.val + 1).toUInt8, j.val.toUInt8]) (by simp)
    (addr_eq bF (i := .affineBatch) k (0 : Fin 1) rfl adr) hv
  rw [hval] at p
  exact p

/-! ### 2. Total `wide_round_f5`, `tagHash`, `read_row`, and `read_rows` -/

theorem wide_round_f5_total (b : Slice U8) (len : b.val.length = 540)
    (hok_words : wordsOK (bytes b.val) 540)
    (running alpha : Quintic) (cr : CanonF running) (ca : CanonF alpha) :
    ∃ out, wide_round_f5 b running alpha = Result.ok (.Ok out) ∧
      CanonF out ∧
      absF out = (IOP.Sequential.restore (sem (bytes b.val)) (absF running)).val.eval (absF alpha) := by
  have hok : ∀ k < 27, groupOK b k := (groups_ok b 27 len).mp hok_words
  obtain ⟨c0, ec0, hc0ok, vc0⟩ := field_read b 0#usize (by simp; omega)
  have cc0 : CanonF c0 := hc0ok.mpr (hok 0 (by decide))
  let a0 := Aeneas.Std.Array.set (Array.repeat 27#usize Quintic.ZERO) 0#usize c0
  have hupd0 : Array.update (Array.repeat 27#usize Quintic.ZERO) 0#usize c0 = Result.ok a0 := by
    simp [Array.update, a0, Aeneas.Std.Array.set]
  have h64 : UScalar.size .U64 = 18446744073709551616 := by rw [UScalar.size_def]; rfl
  have htwice : ∀ r < 5, (twice (limb c0 r)).val = 2 * (limb (wideCoeff a0 0) r).val := by
    intro r hr
    have hcr : (limb c0 r).val < p := by rcases cc0 with ⟨l0, l1, l2, l3, l4⟩; interval_cases r <;> assumption
    have ha0 : wideCoeff a0 0 = c0 := by simp [wideCoeff, a0, Aeneas.Std.Array.set]
    rw [ha0, twice, U64.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, U32.cast_U64_val_eq, h64]
    have hp : p = 2147483647 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨coeffs1, bad1, s01, s11, s21, s31, s41, eloop0, hbad1, hvals, _, _, _, _, _⟩ :=
    wide_round_loop0_values b len hok 26 1#usize a0 (flagF c0)
      (twice (limb c0 0)) (twice (limb c0 1)) (twice (limb c0 2)) (twice (limb c0 3)) (twice (limb c0 4))
      (by decide) rfl (by rw [clear_five]; exact cc0)
      (fun k hk => by
        have hk0 : k = 0 := by change k < 1 at hk; omega
        subst hk0; simpa [wideCoeff, a0, Aeneas.Std.Array.set] using And.intro cc0 vc0)
      (by simpa using htwice 0 (by decide)) (by simpa using htwice 1 (by decide))
      (by simpa using htwice 2 (by decide)) (by simpa using htwice 3 (by decide))
      (by simpa using htwice 4 (by decide))
  obtain ⟨r0, er0, cr0, _⟩ := reduce_twice s01
  obtain ⟨r1, er1, cr1, _⟩ := reduce_twice s11
  obtain ⟨r2, er2, cr2, _⟩ := reduce_twice s21
  obtain ⟨r3, er3, cr3, _⟩ := reduce_twice s31
  obtain ⟨r4, er4, cr4, _⟩ := reduce_twice s41
  let sums : Quintic := Array.make 5#usize [r0, r1, r2, r3, r4]
  have csums : CanonF sums := ⟨cr0, cr1, cr2, cr3, cr4⟩
  obtain ⟨c1, ec1, cc1, _⟩ := wide_round_loop1_refines running sums cr csums 5 0#usize
    (Array.repeat 5#usize 0#u32) rfl (fun j hj => by simp at hj)
  obtain ⟨p_alpha, ep_alpha, _, hbuilt⟩ := build_multiplier alpha ca
  have hc26_idx : Array.index_usize coeffs1 26#usize = Result.ok (wideCoeff coeffs1 26) :=
    read_coeff coeffs1 26#usize (by decide)
  obtain ⟨acc1, eacc1, cacc1, _⟩ := horner_wide coeffs1 p_alpha (wideCoeff coeffs1 26) 26#usize
    (fun k _ hk => (hvals k hk).1) hbuilt (hvals 26 (by decide)).1 (by decide) (by decide)
  obtain ⟨acc2, eacc2, cacc2, _⟩ := prepared_mul_add p_alpha acc1 c1 hbuilt cacc1 cc1
  obtain ⟨acc3, eacc3, _, _⟩ := prepared_mul_add p_alpha acc2 c0 hbuilt cacc2 cc0
  have hlen_u : Slice.len b = 540#usize := UScalar.val_eq_imp _ _ len
  have hmask0 : (bad1 &&& 2147483648#u32) = 0#u32 := by rw [clear_mask]; exact hbad1
  have hrun_eq : wide_round_f5 b running alpha = Result.ok (.Ok acc3) := by
    unfold twice flagF flag at eloop0
    simp only [wide_round_f5, f5w24_format.F_BYTES, bind_lift,
      wrapping_product 27#usize 20#usize 540#usize rfl, hlen_u, bne_iff_ne, ne_eq,
      not_true_eq_false, ↓reduceIte, ec0, hupd0, idx0, idx1, idx2, idx3, idx4, bind_ok, eloop0]
    trans (if ¬bad1 &&& 2147483648#u32 = 0#u32 then Result.ok (core.result.Result.Err verifier.Error.Semantic)
      else do
        let i26 ← red_u64 s01
        let i27 ← red_u64 s11
        let i28 ← red_u64 s21
        let i29 ← red_u64 s31
        let i30 ← red_u64 s41
        let c1_limbs1 ←
          wide_round_f5_loop1 running (Array.make 5#usize [i26, i27, i28, i29, i30])
            (Array.repeat 5#usize 0#u32) 0#usize
        let p_alpha ← Prepared.new alpha
        let acc ← coeffs1.index_usize 26#usize
        let acc1 ← wide_round_f5_loop2 coeffs1 p_alpha acc 26#usize
        let acc2 ← p_alpha.mul_add acc1 c1_limbs1
        let acc3 ← p_alpha.mul_add acc2 c0
        Result.ok (core.result.Result.Ok acc3))
    · rfl
    · rw [ite_eq_right (not_not.mpr hmask0)]
      dsimp only [sums] at ec1
      simp only [er0, er1, er2, er3, er4, ec1, ep_alpha, hc26_idx, eacc1, eacc2, eacc3, bind_ok]
  obtain ⟨cout, vout⟩ := wide_round_f5_refines b len running alpha acc3 cr ca hrun_eq
  exact ⟨acc3, hrun_eq, cout, vout⟩

set_option maxHeartbeats 650000 in
theorem tag_erase {α : Type} (H : Bytes → Block) (h : SHA H) (r : U8) (state : Block)
    (v : Slice U8) (s : SolanaDigest) (size : Usize) (len : v.val.length = 5 + size.val)
    (finish : Block → Quintic → Plan α) :
    let d := H (taggedKey r state v)
    ∃ t, CanonF t ∧ absF t = RO.reduce sampleBasis (value (H (suffix d 1))) ∧
      (tagHash r size v state s finish).erase = (finish (H (suffix d 2)) t).erase := by
  intro d
  obtain ⟨a, back, ea, ca, ra⟩ := prefix_copy (Array.repeat 39#usize 0#u8) (by simp) state
  let x := back (Array.to_slice state)
  obtain ⟨y, ey, ry⟩ := set_byte x 32#usize 0#u8 (by simp)
  obtain ⟨_, set, es, rs⟩ := header_slot y
  let z := set (U8.wrapping_add 160#u8 r)
  have hz : bytes (z.val.take 34) = octets (value state) ++ [0, (160 + r.val).toUInt8] := by
    have hd : state.val.length = 32 := state.property
    unfold z
    rw [rs, ry, show x.val = state.val ++ List.replicate 7 0#u8 by
      unfold x; rw [ra, Array.repeat_val, List.drop_replicate]; rfl,
      UScalar.ofNatCore_val_eq, List.set_append_right _ _ hd.le,
      List.set_append_right _ _ (by omega), List.take_append,
      List.take_of_length_le (by omega), hd, octets_value]
    have e : byte 0#u8 = 0 := rfl
    simp [bytes, row_byte, e]
  obtain ⟨b, bb, res, tr, out, un, eb, et, eu, rb⟩ := borrow_digest (Array.repeat 33#usize 0#u8)
  obtain ⟨y1, z1, ey1, ez1, hy1, hz1⟩ := write_suffixes (bb (tr (un d))) d
    (by rw [rb, Array.repeat_val, List.drop_replicate]; rfl)
  obtain ⟨t, run, can, eq⟩ := ordinary_reduce (H (suffix d 1))
  have key : bytes (z.val.take 34) ++ bytes v.val = taggedKey r state v := by
    rw [hz, taggedKey, rowFrame, List.append_assoc]
  have hcall (parts : Slice (Slice U8)) (o : Block) :
      (askInto s parts o).erase = Result.ok (H (keyBytes parts)) := by
    rw [erase_into]; exact digest_into h s parts o
  refine ⟨t, can, eq, ?_⟩
  unfold x at ey
  unfold d at *
  by_cases zero : size = 0#usize
  · obtain ⟨c, bc, ec, cc, rc⟩ := tag_copy z v (by rw [len, zero]; rfl)
    have first : bytes (bc v).val = taggedKey r state v := by
      rw [rc, bytes, List.map_append]; exact key
    unfold z at ec
    simp only [tagHash, ea, ca, ey, es, eb, et, eu, zero, ↓reduceIte, ec, cc, Aeneas.Std.lift,
      erase_seq, erase_local, bind_ok, hcall, key_one, Array.val_to_slice, first, ey1, hy1, run,
      ez1, hz1]
  · obtain ⟨c, ec, rc⟩ := tag_take z
    have first : bytes c.val ++ bytes v.val = taggedKey r state v := by rw [rc, key]
    unfold z at ec
    simp only [tagHash, ea, ca, ey, es, eb, et, eu, zero, ↓reduceIte, ec, Aeneas.Std.lift,
      erase_seq, erase_local, bind_ok, hcall, key_two, key_one, Array.val_to_slice, first, ey1, hy1,
      run, ez1, hz1]

private theorem erase_bind_lift {α β : Type} (a : α) (k : α → Plan β) :
    ((monadLift (Aeneas.Std.lift a) : Plan α) >>= k).erase = (k a).erase := by
  rw [erase_seq, erase_local, bind_lift]

private theorem erase_bind_ok_step {α β : Type} (mx : Result α) (a : α) (k : α → Plan β)
    (hm : mx = Result.ok a) :
    ((monadLift mx : Plan α) >>= k).erase = (k a).erase := by
  rw [erase_seq, erase_local, hm, bind_ok]

theorem row_erase (r : U8) (hr : r.val < 27) (b : Slice U8) (i : Usize) (s : SolanaDigest)
    (state : Block) (old : Quintic) (v data : Slice U8)
    (get : fetchRow b i (rowEnd r i) = Result.ok (some v))
    (parse : parse_record_f5 r v = Result.ok (.Ok data)) :
    (Observed.read_row r b i s state old).erase =
      (tagHash r (tagged r).2 v state s (rowTail r (rowEnd r i) data old)).erase := by
  unfold fetchRow rowEnd at *
  have form : row_shape_f5 r = Result.ok (some ((tagged r).1, (tagged r).2)) :=
    emitted_shape r hr.le
  unfold Observed.read_row
  split
  · rw [erase_bind_ok_step _ _ _ form]
    rw [erase_bind_lift, erase_bind_lift]
    rw [erase_bind_ok_step _ _ _ get]
    rw [erase_bind_ok_step _ _ _ parse]
    rw [erase_bind_ok_step (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok data))
      (core.ops.control_flow.ControlFlow.Continue data) _ rfl]
    rfl
  · rename_i late
    rw [erase_bind_ok_step _ (tagged r).2 _ (by rw [late_size r hr late]; rfl)]
    rw [erase_bind_lift, erase_bind_lift]
    rw [erase_bind_ok_step _ _ _ get]
    rw [erase_bind_ok_step _ _ _ parse]
    rw [erase_bind_ok_step (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok data))
      (core.ops.control_flow.ControlFlow.Continue data) _ rfl]
    rfl

/-- Total reverse evaluation of `read_row` for `r < 27` given valid record framing and canonical
words on rows `16..26`. -/
theorem read_row_total (H : Bytes → Block) (h : SHA H) (x claims : Bytes)
    (r : U8) (hr : r.val < 27) (b : Slice U8) (i : Usize) (s : SolanaDigest)
    (state : Block) (old : Quintic)
    (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    (hi : 16 + i.val = recordOffset r.val)
    (hvalid : validRecord r (rowRecord x r))
    (hwords16 : r.val = 16 → wordsOK ((rowRecord x r).drop 5) 20)
    (hwords17 : 17 ≤ r.val → wordsOK ((rowRecord x r).drop 5) 540 ∧ CanonF old) :
    let d := H (rowKey state x r)
    ∃ j sample sum,
      f5w24_verify.read_row sha r b i s state old = Result.ok (.Ok (j, H (suffix d 2), sample, sum)) ∧
      16 + j.val = recordOffset (r.val + 1) ∧
      CanonF sample ∧ absF sample = RO.reduce sampleBasis (value (H (suffix d 1))) ∧
      (r.val < 16 → sum = old) ∧
      (r.val = 16 → CanonF sum ∧ absF sum = readF (Sequential.pieces x claims 16 20) 0) ∧
      (17 ≤ r.val → CanonF sum ∧
        absF sum = (IOP.Sequential.restore (sem (Sequential.pieces x claims r.val 540)) (absF old)).val.eval (absF sample)) := by
  intro d
  obtain ⟨v, get, hv⟩ := fetch_record x r hr.le b len wire i hi
  have parse := parse_tagged r hr.le v
  rw [hv] at parse
  rw [ite_eq_left hvalid] at parse
  obtain ⟨data, hparse, hdrop⟩ := parse
  have hsize : v.val.length = 5 + (tagged r).2.val := by
    have := hvalid.1
    rw [← hv, bytes_length] at this
    exact this
  have hkey : taggedKey r state v = rowKey state x r := by rw [taggedKey, hv, rowKey]
  have hdata_bytes : bytes data.val = (rowRecord x r).drop 5 := by
    rw [hdrop, bytes, List.map_drop, ← bytes, hv]
  obtain ⟨t, ct, vt, her⟩ := tag_erase H h r state v s (tagged r).2 hsize (rowTail r (rowEnd r i) data old)
  rw [hkey] at vt her
  have hrow_eq : f5w24_verify.read_row sha r b i s state old =
      (rowTail r (rowEnd r i) data old (H (suffix d 2)) t).erase := by
    rw [← Observed.back_read_row, row_erase r hr b i s state old v data get hparse, her]
  have hj : 16 + (rowEnd r i).val = recordOffset (r.val + 1) := by
    rw [cursor_end r hr.le i hi, (offset_step r hr.le).2 hr]; omega
  by_cases h16 : r.val < 16
  · have hr16 : r < 16#u8 := h16
    refine ⟨rowEnd r i, t, old, ?_, hj, ct, vt, fun _ => rfl, fun h => by omega, fun h => by omega⟩
    rw [hrow_eq]
    unfold rowTail
    rw [ite_eq_left hr16, erase_pure]
  · by_cases heq16 : r.val = 16
    · have hr16 : r = 16#u8 := UScalar.eq_of_val_eq heq16
      have hnotlt : ¬ r < 16#u8 := h16
      obtain ⟨res, ef, hmap, hcan⟩ := f_decode data
      have hw20 : wordsOK (bytes data.val) 20 := by rw [hdata_bytes]; exact hwords16 heq16
      rw [ite_eq_left hw20] at hmap
      cases res with
      | none => simp at hmap
      | some u =>
        simp only [Option.map_some, Option.some.injEq] at hmap
        have cu : CanonF u := hcan u rfl
        have hpiece16 : bytes data.val = Sequential.pieces x claims 16 20 := by
          rw [hdata_bytes, hr16]
          unfold rowRecord Sequential.pieces
          rw [ite_eq_left (by decide : (16 : ℕ) ≤ 27)]
          have ht20 : (tagged 16#u8).2.val = 20 := rfl
          change (slice x (recordOffset 16) (5 + (tagged 16#u8).2.val)).drop 5 = slice x (recordOffset 16 + 5) 20
          rw [ht20, slice_drop_eq x (recordOffset 16) (5 + 20) 5]
        refine ⟨rowEnd r i, t, u, ?_, hj, ct, vt, fun h => by omega, fun _ => ⟨cu, hpiece16 ▸ hmap⟩, fun h => by omega⟩
        rw [hrow_eq]
        unfold rowTail
        rw [ite_eq_right hnotlt, ite_eq_left hr16, erase_seq, erase_local, ef, bind_ok, erase_pure]
    · have hge17 : 17 ≤ r.val := by omega
      have hnotlt : ¬ r < 16#u8 := h16
      have hnot16 : r ≠ 16#u8 := fun e => heq16 (congrArg UScalar.val e)
      obtain ⟨hw540, cold⟩ := hwords17 hge17
      have hdata_len : data.val.length = 540 := by
        have := hw540.1
        rw [← hdata_bytes, bytes_length] at this
        exact this
      have hw540' : wordsOK (bytes data.val) 540 := by rw [hdata_bytes]; exact hw540
      obtain ⟨u, ewide, cu, vu⟩ := wide_round_f5_total data hdata_len hw540' old t cold ct
      have hpiece : bytes data.val = Sequential.pieces x claims r.val 540 := by
        rw [hdata_bytes]
        unfold rowRecord Sequential.pieces
        rw [ite_eq_left (by omega : r.val ≤ 27)]
        have ht540 : (tagged r).2.val = 540 := by
          unfold tagged
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          rfl
        rw [ht540, slice_drop_eq x (recordOffset r.val) (5 + 540) 5]
      refine ⟨rowEnd r i, t, u, ?_, hj, ct, vt, fun h => by omega, fun h => by omega, fun _ => ⟨cu, hpiece ▸ vu⟩⟩
      rw [hrow_eq]
      unfold rowTail
      rw [ite_eq_right hnotlt, ite_eq_right hnot16, erase_seq, erase_local, ewide, bind_ok,
        erase_seq, erase_local, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, erase_pure]

/-! ### 3. Total `evaluate_pair_with_selectors_24` and `terminal_f5w24` -/

private theorem from_elem_ok_rev {T : Type} (cloneInst : core.clone.Clone T) (x : T) (n : Usize)
    (hcl : cloneInst.clone x = Result.ok x) :
    ∃ v, alloc.vec.from_elem cloneInst x n = Result.ok v ∧
      v.val = List.replicate n.val x ∧ v.val.length = n.val := by
  have hspec := alloc.vec.from_elem_spec cloneInst x n hcl
  rcases outcome (alloc.vec.from_elem cloneInst x n) with hdiv | ⟨e, hfail⟩ | ⟨v, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
    exact ⟨v, hok, hspec.1, by rw [hspec.1, List.length_replicate]⟩

private theorem clone_array5_u64_ok_rev (a : Array U64 5#usize) :
    (core.clone.CloneArray 5#usize core.clone.CloneU64).clone a = Result.ok a := by
  have hspec := core.array.CloneArray.clone_spec core.clone.CloneU64 a
    (fun x => by simp [core.clone.impls.CloneU64.clone])
  rcases outcome (core.array.CloneArray.clone core.clone.CloneU64 a) with hdiv | ⟨e, hfail⟩ | ⟨a', hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec; exact hspec ▸ hok

private theorem array_idx_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x, Array.index_usize a i = Result.ok x ∧ a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], array_index_of_getElem? a i (List.getElem?_eq_getElem hlt), List.getElem?_eq_getElem hlt⟩

private theorem array_idx_mut_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x back, Array.index_mut_usize a i = Result.ok (x, back) := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], a.set i, by simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hlt]⟩

private theorem vec_idx_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x := by
  simp only [alloc.vec.Vec.index, Slice.index_usize]
  change (match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) = _
  rw [h]

private theorem vec_idx_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x :=
  ⟨v.val[i.val], vec_idx_eq v i (List.getElem?_eq_getElem hi)⟩

private theorem vec_idx_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    ∃ x back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (x, back) ∧
      ∀ y, (back y).val.length = v.val.length := by
  refine ⟨v.val[i.val], v.set i, ?_, fun y => by simp [alloc.vec.Vec.set]⟩
  simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize,
    List.getElem?_eq_getElem hi]

private theorem fold_m31_total (x : U64) : ∃ y, fold_m31 x = Result.ok y := by
  simp only [fold_m31, bind_lift]; exact ⟨_, rfl⟩

private theorem red1_total (x : U64) : ∃ y, red1 x = Result.ok y := by
  unfold red1; obtain ⟨v, hv⟩ := fold_m31_total x; rw [hv, bind_ok]
  split_ifs <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

private theorem red_u64_total (x : U64) : ∃ y, red_u64 x = Result.ok y := by
  unfold red_u64
  obtain ⟨v0, hv0⟩ := fold_m31_total x; rw [hv0, bind_ok]
  obtain ⟨v1, hv1⟩ := fold_m31_total v0; rw [hv1, bind_ok]
  split_ifs <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

private theorem mul_raw_total (x y : Quintic) : ∃ r, Quintic.mul_raw x y = Result.ok r := by
  unfold Quintic.mul_raw
  obtain ⟨x0, hx0, _⟩ := array_idx_ok x 0#usize (by decide)
  obtain ⟨x1, hx1, _⟩ := array_idx_ok x 1#usize (by decide)
  obtain ⟨x2, hx2, _⟩ := array_idx_ok x 2#usize (by decide)
  obtain ⟨x3, hx3, _⟩ := array_idx_ok x 3#usize (by decide)
  obtain ⟨x4, hx4, _⟩ := array_idx_ok x 4#usize (by decide)
  obtain ⟨y0, hy0, _⟩ := array_idx_ok y 0#usize (by decide)
  obtain ⟨y1, hy1, _⟩ := array_idx_ok y 1#usize (by decide)
  obtain ⟨y2, hy2, _⟩ := array_idx_ok y 2#usize (by decide)
  obtain ⟨y3, hy3, _⟩ := array_idx_ok y 3#usize (by decide)
  obtain ⟨y4, hy4, _⟩ := array_idx_ok y 4#usize (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4, fold_m31, bind_lift, bind_ok]
  exact ⟨_, rfl⟩

private theorem dense_push_total (d : DenseDot) (x y : Quintic) :
    ∃ d', DenseDot.push d x y = Result.ok d' := by
  unfold DenseDot.push
  obtain ⟨r, hr⟩ := mul_raw_total x y
  obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide)
  obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide)
  obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide)
  obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide)
  obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide)
  obtain ⟨s0, hs0, _⟩ := array_idx_ok d.sums 0#usize (by decide)
  have hu0 := array_update_eq d.sums 0#usize (U64.wrapping_add s0 r0) (by decide)
  set a0 := Aeneas.Std.Array.set d.sums 0#usize (U64.wrapping_add s0 r0)
  obtain ⟨s1, hs1, _⟩ := array_idx_ok a0 1#usize (by decide)
  have hu1 := array_update_eq a0 1#usize (U64.wrapping_add s1 r1) (by decide)
  set a1 := Aeneas.Std.Array.set a0 1#usize (U64.wrapping_add s1 r1)
  obtain ⟨s2, hs2, _⟩ := array_idx_ok a1 2#usize (by decide)
  have hu2 := array_update_eq a1 2#usize (U64.wrapping_add s2 r2) (by decide)
  set a2 := Aeneas.Std.Array.set a1 2#usize (U64.wrapping_add s2 r2)
  obtain ⟨s3, hs3, _⟩ := array_idx_ok a2 3#usize (by decide)
  have hu3 := array_update_eq a2 3#usize (U64.wrapping_add s3 r3) (by decide)
  set a3 := Aeneas.Std.Array.set a2 3#usize (U64.wrapping_add s3 r3)
  obtain ⟨s4, hs4, _⟩ := array_idx_ok a3 4#usize (by decide)
  have hu4 := array_update_eq a3 4#usize (U64.wrapping_add s4 r4) (by decide)
  simp only [hr, hr0, hr1, hr2, hr3, hr4, hs0, hu0, hs1, hu1, hs2, hu2, hs3, hu3, hs4, hu4,
    bind_lift, bind_ok]
  exact ⟨_, rfl⟩

private theorem dense_finish_total (d : DenseDot) : ∃ q, DenseDot.finish d = Result.ok q := by
  unfold DenseDot.finish
  obtain ⟨s0, hs0, _⟩ := array_idx_ok d.sums 0#usize (by decide)
  obtain ⟨s1, hs1, _⟩ := array_idx_ok d.sums 1#usize (by decide)
  obtain ⟨s2, hs2, _⟩ := array_idx_ok d.sums 2#usize (by decide)
  obtain ⟨s3, hs3, _⟩ := array_idx_ok d.sums 3#usize (by decide)
  obtain ⟨s4, hs4, _⟩ := array_idx_ok d.sums 4#usize (by decide)
  obtain ⟨r0, hr0⟩ := red_u64_total s0
  obtain ⟨r1, hr1⟩ := red_u64_total s1
  obtain ⟨r2, hr2⟩ := red_u64_total s2
  obtain ⟨r3, hr3⟩ := red_u64_total s3
  obtain ⟨r4, hr4⟩ := red_u64_total s4
  simp only [hs0, hs1, hs2, hs3, hs4, hr0, hr1, hr2, hr3, hr4, bind_ok]
  exact ⟨_, rfl⟩

private theorem quintic_add_loop_total (x y : Quintic) :
    ∀ (rem : ℕ) (i : Usize) (out : Array U32 5#usize), i.val + rem = 5 →
      ∃ z, Quintic.add_loop x y out i = Result.ok z := by
  intro rem
  induction rem with
  | zero =>
    intro i out hsum
    have hstop : ¬ i < 5#usize := show ¬ i.val < 5 by omega
    refine ⟨out, ?_⟩
    unfold Quintic.add_loop; rw [loop]
    simp only [Quintic.add_loop.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro i out hsum
    have hilt : i.val < 5 := by omega
    have hcond : i < 5#usize := hilt
    obtain ⟨x_i, hx_i, _⟩ := array_idx_ok x i hilt
    obtain ⟨y_i, hy_i, _⟩ := array_idx_ok y i hilt
    set s := U32.wrapping_add x_i y_i
    set s1 := if s ≥ P_U32 then U32.wrapping_sub s P_U32 else s
    have hu := array_update_eq out i s1 hilt
    have hS : 6 < UScalar.size .Usize := UScalar.hSize 6#usize
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbody : Quintic.add_loop.body x y out i =
        Result.ok (.cont (x, y, Aeneas.Std.Array.set out i s1, Usize.wrapping_add i 1#usize)) := by
      unfold Quintic.add_loop.body
      simp only [hcond, ↓reduceIte, hx_i, hy_i, bind_lift, bind_ok]
      by_cases hc : x_i.wrapping_add y_i ≥ P_U32
      · simp only [s1, s, hc, ↓reduceIte, bind_ok] at hu ⊢; rw [hu, bind_ok]
      · simp only [s1, s, hc, ↓reduceIte, bind_ok] at hu ⊢; rw [hu, bind_ok]
    obtain ⟨z, hz⟩ := ih (Usize.wrapping_add i 1#usize) (Aeneas.Std.Array.set out i s1) (by omega)
    refine ⟨z, ?_⟩
    unfold Quintic.add_loop; rw [loop]; simp only [hbody, bind_ok]; exact hz

private theorem quintic_add_total (x y : Quintic) : ∃ z, Quintic.add x y = Result.ok z := by
  obtain ⟨z, hz⟩ := quintic_add_loop_total x y 5 0#usize (Array.repeat 5#usize 0#u32) (by decide)
  exact ⟨z, by simp only [Quintic.add, hz, bind_ok]⟩

private theorem quintic_sub_loop_total (x y : Quintic) :
    ∀ (rem : ℕ) (i : Usize) (out : Array U32 5#usize), i.val + rem = 5 →
      ∃ z, Quintic.sub_loop x y out i = Result.ok z := by
  intro rem
  induction rem with
  | zero =>
    intro i out hsum
    have hstop : ¬ i < 5#usize := show ¬ i.val < 5 by omega
    refine ⟨out, ?_⟩
    unfold Quintic.sub_loop; rw [loop]
    simp only [Quintic.sub_loop.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro i out hsum
    have hilt : i.val < 5 := by omega
    have hcond : i < 5#usize := hilt
    obtain ⟨x_i, hx_i, _⟩ := array_idx_ok x i hilt
    obtain ⟨y_i, hy_i, _⟩ := array_idx_ok y i hilt
    set s1 := if x_i ≥ y_i then U32.wrapping_sub x_i y_i else U32.wrapping_add x_i (U32.wrapping_sub P_U32 y_i)
    have hu := array_update_eq out i s1 hilt
    have hS : 6 < UScalar.size .Usize := UScalar.hSize 6#usize
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbody : Quintic.sub_loop.body x y out i =
        Result.ok (.cont (x, y, Aeneas.Std.Array.set out i s1, Usize.wrapping_add i 1#usize)) := by
      unfold Quintic.sub_loop.body
      simp only [hcond, ↓reduceIte, hx_i, hy_i, bind_lift, bind_ok]
      by_cases hc : x_i ≥ y_i
      · simp only [s1, hc, ↓reduceIte, bind_ok] at hu ⊢; rw [hu, bind_ok]
      · simp only [s1, hc, ↓reduceIte, bind_ok] at hu ⊢; rw [hu, bind_ok]
    obtain ⟨z, hz⟩ := ih (Usize.wrapping_add i 1#usize) (Aeneas.Std.Array.set out i s1) (by omega)
    refine ⟨z, ?_⟩
    unfold Quintic.sub_loop; rw [loop]; simp only [hbody, bind_ok]; exact hz

private theorem quintic_sub_total (x y : Quintic) : ∃ z, Quintic.sub x y = Result.ok z := by
  obtain ⟨z, hz⟩ := quintic_sub_loop_total x y 5 0#usize (Array.repeat 5#usize 0#u32) (by decide)
  exact ⟨z, by simp only [Quintic.sub, hz, bind_ok]⟩

private theorem quintic_mul_total (x y : Quintic) : ∃ z, Quintic.mul x y = Result.ok z := by
  unfold Quintic.mul
  obtain ⟨r, hr⟩ := mul_raw_total x y
  obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide)
  obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide)
  obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide)
  obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide)
  obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide)
  obtain ⟨u0, hu0⟩ := red1_total r0
  obtain ⟨u1, hu1⟩ := red1_total r1
  obtain ⟨u2, hu2⟩ := red1_total r2
  obtain ⟨u3, hu3⟩ := red1_total r3
  obtain ⟨u4, hu4⟩ := red1_total r4
  simp only [hr, hr0, hr1, hr2, hr3, hr4, hu0, hu1, hu2, hu3, hu4, bind_ok]
  exact ⟨_, rfl⟩

private theorem link_weight_total (wk wl : U8) (idx : U64) (variant : Variant24) :
    ∃ b, link_weight_24 wk wl idx variant = Result.ok b := by
  unfold link_weight_24
  split <;> first | (simp only [bind_lift]; exact ⟨_, rfl⟩) | (cases variant <;> exact ⟨_, rfl⟩)

private theorem copy_residual_total (pv pw cv cw : Array Quintic 2#usize) (h chi : Quintic) :
    ∃ q, copy_residual_24 pv pw cv cw h chi = Result.ok q := by
  unfold copy_residual_24
  obtain ⟨pv0, hpv0, _⟩ := array_idx_ok pv 0#usize (by decide)
  obtain ⟨pv1, hpv1, _⟩ := array_idx_ok pv 1#usize (by decide)
  obtain ⟨cv0, hcv0, _⟩ := array_idx_ok cv 0#usize (by decide)
  obtain ⟨cv1, hcv1, _⟩ := array_idx_ok cv 1#usize (by decide)
  obtain ⟨pw0, hpw0, _⟩ := array_idx_ok pw 0#usize (by decide)
  obtain ⟨pw1, hpw1, _⟩ := array_idx_ok pw 1#usize (by decide)
  obtain ⟨cw0, hcw0, _⟩ := array_idx_ok cw 0#usize (by decide)
  obtain ⟨cw1, hcw1, _⟩ := array_idx_ok cw 1#usize (by decide)
  obtain ⟨d0, hd0⟩ := quintic_sub_total chi pv0
  obtain ⟨d1, hd1⟩ := quintic_sub_total chi pv1
  obtain ⟨d2, hd2⟩ := quintic_sub_total chi cv0
  obtain ⟨d3, hd3⟩ := quintic_sub_total chi cv1
  obtain ⟨pd, hpd⟩ := quintic_mul_total d0 d1
  obtain ⟨cd, hcd⟩ := quintic_mul_total d2 d3
  obtain ⟨q5, hq5⟩ := quintic_mul_total pw0 d1
  obtain ⟨q7, hq7⟩ := quintic_mul_total pw1 d0
  obtain ⟨pn, hpn⟩ := quintic_add_total q5 q7
  obtain ⟨q9, hq9⟩ := quintic_mul_total cw0 d3
  obtain ⟨q11, hq11⟩ := quintic_mul_total cw1 d2
  obtain ⟨cn, hcn⟩ := quintic_add_total q9 q11
  obtain ⟨q12, hq12⟩ := quintic_mul_total h cd
  obtain ⟨q13, hq13⟩ := quintic_add_total q12 cn
  obtain ⟨q14, hq14⟩ := quintic_mul_total pd q13
  obtain ⟨q15, hq15⟩ := quintic_mul_total cd pn
  obtain ⟨unm, hunm⟩ := quintic_sub_total q14 q15
  obtain ⟨q16, hq16⟩ := quintic_mul_total pd cd
  obtain ⟨res, hres⟩ := quintic_mul_total q16 unm
  simp only [hpv0, hpv1, hcv0, hcv1, hpw0, hpw1, hcw0, hcw1,
    hd0, hd1, hd2, hd3, hpd, hcd, hq5, hq7, hpn, hq9, hq11, hcn, hq12, hq13, hq14, hq15, hunm,
    hq16, hres, bind_ok]
  exact ⟨res, rfl⟩

private theorem copy_tables_bounds :
    N_GL = 32#usize ∧ N_SCRATCH = 83#usize ∧ COPY_LINKS_24_COUNT = 139#usize ∧
    COPY_PATTERNS_24_COUNT = 16#usize ∧
    (∀ i : Fin 139,
      let lk := COPY_LINKS_24.val[i.val]'(by simp only [COPY_LINKS_24.property, UScalar.ofNatCore_val_eq]; exact i.isLt)
      (U16.wrapping_shr lk.p_row 4#u32).val < 64 ∧
      (U16.wrapping_shr lk.c_row 4#u32).val < 64 ∧
      lk.p_gl.val < 83 ∧ lk.c_gl.val < 83 ∧
      32 + lk.p_gpl.val < 83 ∧ 32 + lk.c_gpl.val < 83) ∧
    (∀ g : Fin 4,
      let c0 := (GL_OFFSETS.val[g.val]'(by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val
      let c1 := (GL_OFFSETS.val[g.val + 1]'(by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val
      let p0 := (GPL_OFFSETS.val[g.val]'(by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val
      let p1 := (GPL_OFFSETS.val[g.val + 1]'(by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val
      c0 ≤ c1 ∧ c1 ≤ 32 ∧ p0 ≤ p1 ∧ p1 ≤ 51) ∧
    (∀ c : Fin 32,
      (GL_LOCALS.val[c.val]'(by simp only [GL_LOCALS.property, UScalar.ofNatCore_val_eq]; exact c.isLt)).val < 16 ∧
      (TAG_OFFSETS.val[c.val]'(by simp only [TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val ≤
        (TAG_OFFSETS.val[c.val + 1]'(by simp only [TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val ∧
      (TAG_OFFSETS.val[c.val + 1]'(by simp only [TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val ≤ 278) ∧
    (∀ t : Fin 278, (TAG_BLOCKS.val[t.val]'(by simp only [TAG_BLOCKS.property, UScalar.ofNatCore_val_eq]; exact t.isLt)).val < 64) ∧
    (∀ pc : Fin 51,
      (GPL_LOCALS.val[pc.val]'(by simp only [GPL_LOCALS.property, UScalar.ofNatCore_val_eq]; exact pc.isLt)).val < 16 ∧
      (GPL_PATS.val[pc.val]'(by simp only [GPL_PATS.property, UScalar.ofNatCore_val_eq]; exact pc.isLt)).val < 16) := by
  unfold N_GL N_SCRATCH COPY_LINKS_24_COUNT COPY_PATTERNS_24_COUNT
    COPY_LINKS_24 GL_OFFSETS GPL_OFFSETS GL_LOCALS TAG_OFFSETS TAG_BLOCKS GPL_LOCALS GPL_PATS
  decide

private theorem add_quintic_to_raw_total (sr : alloc.vec.Vec (Array U64 5#usize))
    (hsr : sr.val.length = 83) (idx : Usize) (hidx : idx.val < 83) (q : Quintic) :
    ∃ sr', (do
      let (dst, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize)) sr idx
      let i0 ← Array.index_usize q 0#usize
      let i1 ← lift (UScalar.cast .U64 i0)
      let i2 ← Array.index_usize dst 0#usize
      let i3 ← lift (Std.U64.wrapping_add i2 i1)
      let d1 ← Array.update dst 0#usize i3
      let i4 ← Array.index_usize q 1#usize
      let i5 ← lift (UScalar.cast .U64 i4)
      let i6 ← Array.index_usize d1 1#usize
      let i7 ← lift (Std.U64.wrapping_add i6 i5)
      let d2 ← Array.update d1 1#usize i7
      let i8 ← Array.index_usize q 2#usize
      let i9 ← lift (UScalar.cast .U64 i8)
      let i10 ← Array.index_usize d2 2#usize
      let i11 ← lift (Std.U64.wrapping_add i10 i9)
      let d3 ← Array.update d2 2#usize i11
      let i12 ← Array.index_usize q 3#usize
      let i13 ← lift (UScalar.cast .U64 i12)
      let i14 ← Array.index_usize d3 3#usize
      let i15 ← lift (Std.U64.wrapping_add i14 i13)
      let d4 ← Array.update d3 3#usize i15
      let i16 ← Array.index_usize q 4#usize
      let i17 ← lift (UScalar.cast .U64 i16)
      let i18 ← Array.index_usize d4 4#usize
      let i19 ← lift (Std.U64.wrapping_add i18 i17)
      let d5 ← Array.update d4 4#usize i19
      Result.ok (back d5)) = Result.ok sr' ∧ sr'.val.length = 83 := by
  obtain ⟨dst, back, hmut, hlen⟩ := vec_idx_mut_ok sr idx (by omega)
  obtain ⟨q0, hq0, _⟩ := array_idx_ok q 0#usize (by decide)
  obtain ⟨q1, hq1, _⟩ := array_idx_ok q 1#usize (by decide)
  obtain ⟨q2, hq2, _⟩ := array_idx_ok q 2#usize (by decide)
  obtain ⟨q3, hq3, _⟩ := array_idx_ok q 3#usize (by decide)
  obtain ⟨q4, hq4, _⟩ := array_idx_ok q 4#usize (by decide)
  obtain ⟨s0, hs0, _⟩ := array_idx_ok dst 0#usize (by decide)
  have hu0 := array_update_eq dst 0#usize (U64.wrapping_add s0 (UScalar.cast .U64 q0)) (by decide)
  set d1 := Aeneas.Std.Array.set dst 0#usize (U64.wrapping_add s0 (UScalar.cast .U64 q0))
  obtain ⟨s1, hs1, _⟩ := array_idx_ok d1 1#usize (by decide)
  have hu1 := array_update_eq d1 1#usize (U64.wrapping_add s1 (UScalar.cast .U64 q1)) (by decide)
  set d2 := Aeneas.Std.Array.set d1 1#usize (U64.wrapping_add s1 (UScalar.cast .U64 q1))
  obtain ⟨s2, hs2, _⟩ := array_idx_ok d2 2#usize (by decide)
  have hu2 := array_update_eq d2 2#usize (U64.wrapping_add s2 (UScalar.cast .U64 q2)) (by decide)
  set d3 := Aeneas.Std.Array.set d2 2#usize (U64.wrapping_add s2 (UScalar.cast .U64 q2))
  obtain ⟨s3, hs3, _⟩ := array_idx_ok d3 3#usize (by decide)
  have hu3 := array_update_eq d3 3#usize (U64.wrapping_add s3 (UScalar.cast .U64 q3)) (by decide)
  set d4 := Aeneas.Std.Array.set d3 3#usize (U64.wrapping_add s3 (UScalar.cast .U64 q3))
  obtain ⟨s4, hs4, _⟩ := array_idx_ok d4 4#usize (by decide)
  have hu4 := array_update_eq d4 4#usize (U64.wrapping_add s4 (UScalar.cast .U64 q4)) (by decide)
  set d5 := Aeneas.Std.Array.set d4 4#usize (U64.wrapping_add s4 (UScalar.cast .U64 q4))
  refine ⟨back d5, ?_, by rw [hlen, hsr]⟩
  simp only [hmut, hq0, hq1, hq2, hq3, hq4, hs0, hu0, hs1, hu1, hs2, hu2, hs3, hu3, hs4, hu4,
    bind_lift, bind_ok, Aeneas.Std.uncurry]

private theorem add_quintic_to_raw_cont {β : Type} (sr : alloc.vec.Vec (Array U64 5#usize))
    (hsr : sr.val.length = 83) (idx : Usize) (hidx : idx.val < 83) (q : Quintic)
    (k : alloc.vec.Vec (Array U64 5#usize) → Result β) :
    ∃ sr', sr'.val.length = 83 ∧ (do
      let (dst, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize)) sr idx
      let i0 ← Array.index_usize q 0#usize
      let i1 ← lift (UScalar.cast .U64 i0)
      let i2 ← Array.index_usize dst 0#usize
      let i3 ← lift (Std.U64.wrapping_add i2 i1)
      let d1 ← Array.update dst 0#usize i3
      let i4 ← Array.index_usize q 1#usize
      let i5 ← lift (UScalar.cast .U64 i4)
      let i6 ← Array.index_usize d1 1#usize
      let i7 ← lift (Std.U64.wrapping_add i6 i5)
      let d2 ← Array.update d1 1#usize i7
      let i8 ← Array.index_usize q 2#usize
      let i9 ← lift (UScalar.cast .U64 i8)
      let i10 ← Array.index_usize d2 2#usize
      let i11 ← lift (Std.U64.wrapping_add i10 i9)
      let d3 ← Array.update d2 2#usize i11
      let i12 ← Array.index_usize q 3#usize
      let i13 ← lift (UScalar.cast .U64 i12)
      let i14 ← Array.index_usize d3 3#usize
      let i15 ← lift (Std.U64.wrapping_add i14 i13)
      let d4 ← Array.update d3 3#usize i15
      let i16 ← Array.index_usize q 4#usize
      let i17 ← lift (UScalar.cast .U64 i16)
      let i18 ← Array.index_usize d4 4#usize
      let i19 ← lift (Std.U64.wrapping_add i18 i17)
      let d5 ← Array.update d4 4#usize i19
      k (back d5)) = k sr' := by
  obtain ⟨dst, back, hmut, hlen⟩ := vec_idx_mut_ok sr idx (by omega)
  obtain ⟨q0, hq0, _⟩ := array_idx_ok q 0#usize (by decide)
  obtain ⟨q1, hq1, _⟩ := array_idx_ok q 1#usize (by decide)
  obtain ⟨q2, hq2, _⟩ := array_idx_ok q 2#usize (by decide)
  obtain ⟨q3, hq3, _⟩ := array_idx_ok q 3#usize (by decide)
  obtain ⟨q4, hq4, _⟩ := array_idx_ok q 4#usize (by decide)
  obtain ⟨s0, hs0, _⟩ := array_idx_ok dst 0#usize (by decide)
  have hu0 := array_update_eq dst 0#usize (U64.wrapping_add s0 (UScalar.cast .U64 q0)) (by decide)
  set d1 := Aeneas.Std.Array.set dst 0#usize (U64.wrapping_add s0 (UScalar.cast .U64 q0))
  obtain ⟨s1, hs1, _⟩ := array_idx_ok d1 1#usize (by decide)
  have hu1 := array_update_eq d1 1#usize (U64.wrapping_add s1 (UScalar.cast .U64 q1)) (by decide)
  set d2 := Aeneas.Std.Array.set d1 1#usize (U64.wrapping_add s1 (UScalar.cast .U64 q1))
  obtain ⟨s2, hs2, _⟩ := array_idx_ok d2 2#usize (by decide)
  have hu2 := array_update_eq d2 2#usize (U64.wrapping_add s2 (UScalar.cast .U64 q2)) (by decide)
  set d3 := Aeneas.Std.Array.set d2 2#usize (U64.wrapping_add s2 (UScalar.cast .U64 q2))
  obtain ⟨s3, hs3, _⟩ := array_idx_ok d3 3#usize (by decide)
  have hu3 := array_update_eq d3 3#usize (U64.wrapping_add s3 (UScalar.cast .U64 q3)) (by decide)
  set d4 := Aeneas.Std.Array.set d3 3#usize (U64.wrapping_add s3 (UScalar.cast .U64 q3))
  obtain ⟨s4, hs4, _⟩ := array_idx_ok d4 4#usize (by decide)
  have hu4 := array_update_eq d4 4#usize (U64.wrapping_add s4 (UScalar.cast .U64 q4)) (by decide)
  set d5 := Aeneas.Std.Array.set d4 4#usize (U64.wrapping_add s4 (UScalar.cast .U64 q4))
  refine ⟨back d5, by rw [hlen, hsr], ?_⟩
  simp only [hmut, hq0, hq1, hq2, hq3, hq4, hs0, hu0, hs1, hu1, hs2, hu2, hs3, hu3, hs4, hu4,
    bind_lift, bind_ok, Aeneas.Std.uncurry]

private theorem from_usize_u8_val_rev (x : U8) : (core.convert.num.FromUsizeU8.from x).val = x.val := by
  have hS := usize_size_ge; rw [UScalar.size_def] at hS
  have hx := x.hBounds
  change (UScalar.cast .Usize x).val = x.val
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  change x.val < 256 at hx; omega

private theorem from_usize_u16_val_rev (x : U16) : (core.convert.num.FromUsizeU16.from x).val = x.val := by
  have hS := usize_size_ge; rw [UScalar.size_def] at hS
  have hx := x.hBounds
  change (UScalar.cast .Usize x).val = x.val
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  change x.val < 65536 at hx; omega

private theorem copy_loop0_total (sel : Selectors24) (append_index : U64) (variant : Variant24) :
    ∀ (rem : ℕ) (idx : Usize) (sr : alloc.vec.Vec (Array U64 5#usize)),
      idx.val + rem = 139 → sr.val.length = 83 →
      ∃ sr', evaluate_pair_with_selectors_24_loop0 sel append_index variant sr idx =
          Result.ok (sel, sr') ∧ sr'.val.length = 83 := by
  intro rem
  induction rem with
  | zero =>
    intro idx sr hsum hlen
    have hstop : ¬ idx < COPY_LINKS_24_COUNT := by
      rw [copy_tables_bounds.2.2.1]; change ¬ idx.val < 139; omega
    refine ⟨sr, ?_, hlen⟩
    unfold evaluate_pair_with_selectors_24_loop0; rw [loop]
    simp only [evaluate_pair_with_selectors_24_loop0.body, hstop, ↓reduceIte, bind_ok]
  | succ k ih =>
    intro idx sr hsum hlen
    have hilt : idx.val < 139 := by omega
    have hcond : idx < COPY_LINKS_24_COUNT := by rw [copy_tables_bounds.2.2.1]; exact hilt
    have hlk_at : COPY_LINKS_24.val[idx.val]? = some (COPY_LINKS_24.val[idx.val]'(by rw [COPY_LINKS_24.property]; exact hilt)) :=
      List.getElem?_eq_getElem (by rw [COPY_LINKS_24.property]; exact hilt)
    set lk := COPY_LINKS_24.val[idx.val]'(by rw [COPY_LINKS_24.property]; exact hilt)
    have hlk_idx : Array.index_usize COPY_LINKS_24 idx = Result.ok lk := array_index_of_getElem? COPY_LINKS_24 idx hlk_at
    obtain ⟨hp_row, hc_row, hp_gl, hc_gl, hp_gpl, hc_gpl⟩ := copy_tables_bounds.2.2.2.2.1 ⟨idx.val, hilt⟩
    obtain ⟨act, hact⟩ := link_weight_total lk.wk lk.wl append_index variant
    obtain ⟨q, hq, _⟩ := array_idx_ok sel.high (core.convert.num.FromUsizeU16.from (U16.wrapping_shr lk.p_row 4#u32))
      (by rw [from_usize_u16_val_rev]; exact hp_row)
    obtain ⟨q1, hq1, _⟩ := array_idx_ok sel.high (core.convert.num.FromUsizeU16.from (U16.wrapping_shr lk.c_row 4#u32))
      (by rw [from_usize_u16_val_rev]; exact hc_row)
    have hS : 140 < UScalar.size .Usize := UScalar.hSize 140#usize
    have hidx1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hstep1 : ∃ sr1,
        (if act then do
          let (dst, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize))
            sr (core.convert.num.FromUsizeU8.from lk.p_gl)
          let i5 ← Array.index_usize q 0#usize; let i6 ← lift (UScalar.cast .U64 i5)
          let i7 ← Array.index_usize dst 0#usize; let i8 ← lift (Std.U64.wrapping_add i7 i6)
          let dst1 ← Array.update dst 0#usize i8
          let i9 ← Array.index_usize q 1#usize; let i10 ← lift (UScalar.cast .U64 i9)
          let i11 ← Array.index_usize dst1 1#usize; let i12 ← lift (Std.U64.wrapping_add i11 i10)
          let dst2 ← Array.update dst1 1#usize i12
          let i13 ← Array.index_usize q 2#usize; let i14 ← lift (UScalar.cast .U64 i13)
          let i15 ← Array.index_usize dst2 2#usize; let i16 ← lift (Std.U64.wrapping_add i15 i14)
          let dst3 ← Array.update dst2 2#usize i16
          let i17 ← Array.index_usize q 3#usize; let i18 ← lift (UScalar.cast .U64 i17)
          let i19 ← Array.index_usize dst3 3#usize; let i20 ← lift (Std.U64.wrapping_add i19 i18)
          let dst4 ← Array.update dst3 3#usize i20
          let i21 ← Array.index_usize q 4#usize; let i22 ← lift (UScalar.cast .U64 i21)
          let i23 ← Array.index_usize dst4 4#usize; let i24 ← lift (Std.U64.wrapping_add i23 i22)
          let dst5 ← Array.update dst4 4#usize i24
          let sr2 := back dst5
          let (dst6, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize))
            sr2 (core.convert.num.FromUsizeU8.from lk.c_gl)
          let i26 ← Array.index_usize q1 0#usize; let i27 ← lift (UScalar.cast .U64 i26)
          let i28 ← Array.index_usize dst6 0#usize; let i29 ← lift (Std.U64.wrapping_add i28 i27)
          let dst7 ← Array.update dst6 0#usize i29
          let i30 ← Array.index_usize q1 1#usize; let i31 ← lift (UScalar.cast .U64 i30)
          let i32 ← Array.index_usize dst7 1#usize; let i33 ← lift (Std.U64.wrapping_add i32 i31)
          let dst8 ← Array.update dst7 1#usize i33
          let i34 ← Array.index_usize q1 2#usize; let i35 ← lift (UScalar.cast .U64 i34)
          let i36 ← Array.index_usize dst8 2#usize; let i37 ← lift (Std.U64.wrapping_add i36 i35)
          let dst9 ← Array.update dst8 2#usize i37
          let i38 ← Array.index_usize q1 3#usize; let i39 ← lift (UScalar.cast .U64 i38)
          let i40 ← Array.index_usize dst9 3#usize; let i41 ← lift (Std.U64.wrapping_add i40 i39)
          let dst10 ← Array.update dst9 3#usize i41
          let i42 ← Array.index_usize q1 4#usize; let i43 ← lift (UScalar.cast .U64 i42)
          let i44 ← Array.index_usize dst10 4#usize; let i45 ← lift (Std.U64.wrapping_add i44 i43)
          let a ← Array.update dst10 4#usize i45
          Result.ok (back1 a)
        else Result.ok sr) = Result.ok sr1 ∧ sr1.val.length = 83 := by
      cases act
      · exact ⟨sr, rfl, hlen⟩
      · simp only [↓reduceIte]
        obtain ⟨sr2, hlen2, eq1⟩ := add_quintic_to_raw_cont sr hlen
          (core.convert.num.FromUsizeU8.from lk.p_gl) (by rw [from_usize_u8_val_rev]; exact hp_gl) q
          (fun sr2 => do
            let (dst6, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize))
              sr2 (core.convert.num.FromUsizeU8.from lk.c_gl)
            let i26 ← Array.index_usize q1 0#usize; let i27 ← lift (UScalar.cast .U64 i26)
            let i28 ← Array.index_usize dst6 0#usize; let i29 ← lift (Std.U64.wrapping_add i28 i27)
            let dst7 ← Array.update dst6 0#usize i29
            let i30 ← Array.index_usize q1 1#usize; let i31 ← lift (UScalar.cast .U64 i30)
            let i32 ← Array.index_usize dst7 1#usize; let i33 ← lift (Std.U64.wrapping_add i32 i31)
            let dst8 ← Array.update dst7 1#usize i33
            let i34 ← Array.index_usize q1 2#usize; let i35 ← lift (UScalar.cast .U64 i34)
            let i36 ← Array.index_usize dst8 2#usize; let i37 ← lift (Std.U64.wrapping_add i36 i35)
            let dst9 ← Array.update dst8 2#usize i37
            let i38 ← Array.index_usize q1 3#usize; let i39 ← lift (UScalar.cast .U64 i38)
            let i40 ← Array.index_usize dst9 3#usize; let i41 ← lift (Std.U64.wrapping_add i40 i39)
            let dst10 ← Array.update dst9 3#usize i41
            let i42 ← Array.index_usize q1 4#usize; let i43 ← lift (UScalar.cast .U64 i42)
            let i44 ← Array.index_usize dst10 4#usize; let i45 ← lift (Std.U64.wrapping_add i44 i43)
            let a ← Array.update dst10 4#usize i45
            Result.ok (back1 a))
        obtain ⟨sr3, esr3, hlen3⟩ := add_quintic_to_raw_total sr2 hlen2
          (core.convert.num.FromUsizeU8.from lk.c_gl) (by rw [from_usize_u8_val_rev]; exact hc_gl) q1
        exact ⟨sr3, eq1.trans esr3, hlen3⟩
    obtain ⟨sr1, esr1, hlen1⟩ := hstep1
    have hp_gpl_v : (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.p_gpl)).val < 83 := by
      have h32 : N_GL.val = 32 := by rw [copy_tables_bounds.1]; rfl
      have hltS : 32 + lk.p_gpl.val < UScalar.size .Usize :=
        Nat.lt_trans hp_gpl (Nat.lt_trans (by decide : 83 < 140) hS)
      rw [Usize.wrapping_add_val_eq, h32, from_usize_u8_val_rev, Nat.mod_eq_of_lt hltS]; exact hp_gpl
    have hc_gpl_v : (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl)).val < 83 := by
      have h32 : N_GL.val = 32 := by rw [copy_tables_bounds.1]; rfl
      have hltS : 32 + lk.c_gpl.val < UScalar.size .Usize :=
        Nat.lt_trans hc_gpl (Nat.lt_trans (by decide : 83 < 140) hS)
      rw [Usize.wrapping_add_val_eq, h32, from_usize_u8_val_rev, Nat.mod_eq_of_lt hltS]; exact hc_gpl
    obtain ⟨sr2, hlen2, eq2⟩ := add_quintic_to_raw_cont sr1 hlen1
      (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.p_gpl)) hp_gpl_v q
      (fun sr2 => do
        let (dst6, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize))
          sr2 (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl))
        let i26 ← Array.index_usize q1 0#usize; let i27 ← lift (UScalar.cast .U64 i26)
        let i28 ← Array.index_usize dst6 0#usize; let i29 ← lift (Std.U64.wrapping_add i28 i27)
        let dst7 ← Array.update dst6 0#usize i29
        let i30 ← Array.index_usize q1 1#usize; let i31 ← lift (UScalar.cast .U64 i30)
        let i32 ← Array.index_usize dst7 1#usize; let i33 ← lift (Std.U64.wrapping_add i32 i31)
        let dst8 ← Array.update dst7 1#usize i33
        let i34 ← Array.index_usize q1 2#usize; let i35 ← lift (UScalar.cast .U64 i34)
        let i36 ← Array.index_usize dst8 2#usize; let i37 ← lift (Std.U64.wrapping_add i36 i35)
        let dst9 ← Array.update dst8 2#usize i37
        let i38 ← Array.index_usize q1 3#usize; let i39 ← lift (UScalar.cast .U64 i38)
        let i40 ← Array.index_usize dst9 3#usize; let i41 ← lift (Std.U64.wrapping_add i40 i39)
        let dst10 ← Array.update dst9 3#usize i41
        let i42 ← Array.index_usize q1 4#usize; let i43 ← lift (UScalar.cast .U64 i42)
        let i44 ← Array.index_usize dst10 4#usize; let i45 ← lift (Std.U64.wrapping_add i44 i43)
        let a ← Array.update dst10 4#usize i45
        Result.ok (ControlFlow.cont (β := Selectors24 × alloc.vec.Vec (Array U64 5#usize))
          (back1 a, Usize.wrapping_add idx 1#usize)))
    obtain ⟨sr3, hlen3, eq3⟩ := add_quintic_to_raw_cont sr2 hlen2
      (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl)) hc_gpl_v q1
      (fun sr3 => Result.ok (ControlFlow.cont (β := Selectors24 × alloc.vec.Vec (Array U64 5#usize))
        (sr3, Usize.wrapping_add idx 1#usize)))
    obtain ⟨sr', esr', hlen'⟩ := ih (Usize.wrapping_add idx 1#usize) sr3 (by omega) hlen3
    refine ⟨sr', ?_, hlen'⟩
    have hbody : evaluate_pair_with_selectors_24_loop0.body sel append_index variant sr idx =
        Result.ok (.cont (sr3, Usize.wrapping_add idx 1#usize)) := by
      unfold evaluate_pair_with_selectors_24_loop0.body
      simp only [hcond, ↓reduceIte, hlk_idx, hact, hq, hq1, bind_lift, bind_ok]
      have esr1' := esr1; simp only [bind_lift] at esr1'
      rw [esr1', bind_ok]
      have eq2' := eq2.trans eq3; simp only [bind_lift] at eq2'
      exact eq2'
    unfold evaluate_pair_with_selectors_24_loop0; rw [loop]; simp only [hbody, bind_ok]
    exact esr'

private theorem copy_loop1_total (sr : alloc.vec.Vec (Array U64 5#usize)) (hsr : sr.val.length = 83) :
    ∀ (rem : ℕ) (k : Usize) (sc : alloc.vec.Vec Quintic),
      k.val + rem = 83 → sc.val.length = 83 →
      ∃ sc', evaluate_pair_with_selectors_24_loop1 sr sc k = Result.ok sc' ∧ sc'.val.length = 83 := by
  intro rem
  induction rem with
  | zero =>
    intro k sc hsum hlen
    have hstop : ¬ k < N_SCRATCH := by rw [copy_tables_bounds.2.1]; change ¬ k.val < 83; omega
    refine ⟨sc, ?_, hlen⟩
    unfold evaluate_pair_with_selectors_24_loop1; rw [loop]
    simp only [evaluate_pair_with_selectors_24_loop1.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro k sc hsum hlen
    have hklt : k.val < 83 := by omega
    have hcond : k < N_SCRATCH := by rw [copy_tables_bounds.2.1]; exact hklt
    obtain ⟨r, hr⟩ := vec_idx_ok sr k (by omega)
    obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide)
    obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide)
    obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide)
    obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide)
    obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide)
    obtain ⟨u0, hu0⟩ := red1_total r0
    obtain ⟨u1, hu1⟩ := red1_total r1
    obtain ⟨u2, hu2⟩ := red1_total r2
    obtain ⟨u3, hu3⟩ := red1_total r3
    obtain ⟨u4, hu4⟩ := red1_total r4
    obtain ⟨_, back, hmut, hblen⟩ := vec_idx_mut_ok sc k (by omega)
    have hS : 84 < UScalar.size .Usize := UScalar.hSize 84#usize
    have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    set sc1 := back (Array.make 5#usize [u0, u1, u2, u3, u4])
    obtain ⟨sc', esc', hlen'⟩ := ih (Usize.wrapping_add k 1#usize) sc1 (by omega) (by rw [hblen, hlen])
    refine ⟨sc', ?_, hlen'⟩
    have hbody : evaluate_pair_with_selectors_24_loop1.body sr sc k =
        Result.ok (.cont (sc1, Usize.wrapping_add k 1#usize)) := by
      simp only [evaluate_pair_with_selectors_24_loop1.body, hcond, ↓reduceIte, hr,
        hr0, hr1, hr2, hr3, hr4, hu0, hu1, hu2, hu3, hu4, hmut, bind_lift, bind_ok, Aeneas.Std.uncurry]
      rfl
    unfold evaluate_pair_with_selectors_24_loop1; rw [loop]; simp only [hbody, bind_ok]
    exact esc'

private theorem copy_loop2_loop0_loop0_total (a : Array Quintic 64#usize) (t1 : Usize) (ht1 : t1.val ≤ 278) :
    ∀ (rem : ℕ) (t : Usize) (sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 : U64),
      t.val + rem = t1.val →
      ∃ out, evaluate_pair_with_selectors_24_loop2_loop0_loop0 a t1 sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 t =
        Result.ok out := by
  intro rem
  induction rem with
  | zero =>
    intro t sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 hsum
    have hstop : ¬ t < t1 := show ¬ t.val < t1.val by omega
    refine ⟨(sh0, sh1, sh2, sh3, sh4, sd0, sd1, sd2, sd3, sd4), ?_⟩
    unfold evaluate_pair_with_selectors_24_loop2_loop0_loop0; rw [loop]
    simp only [evaluate_pair_with_selectors_24_loop2_loop0_loop0.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro t sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 hsum
    have htlt : t.val < t1.val := by omega
    have ht278 : t.val < 278 := by omega
    have hcond : t < t1 := htlt
    have htb_at : TAG_BLOCKS.val[t.val]? = some (TAG_BLOCKS.val[t.val]'(by rw [TAG_BLOCKS.property]; exact ht278)) :=
      List.getElem?_eq_getElem (by rw [TAG_BLOCKS.property]; exact ht278)
    have htb : Array.index_usize TAG_BLOCKS t = Result.ok (TAG_BLOCKS.val[t.val]'(by rw [TAG_BLOCKS.property]; exact ht278)) :=
      array_index_of_getElem? TAG_BLOCKS t htb_at
    have hblk := copy_tables_bounds.2.2.2.2.2.2.2.1 ⟨t.val, ht278⟩
    obtain ⟨q, hq, _⟩ := array_idx_ok a (core.convert.num.FromUsizeU8.from _) (by rw [from_usize_u8_val_rev]; exact hblk)
    obtain ⟨tv, htv, _⟩ := array_idx_ok TAG_VALS t ht278
    obtain ⟨q0, hq0, _⟩ := array_idx_ok q 0#usize (by decide)
    obtain ⟨q1, hq1, _⟩ := array_idx_ok q 1#usize (by decide)
    obtain ⟨q2, hq2, _⟩ := array_idx_ok q 2#usize (by decide)
    obtain ⟨q3, hq3, _⟩ := array_idx_ok q 3#usize (by decide)
    obtain ⟨q4, hq4, _⟩ := array_idx_ok q 4#usize (by decide)
    have hS : 279 < UScalar.size .Usize := UScalar.hSize 279#usize
    have ht2 : (Usize.wrapping_add t 1#usize).val = t.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbody : ∃ sh0' sh1' sh2' sh3' sh4' sd0' sd1' sd2' sd3' sd4',
        evaluate_pair_with_selectors_24_loop2_loop0_loop0.body a t1 sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 t =
        Result.ok (.cont (sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4', Usize.wrapping_add t 1#usize)) := by
      simp only [evaluate_pair_with_selectors_24_loop2_loop0_loop0.body, hcond, ↓reduceIte,
        htb, hq, htv, hq0, hq1, hq2, hq3, hq4, bind_lift, bind_ok]
      exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    obtain ⟨sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4', hbody⟩ := hbody
    obtain ⟨out, hout⟩ := ih (Usize.wrapping_add t 1#usize) sh0' sh1' sh2' sh3' sh4' sd0' sd1' sd2' sd3' sd4' (by omega)
    refine ⟨out, ?_⟩
    unfold evaluate_pair_with_selectors_24_loop2_loop0_loop0; rw [loop]; simp only [hbody, bind_ok]
    exact hout

private theorem copy_loop2_loop0_total (sel : Selectors24) (sc : alloc.vec.Vec Quintic)
    (hsc : sc.val.length = 83) (c_end : Usize) (hc_end : c_end.val ≤ 32) :
    ∀ (rem : ℕ) (c : Usize) (wd td : DenseDot),
      c.val + rem = c_end.val →
      ∃ wd' td', evaluate_pair_with_selectors_24_loop2_loop0 sel sc wd td c c_end =
        Result.ok (sel, wd', td') := by
  intro rem
  induction rem with
  | zero =>
    intro c wd td hsum
    have hstop : ¬ c < c_end := show ¬ c.val < c_end.val by omega
    refine ⟨wd, td, ?_⟩
    unfold evaluate_pair_with_selectors_24_loop2_loop0; rw [loop]
    simp only [evaluate_pair_with_selectors_24_loop2_loop0.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro c wd td hsum
    have hclt : c.val < c_end.val := by omega
    have hc32 : c.val < 32 := by omega
    have hcond : c < c_end := hclt
    obtain ⟨hloc, hto_le, hto_hi⟩ := copy_tables_bounds.2.2.2.2.2.2.1 ⟨c.val, hc32⟩
    have hgl_at : GL_LOCALS.val[c.val]? = some (GL_LOCALS.val[c.val]'(by rw [GL_LOCALS.property]; exact hc32)) :=
      List.getElem?_eq_getElem (by rw [GL_LOCALS.property]; exact hc32)
    have hgl := array_index_of_getElem? GL_LOCALS c hgl_at
    obtain ⟨low, hlow, _⟩ := array_idx_ok sel.low (core.convert.num.FromUsizeU8.from _) (by rw [from_usize_u8_val_rev]; exact hloc)
    obtain ⟨hs, hhs⟩ := vec_idx_ok sc c (by omega)
    obtain ⟨wd1, hwd1⟩ := dense_push_total wd low hs
    have hS : 34 < UScalar.size .Usize := UScalar.hSize 34#usize
    have hc1 : (Usize.wrapping_add c 1#usize).val = c.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hto0_at : TAG_OFFSETS.val[c.val]? = some (TAG_OFFSETS.val[c.val]'(by simp only [TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)) :=
      List.getElem?_eq_getElem (by simp only [TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    have hto0 := array_index_of_getElem? TAG_OFFSETS c hto0_at
    have hto1_at : TAG_OFFSETS.val[(Usize.wrapping_add c 1#usize).val]? =
        some (TAG_OFFSETS.val[c.val + 1]'(by simp only [TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)) := by
      rw [hc1]; exact List.getElem?_eq_getElem (by simp only [TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    have hto1 := array_index_of_getElem? TAG_OFFSETS (Usize.wrapping_add c 1#usize) hto1_at
    set t0u := core.convert.num.FromUsizeU16.from (TAG_OFFSETS.val[c.val]'(by simp only [TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    set t1u := core.convert.num.FromUsizeU16.from (TAG_OFFSETS.val[c.val + 1]'(by simp only [TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have ht0v : t0u.val ≤ t1u.val := by rw [from_usize_u16_val_rev, from_usize_u16_val_rev]; exact hto_le
    have ht1v : t1u.val ≤ 278 := by rw [from_usize_u16_val_rev]; exact hto_hi
    obtain ⟨⟨sh0, sh1, sh2, sh3, sh4, sd0, sd1, sd2, sd3, sd4⟩, hinner⟩ :=
      copy_loop2_loop0_loop0_total sel.high t1u ht1v (t1u.val - t0u.val) t0u 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 (by omega)
    obtain ⟨f0, hf0⟩ := fold_m31_total sh0; obtain ⟨u0, hu0⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f0 evaluate_pair_with_selectors_24.TAG_BASE) sd0)
    obtain ⟨f1, hf1⟩ := fold_m31_total sh1; obtain ⟨u1, hu1⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f1 evaluate_pair_with_selectors_24.TAG_BASE) sd1)
    obtain ⟨f2, hf2⟩ := fold_m31_total sh2; obtain ⟨u2, hu2⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f2 evaluate_pair_with_selectors_24.TAG_BASE) sd2)
    obtain ⟨f3, hf3⟩ := fold_m31_total sh3; obtain ⟨u3, hu3⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f3 evaluate_pair_with_selectors_24.TAG_BASE) sd3)
    obtain ⟨f4, hf4⟩ := fold_m31_total sh4; obtain ⟨u4, hu4⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f4 evaluate_pair_with_selectors_24.TAG_BASE) sd4)
    obtain ⟨td1, htd1⟩ := dense_push_total td low (Array.make 5#usize [u0, u1, u2, u3, u4])
    obtain ⟨wd', td', hout⟩ := ih (Usize.wrapping_add c 1#usize) wd1 td1 (by omega)
    refine ⟨wd', td', ?_⟩
    have hbody : evaluate_pair_with_selectors_24_loop2_loop0.body sel sc c_end wd td c =
        Result.ok (.cont (wd1, td1, Usize.wrapping_add c 1#usize)) := by
      dsimp only [t0u, t1u] at hinner
      simp only [evaluate_pair_with_selectors_24_loop2_loop0.body, hcond, ↓reduceIte,
        hgl, hlow, hhs, hwd1, hto0, hto1, hinner, hf0, hu0, hf1, hu1, hf2, hu2, hf3, hu3, hf4, hu4,
        htd1, bind_lift, bind_ok, Aeneas.Std.uncurry]
    unfold evaluate_pair_with_selectors_24_loop2_loop0; rw [loop]; simp only [hbody, bind_ok]
    exact hout

private theorem copy_loop2_loop1_total (sel : Selectors24) (sc : alloc.vec.Vec Quintic)
    (hsc : sc.val.length = 83) (pc_end : Usize) (hpc_end : pc_end.val ≤ 51) :
    ∀ (rem : ℕ) (pc : Usize) (ps : Array (Array U64 5#usize) 16#usize) (pm : U16),
      pc.val + rem = pc_end.val →
      ∃ ps' pm', evaluate_pair_with_selectors_24_loop2_loop1 sel sc ps pm pc pc_end =
        Result.ok (sel, ps', pm') := by
  intro rem
  induction rem with
  | zero =>
    intro pc ps pm hsum
    have hstop : ¬ pc < pc_end := show ¬ pc.val < pc_end.val by omega
    refine ⟨ps, pm, ?_⟩
    unfold evaluate_pair_with_selectors_24_loop2_loop1; rw [loop]
    simp only [evaluate_pair_with_selectors_24_loop2_loop1.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro pc ps pm hsum
    have hpclt : pc.val < pc_end.val := by omega
    have hpc51 : pc.val < 51 := by omega
    have hcond : pc < pc_end := hpclt
    obtain ⟨hloc, hpat⟩ := copy_tables_bounds.2.2.2.2.2.2.2.2 ⟨pc.val, hpc51⟩
    have hS : 84 < UScalar.size .Usize := UScalar.hSize 84#usize
    have hsc_i : (Usize.wrapping_add N_GL pc).val < 83 := by
      rw [copy_tables_bounds.1, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨hs, hhs⟩ := vec_idx_ok sc (Usize.wrapping_add N_GL pc) (by omega)
    have hgl_at : GPL_LOCALS.val[pc.val]? = some (GPL_LOCALS.val[pc.val]'(by rw [GPL_LOCALS.property]; exact hpc51)) :=
      List.getElem?_eq_getElem (by rw [GPL_LOCALS.property]; exact hpc51)
    have hgl := array_index_of_getElem? GPL_LOCALS pc hgl_at
    obtain ⟨low, hlow, _⟩ := array_idx_ok sel.low (core.convert.num.FromUsizeU8.from _) (by rw [from_usize_u8_val_rev]; exact hloc)
    have hgp_at : GPL_PATS.val[pc.val]? = some (GPL_PATS.val[pc.val]'(by rw [GPL_PATS.property]; exact hpc51)) :=
      List.getElem?_eq_getElem (by rw [GPL_PATS.property]; exact hpc51)
    have hgp := array_index_of_getElem? GPL_PATS pc hgp_at
    set pidx := core.convert.num.FromUsizeU8.from (GPL_PATS.val[pc.val]'(by rw [GPL_PATS.property]; exact hpc51))
    have hpidx : pidx.val < 16 := by rw [from_usize_u8_val_rev]; exact hpat
    obtain ⟨r, hr⟩ := mul_raw_total hs low
    obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide)
    obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide)
    obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide)
    obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide)
    obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide)
    obtain ⟨a0, ha0, _⟩ := array_idx_ok ps pidx hpidx
    obtain ⟨s0, hs0, _⟩ := array_idx_ok a0 0#usize (by decide)
    obtain ⟨a0', b0, hb0⟩ := array_idx_mut_ok ps pidx hpidx
    have hu0 := array_update_eq a0' 0#usize (U64.wrapping_add s0 r0) (by decide)
    set ps1 := b0 (Aeneas.Std.Array.set a0' 0#usize (U64.wrapping_add s0 r0))
    obtain ⟨a1, ha1, _⟩ := array_idx_ok ps1 pidx hpidx
    obtain ⟨s1, hs1, _⟩ := array_idx_ok a1 1#usize (by decide)
    obtain ⟨a1', b1, hb1⟩ := array_idx_mut_ok ps1 pidx hpidx
    have hu1 := array_update_eq a1' 1#usize (U64.wrapping_add s1 r1) (by decide)
    set ps2 := b1 (Aeneas.Std.Array.set a1' 1#usize (U64.wrapping_add s1 r1))
    obtain ⟨a2, ha2, _⟩ := array_idx_ok ps2 pidx hpidx
    obtain ⟨s2, hs2, _⟩ := array_idx_ok a2 2#usize (by decide)
    obtain ⟨a2', b2, hb2⟩ := array_idx_mut_ok ps2 pidx hpidx
    have hu2 := array_update_eq a2' 2#usize (U64.wrapping_add s2 r2) (by decide)
    set ps3 := b2 (Aeneas.Std.Array.set a2' 2#usize (U64.wrapping_add s2 r2))
    obtain ⟨a3, ha3, _⟩ := array_idx_ok ps3 pidx hpidx
    obtain ⟨s3, hs3, _⟩ := array_idx_ok a3 3#usize (by decide)
    obtain ⟨a3', b3, hb3⟩ := array_idx_mut_ok ps3 pidx hpidx
    have hu3 := array_update_eq a3' 3#usize (U64.wrapping_add s3 r3) (by decide)
    set ps4 := b3 (Aeneas.Std.Array.set a3' 3#usize (U64.wrapping_add s3 r3))
    obtain ⟨a4, ha4, _⟩ := array_idx_ok ps4 pidx hpidx
    obtain ⟨s4, hs4, _⟩ := array_idx_ok a4 4#usize (by decide)
    obtain ⟨a4', b4, hb4⟩ := array_idx_mut_ok ps4 pidx hpidx
    have hu4 := array_update_eq a4' 4#usize (U64.wrapping_add s4 r4) (by decide)
    have hpc1 : (Usize.wrapping_add pc 1#usize).val = pc.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨ps', pm', hout⟩ := ih (Usize.wrapping_add pc 1#usize) _ _ (by omega)
    refine ⟨ps', pm', ?_⟩
    have hbody : evaluate_pair_with_selectors_24_loop2_loop1.body sel sc pc_end ps pm pc =
        Result.ok (.cont (b4 (Aeneas.Std.Array.set a4' 4#usize (U64.wrapping_add s4 r4)),
          pm ||| U16.wrapping_shl 1#u16 (UScalar.cast .U32 pidx), Usize.wrapping_add pc 1#usize)) := by
      dsimp only [pidx, ps1, ps2, ps3, ps4] at ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4
      simp only [evaluate_pair_with_selectors_24_loop2_loop1.body, hcond, ↓reduceIte,
        hhs, hgl, hlow, hgp, hr, hr0, hr1, hr2, hr3, hr4,
        ha0, hs0, hb0, hu0, ha1, hs1, hb1, hu1, ha2, hs2, hb2, hu2, ha3, hs3, hb3, hu3, ha4, hs4, hb4, hu4,
        bind_lift, bind_ok, Aeneas.Std.uncurry]
      rfl
    unfold evaluate_pair_with_selectors_24_loop2_loop1; rw [loop]; simp only [hbody, bind_ok]
    exact hout

private theorem copy_loop2_loop2_total (pat1 pat2 : Array Quintic 16#usize)
    (ps : Array (Array U64 5#usize) 16#usize) (pm : U16) :
    ∀ (rem : ℕ) (p_idx : Usize) (d1 d2 : DenseDot),
      p_idx.val + rem = 16 →
      ∃ d1' d2', evaluate_pair_with_selectors_24_loop2_loop2 pat1 pat2 ps pm d1 d2 p_idx =
        Result.ok (d1', d2') := by
  intro rem
  induction rem with
  | zero =>
    intro p_idx d1 d2 hsum
    have hstop : ¬ p_idx < COPY_PATTERNS_24_COUNT := by
      rw [copy_tables_bounds.2.2.2.1]; change ¬ p_idx.val < 16; omega
    refine ⟨d1, d2, ?_⟩
    unfold evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]
    simp only [evaluate_pair_with_selectors_24_loop2_loop2.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro p_idx d1 d2 hsum
    have hplt : p_idx.val < 16 := by omega
    have hcond : p_idx < COPY_PATTERNS_24_COUNT := by rw [copy_tables_bounds.2.2.2.1]; exact hplt
    have hS : 17 < UScalar.size .Usize := UScalar.hSize 17#usize
    have hp1 : (Usize.wrapping_add p_idx 1#usize).val = p_idx.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbranch : ∃ d11 d21,
        (if ((U16.wrapping_shr pm (UScalar.cast .U32 p_idx)) &&& 1#u16) != 0#u16 then do
          let r ← Array.index_usize ps p_idx
          let i3 ← Array.index_usize r 0#usize; let i4 ← red1 i3
          let i5 ← Array.index_usize r 1#usize; let i6 ← red1 i5
          let i7 ← Array.index_usize r 2#usize; let i8 ← red1 i7
          let i9 ← Array.index_usize r 3#usize; let i10 ← red1 i9
          let i11 ← Array.index_usize r 4#usize; let i12 ← red1 i11
          let q ← Array.index_usize pat1 p_idx
          let d12 ← DenseDot.push d1 (Array.make 5#usize [i4, i6, i8, i10, i12]) q
          let q1 ← Array.index_usize pat2 p_idx
          let d22 ← DenseDot.push d2 (Array.make 5#usize [i4, i6, i8, i10, i12]) q1
          Result.ok (d12, d22)
        else Result.ok (d1, d2)) = Result.ok (d11, d21) := by
      split_ifs
      · obtain ⟨r, hr, _⟩ := array_idx_ok ps p_idx hplt
        obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide); obtain ⟨u0, hu0⟩ := red1_total r0
        obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide); obtain ⟨u1, hu1⟩ := red1_total r1
        obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide); obtain ⟨u2, hu2⟩ := red1_total r2
        obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide); obtain ⟨u3, hu3⟩ := red1_total r3
        obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide); obtain ⟨u4, hu4⟩ := red1_total r4
        obtain ⟨q, hq, _⟩ := array_idx_ok pat1 p_idx hplt
        obtain ⟨d12, hd12⟩ := dense_push_total d1 (Array.make 5#usize [u0, u1, u2, u3, u4]) q
        obtain ⟨q1, hq1, _⟩ := array_idx_ok pat2 p_idx hplt
        obtain ⟨d22, hd22⟩ := dense_push_total d2 (Array.make 5#usize [u0, u1, u2, u3, u4]) q1
        refine ⟨d12, d22, ?_⟩
        simp only [hr, hr0, hr1, hr2, hr3, hr4, hu0, hu1, hu2, hu3, hu4, hq, hd12, hq1, hd22, bind_ok]
      · exact ⟨d1, d2, rfl⟩
    obtain ⟨d11, d21, hbr⟩ := hbranch
    obtain ⟨d1', d2', hout⟩ := ih (Usize.wrapping_add p_idx 1#usize) d11 d21 (by omega)
    refine ⟨d1', d2', ?_⟩
    have hbody : evaluate_pair_with_selectors_24_loop2_loop2.body pat1 pat2 ps pm d1 d2 p_idx =
        Result.ok (.cont (d11, d21, Usize.wrapping_add p_idx 1#usize)) := by
      simp only [evaluate_pair_with_selectors_24_loop2_loop2.body, hcond, ↓reduceIte, bind_lift]
      rw [hbr, bind_ok]; rfl
    unfold evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]; simp only [hbody, bind_ok]
    exact hout

private theorem copy_loop2_total (sel : Selectors24) (sc : alloc.vec.Vec Quintic) (hsc : sc.val.length = 83)
    (pat1 pat2 : Array Quintic 16#usize) :
    ∀ (rem : ℕ) (g : Usize) (w v1 v2 : Array Quintic 4#usize),
      g.val + rem = 4 →
      ∃ w' v1' v2', evaluate_pair_with_selectors_24_loop2 sel sc pat1 pat2 w v1 v2 g =
        Result.ok (sel, w', v1', v2') := by
  intro rem
  induction rem with
  | zero =>
    intro g w v1 v2 hsum
    have hstop : ¬ g < 4#usize := show ¬ g.val < 4 by omega
    refine ⟨w, v1, v2, ?_⟩
    unfold evaluate_pair_with_selectors_24_loop2; rw [loop]
    simp only [evaluate_pair_with_selectors_24_loop2.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro g w v1 v2 hsum
    have hglt : g.val < 4 := by omega
    have hcond : g < 4#usize := hglt
    have hS : 5 < UScalar.size .Usize := UScalar.hSize 5#usize
    have hg1 : (Usize.wrapping_add g 1#usize).val = g.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hc_le, hc_hi, hp_le, hp_hi⟩ := copy_tables_bounds.2.2.2.2.2.1 ⟨g.val, hglt⟩
    set c0 := GL_OFFSETS.val[g.val]'(by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    set c1 := GL_OFFSETS.val[g.val + 1]'(by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    set p0 := GPL_OFFSETS.val[g.val]'(by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    set p1 := GPL_OFFSETS.val[g.val + 1]'(by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    have hc0_idx : Array.index_usize GL_OFFSETS g = Result.ok c0 :=
      array_index_of_getElem? GL_OFFSETS g (List.getElem?_eq_getElem (by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have hc1_idx : Array.index_usize GL_OFFSETS (Usize.wrapping_add g 1#usize) = Result.ok c1 :=
      array_index_of_getElem? GL_OFFSETS (Usize.wrapping_add g 1#usize)
        (by rw [hg1]; exact List.getElem?_eq_getElem (by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have hp0_idx : Array.index_usize GPL_OFFSETS g = Result.ok p0 :=
      array_index_of_getElem? GPL_OFFSETS g (List.getElem?_eq_getElem (by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have hp1_idx : Array.index_usize GPL_OFFSETS (Usize.wrapping_add g 1#usize) = Result.ok p1 :=
      array_index_of_getElem? GPL_OFFSETS (Usize.wrapping_add g 1#usize)
        (by rw [hg1]; exact List.getElem?_eq_getElem (by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have hdd : DenseDot.new = Result.ok { sums := Array.repeat 5#usize 0#u64 } := rfl
    obtain ⟨wd1, td1, hl0⟩ := copy_loop2_loop0_total sel sc hsc c1 hc_hi (c1.val - c0.val) c0
      { sums := Array.repeat 5#usize 0#u64 } { sums := Array.repeat 5#usize 0#u64 } (by omega)
    obtain ⟨qw, hqw⟩ := dense_finish_total wd1
    have huw := array_update_eq w g qw hglt
    obtain ⟨qtag, hqtag⟩ := dense_finish_total td1
    obtain ⟨ps1, pm1, hl1⟩ := copy_loop2_loop1_total sel sc hsc p1 hp_hi (p1.val - p0.val) p0
      (Array.repeat 16#usize (Array.repeat 5#usize 0#u64)) 0#u16 (by omega)
    obtain ⟨d1', d2', hl2⟩ := copy_loop2_loop2_total pat1 pat2 ps1 pm1 16 0#usize
      { sums := Array.repeat 5#usize 0#u64 } { sums := Array.repeat 5#usize 0#u64 } (by decide)
    obtain ⟨q1, hq1⟩ := dense_finish_total d1'
    obtain ⟨q2, hq2⟩ := quintic_add_total qtag q1
    have huv1 := array_update_eq v1 g q2 hglt
    obtain ⟨q3, hq3⟩ := dense_finish_total d2'
    obtain ⟨q4, hq4⟩ := quintic_add_total qtag q3
    have huv2 := array_update_eq v2 g q4 hglt
    obtain ⟨w', v1', v2', hout⟩ := ih (Usize.wrapping_add g 1#usize) _ _ _ (by omega)
    refine ⟨w', v1', v2', ?_⟩
    have hbody : evaluate_pair_with_selectors_24_loop2.body sc pat1 pat2 sel w v1 v2 g =
        Result.ok (.cont (sel, Aeneas.Std.Array.set w g qw, Aeneas.Std.Array.set v1 g q2,
          Aeneas.Std.Array.set v2 g q4, Usize.wrapping_add g 1#usize)) := by
      simp only [evaluate_pair_with_selectors_24_loop2.body, hcond, ↓reduceIte,
        hdd, hc0_idx, hc1_idx, hl0, hqw, huw, hqtag, hp0_idx, hp1_idx, hl1, hl2,
        hq1, hq2, huv1, hq3, hq4, huv2, bind_lift, bind_ok, Aeneas.Std.uncurry]
    unfold evaluate_pair_with_selectors_24_loop2; rw [loop]; simp only [hbody, bind_ok]
    exact hout

theorem evaluate_pair_with_selectors_24_total
    (hDrop : DropScratchRawOk)
    (openings : Array Quintic 24#usize) (h1_z h2_z : Quintic)
    (sel : Selectors24) (lam1 chi1 lam2 chi2 : Quintic)
    (append_index : U64) (variant : Variant24)
    (s : Payment.Statement) (x : Fin 10 → F) (a : Payment.Opening)
    (z : Challenges F)
    (hopen : ∀ (k : ℕ) (hk : k < 24), ∃ q, openings.val[k]? = some q ∧ CanonF q ∧ absF q = a 0 (baseCol ⟨k, by omega⟩))
    (ch1 : CanonF h1_z) (vh1 : absF h1_z = a 0 27)
    (ch2 : CanonF h2_z) (vh2 : absF h2_z = a 0 28)
    (hsel : SelectorsOK sel x)
    (clam1 : CanonF lam1) (vlam1 : absF lam1 = z.1.1)
    (cchi1 : CanonF chi1) (vchi1 : absF chi1 = z.1.2)
    (clam2 : CanonF lam2) (vlam2 : absF lam2 = z.2.1)
    (cchi2 : CanonF chi2) (vchi2 : absF chi2 = z.2.2)
    (hidx : append_index.val = s.appendIndex)
    (hvar : VariantMatches variant s) :
    ∃ copy, evaluate_pair_with_selectors_24 openings h1_z h2_z sel lam1 chi1 lam2 chi2 append_index variant =
        Result.ok copy ∧
      CanonF copy.active ∧ absF copy.active = Payment.Pin3.activeAt x ∧
      CanonF copy.residual1 ∧ absF copy.residual1 = Payment.Pin3.helperAt s x a z.1 (a 0 27) ∧
      CanonF copy.residual2 ∧ absF copy.residual2 = Payment.Pin3.helperAt s x a z.2 (a 0 28) := by
  have hNscr : N_SCRATCH = 83#usize := copy_tables_bounds.2.1
  let zf : ℕ → F := fun k => if hk : k < 24 then a 0 (baseCol ⟨k, by omega⟩) else 0
  have hzf : ∀ (k : ℕ) (hk : k < 24), zf k = a 0 (baseCol ⟨k, by omega⟩) := fun k hk => by simp [zf, hk]
  have hopen' : ∀ k < 24, ∃ q, openings.val[k]? = some q ∧ CanonF q ∧ absF q = zf k := fun k hk => by
    obtain ⟨q, hq, cq, vq⟩ := hopen k hk; exact ⟨q, hq, cq, by rw [vq, hzf k hk]⟩
  obtain ⟨sr0, esr0, _, hsr0_len⟩ := from_elem_ok_rev
    (core.clone.CloneArray 5#usize core.clone.CloneU64) (Array.repeat 5#usize 0#u64) N_SCRATCH
    (clone_array5_u64_ok_rev _)
  rw [hNscr] at hsr0_len
  obtain ⟨sr1, esr1, hsr1_len⟩ := copy_loop0_total sel append_index variant 139 0#usize sr0 (by decide) hsr0_len
  obtain ⟨sc0, esc0, _, hsc0_len⟩ := from_elem_ok_rev
    Quintic.Insts.CoreCloneClone Quintic.ZERO N_SCRATCH rfl
  rw [hNscr] at hsc0_len
  obtain ⟨sc1, esc1, hsc1_len⟩ := copy_loop1_total sr1 hsr1_len 83 0#usize sc0 (by decide) hsc0_len
  obtain ⟨pat1, oh1, ot1, epat1, _⟩ := pattern_values_and_offsets_24_refines openings zf hopen' lam1 clam1
  obtain ⟨pat2, oh2, ot2, epat2, _⟩ := pattern_values_and_offsets_24_refines openings zf hopen' lam2 clam2
  obtain ⟨w1, v1, v2, eloop2⟩ := copy_loop2_total sel sc1 hsc1_len pat1 pat2 4 0#usize
    (Array.repeat 4#usize Quintic.ZERO) (Array.repeat 4#usize Quintic.ZERO) (Array.repeat 4#usize Quintic.ZERO) (by decide)
  have hhead_row : RECIPIENT_SALT_HEAD_PRODUCER_ROW = Result.ok 492#usize := by
    unfold RECIPIENT_SALT_HEAD_PRODUCER_ROW
    rw [usize_mul_result 30#usize 16#usize 480#usize (by decide), bind_ok]
    exact usize_add_result 480#usize 12#usize 492#usize (by decide)
  have htail_row : RECIPIENT_SALT_TAIL_PRODUCER_ROW = Result.ok 508#usize := by
    unfold RECIPIENT_SALT_TAIL_PRODUCER_ROW
    rw [usize_mul_result 31#usize 16#usize 496#usize (by decide), bind_ok]
    exact usize_add_result 496#usize 12#usize 508#usize (by decide)
  obtain ⟨s492, es492, _, _⟩ := selectors_row_refines hsel 492#usize (by decide)
  obtain ⟨s508, es508, _, _⟩ := selectors_row_refines hsel 508#usize (by decide)
  obtain ⟨pv1_0, hpv1_0, _⟩ := array_idx_ok v1 0#usize (by decide)
  obtain ⟨o1h, eo1h⟩ := quintic_mul_total s492 oh1
  obtain ⟨pv1_0', epv1_0'⟩ := quintic_add_total pv1_0 o1h
  have ev1_2 := array_update_eq v1 0#usize pv1_0' (by decide)
  set v1_2 := Aeneas.Std.Array.set v1 0#usize pv1_0'
  obtain ⟨pv1_1, hpv1_1, _⟩ := array_idx_ok v1_2 1#usize (by decide)
  obtain ⟨o1t, eo1t⟩ := quintic_mul_total s508 ot1
  obtain ⟨pv1_1', epv1_1'⟩ := quintic_add_total pv1_1 o1t
  have ev1_3 := array_update_eq v1_2 1#usize pv1_1' (by decide)
  set v1_3 := Aeneas.Std.Array.set v1_2 1#usize pv1_1'
  obtain ⟨pv2_0, hpv2_0, _⟩ := array_idx_ok v2 0#usize (by decide)
  obtain ⟨o2h, eo2h⟩ := quintic_mul_total s492 oh2
  obtain ⟨pv2_0', epv2_0'⟩ := quintic_add_total pv2_0 o2h
  have ev2_2 := array_update_eq v2 0#usize pv2_0' (by decide)
  set v2_2 := Aeneas.Std.Array.set v2 0#usize pv2_0'
  obtain ⟨pv2_1, hpv2_1, _⟩ := array_idx_ok v2_2 1#usize (by decide)
  obtain ⟨o2t, eo2t⟩ := quintic_mul_total s508 ot2
  obtain ⟨pv2_1', epv2_1'⟩ := quintic_add_total pv2_1 o2t
  have ev2_3 := array_update_eq v2_2 1#usize pv2_1' (by decide)
  set v2_3 := Aeneas.Std.Array.set v2_2 1#usize pv2_1'
  obtain ⟨act, eact, _, _⟩ := selectors_active_refines hsel
  obtain ⟨rv1_0, hrv1_0, _⟩ := array_idx_ok v1_3 0#usize (by decide)
  obtain ⟨rv1_1, hrv1_1, _⟩ := array_idx_ok v1_3 1#usize (by decide)
  obtain ⟨pw0, hpw0, _⟩ := array_idx_ok w1 0#usize (by decide)
  obtain ⟨pw1, hpw1, _⟩ := array_idx_ok w1 1#usize (by decide)
  obtain ⟨cv1_0, hcv1_0, _⟩ := array_idx_ok v1_3 2#usize (by decide)
  obtain ⟨cv1_1, hcv1_1, _⟩ := array_idx_ok v1_3 3#usize (by decide)
  obtain ⟨cw0, hcw0, _⟩ := array_idx_ok w1 2#usize (by decide)
  obtain ⟨cw1, hcw1, _⟩ := array_idx_ok w1 3#usize (by decide)
  obtain ⟨q8, eq8⟩ := copy_residual_total (Array.make 2#usize [rv1_0, rv1_1]) (Array.make 2#usize [pw0, pw1])
    (Array.make 2#usize [cv1_0, cv1_1]) (Array.make 2#usize [cw0, cw1]) h1_z chi1
  obtain ⟨res1, eres1⟩ := quintic_mul_total act q8
  obtain ⟨rv2_0, hrv2_0, _⟩ := array_idx_ok v2_3 0#usize (by decide)
  obtain ⟨rv2_1, hrv2_1, _⟩ := array_idx_ok v2_3 1#usize (by decide)
  obtain ⟨cv2_0, hcv2_0, _⟩ := array_idx_ok v2_3 2#usize (by decide)
  obtain ⟨cv2_1, hcv2_1, _⟩ := array_idx_ok v2_3 3#usize (by decide)
  obtain ⟨q13, eq13⟩ := copy_residual_total (Array.make 2#usize [rv2_0, rv2_1]) (Array.make 2#usize [pw0, pw1])
    (Array.make 2#usize [cv2_0, cv2_1]) (Array.make 2#usize [cw0, cw1]) h2_z chi2
  obtain ⟨res2, eres2⟩ := quintic_mul_total act q13
  let copy : CopyPairTerminal24 := { active := act, residual1 := res1, residual2 := res2 }
  have hrun : evaluate_pair_with_selectors_24 openings h1_z h2_z sel lam1 chi1 lam2 chi2 append_index variant =
      Result.ok copy := by
    unfold evaluate_pair_with_selectors_24
    simp only [esr0, esr1, esc0, esc1, hDrop sr1, epat1, epat2, eloop2,
      hhead_row, es492, htail_row, es508,
      hpv1_0, eo1h, epv1_0', ev1_2, hpv1_1, eo1t, epv1_1', ev1_3,
      hpv2_0, eo2h, epv2_0', ev2_2, hpv2_1, eo2t, epv2_1', ev2_3,
      eact, hrv1_0, hrv1_1, hpw0, hpw1, hcv1_0, hcv1_1, hcw0, hcw1, eq8, eres1,
      hrv2_0, hrv2_1, hcv2_0, hcv2_1, eq13, eres2, bind_ok, Aeneas.Std.uncurry]
    rfl
  exact ⟨copy, hrun, evaluate_pair_with_selectors_24_refines openings h1_z h2_z sel lam1 chi1 lam2 chi2
    append_index variant s x a z hopen ch1 vh1 ch2 vh2 hsel clam1 vlam1 cchi1 vchi1 clam2 vlam2
    cchi2 vchi2 hidx hvar copy hrun⟩

private theorem term_loop1_total (semantic : Array Quintic 24#usize)
    (hs : ∀ k < 24, ∃ q, semantic.val[k]? = some q ∧ CanonF q)
    (p_theta : Multiplier) (hp : built p_theta) (comp : Quintic) (ccomp : CanonF comp)
    (i : Usize) (hi : i.val ≤ 24) :
    ∃ out, terminal_f5w24_loop1 semantic p_theta comp i = Result.ok out ∧ CanonF out := by
  induction hn : i.val generalizing comp i with
  | zero =>
    have hz : i = 0#usize := UScalar.eq_of_val_eq hn
    refine ⟨comp, ?_, ccomp⟩
    unfold terminal_f5w24_loop1; rw [loop]; simp [terminal_f5w24_loop1.body, hz]
  | succ k ih =>
    have hgt : i > 0#usize := by change (0#usize).val < i.val; simp only [UScalar.ofNatCore_val_eq]; omega
    have hi1 : (Usize.wrapping_sub i 1#usize).val = k := by
      rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [hn, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨qk, hqk, cqk⟩ := hs k (by omega)
    have er_k := array_index_of_getElem? semantic (Usize.wrapping_sub i 1#usize) (by rw [hi1]; exact hqk)
    obtain ⟨comp1, ecomp1, ccomp1, _⟩ := prepared_mul_add p_theta comp qk hp ccomp cqk
    obtain ⟨out, eout, cout⟩ := ih comp1 ccomp1 (Usize.wrapping_sub i 1#usize) (by omega) hi1
    refine ⟨out, ?_, cout⟩
    have hbody : terminal_f5w24_loop1.body semantic p_theta comp i =
        Result.ok (ControlFlow.cont (comp1, Usize.wrapping_sub i 1#usize)) := by
      simp only [terminal_f5w24_loop1.body, hgt, ↓reduceIte, bind_lift, er_k, ecomp1, bind_ok]
    unfold terminal_f5w24_loop1; rw [loop]; simp only [hbody, bind_ok]; exact eout

private theorem term_loop2_total (poseidon : Array Quintic 7#usize)
    (hp0 : ∀ k < 7, ∃ q, poseidon.val[k]? = some q ∧ CanonF q)
    (p_theta : Multiplier) (hp : built p_theta) (comp : Quintic) (ccomp : CanonF comp)
    (i : Usize) (hi : i.val ≤ 7) :
    ∃ out, terminal_f5w24_loop2 poseidon p_theta comp i = Result.ok out ∧ CanonF out := by
  induction hn : i.val generalizing comp i with
  | zero =>
    have hz : i = 0#usize := UScalar.eq_of_val_eq hn
    refine ⟨comp, ?_, ccomp⟩
    unfold terminal_f5w24_loop2; rw [loop]; simp [terminal_f5w24_loop2.body, hz]
  | succ k ih =>
    have hgt : i > 0#usize := by change (0#usize).val < i.val; simp only [UScalar.ofNatCore_val_eq]; omega
    have hi1 : (Usize.wrapping_sub i 1#usize).val = k := by
      rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [hn, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨qk, hqk, cqk⟩ := hp0 k (by omega)
    have er_k := array_index_of_getElem? poseidon (Usize.wrapping_sub i 1#usize) (by rw [hi1]; exact hqk)
    obtain ⟨comp1, ecomp1, ccomp1, _⟩ := prepared_mul_add p_theta comp qk hp ccomp cqk
    obtain ⟨out, eout, cout⟩ := ih comp1 ccomp1 (Usize.wrapping_sub i 1#usize) (by omega) hi1
    refine ⟨out, ?_, cout⟩
    have hbody : terminal_f5w24_loop2.body poseidon p_theta comp i =
        Result.ok (ControlFlow.cont (comp1, Usize.wrapping_sub i 1#usize)) := by
      simp only [terminal_f5w24_loop2.body, hgt, ↓reduceIte, bind_lift, er_k, ecomp1, bind_ok]
    unfold terminal_f5w24_loop2; rw [loop]; simp only [hbody, bind_ok]; exact eout

private theorem z_rand_from_fn_rev (wide : Array Quintic 17#usize) (y : Fin 10 → F)
    (hy : ∀ i : Fin 10, ∃ q, wide.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i) :
    ∃ z_rand : Array Quintic 10#usize,
      core.array.from_fn 10#usize
        terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic wide = Result.ok z_rand ∧
      ∀ i : Fin 10, ∃ q, z_rand.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i := by
  let inst := terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  let post : ℕ → Quintic × Array Quintic 17#usize → Prop := fun j p =>
    p.2 = wide ∧ ∀ h : j < 10, CanonF p.1 ∧ absF p.1 = y ⟨j, h⟩
  have hspec := core.array.from_fn.spec_stateless 10#usize inst wide (post := post)
    (by
      intro i hi
      have hi10 : i.val < 10 := hi
      obtain ⟨q, hq, cq, vq⟩ := hy ⟨i.val, hi10⟩
      have hcall : inst.call_mut wide i = Result.ok (q, wide) := by
        simp only [inst,
          terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut,
          array_index_of_getElem? wide i hq, bind_ok]
      rw [hcall]
      exact (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, fun _ => ⟨cq, vq⟩⟩)
    (fun _ _ hp => hp.1)
  rcases outcome (core.array.from_fn 10#usize inst wide) with hdiv | ⟨e, hfail⟩ | ⟨arr, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
    refine ⟨arr, hok, fun i => ?_⟩
    have hlt : i.val < arr.val.length := by rw [arr.property]; exact i.isLt
    exact ⟨arr.val[i.val], List.getElem?_eq_getElem hlt, (hspec i.val hlt).2 i.isLt⟩

theorem terminal_f5w24_total (pub : PairForestTerminalStatement24) (pay : Payment.Public)
    (hValid : StatementValid pub) (hStmt : StatementMatch pub pay.toStatement)
    (hDrop : DropScratchRawOk)
    (claims : Array (Array Quintic 30#usize) 3#usize) (alpha : Samples10) (wide : Samples17)
    (z : Challenges F) (theta : F) (y : Fin 10 → F) (mu : F) (x : Fin 10 → F)
    (a : Payment.Opening)
    (hclaims : ∀ (k : Fin 3) (c : Fin 30), ∃ row q, claims.val[k.val]? = some row ∧
      row.val[c.val]? = some q ∧ CanonF q ∧ absF q = a ⟨k.val, by omega⟩ c)
    (halpha : ∀ k : Fin 10, ∃ q, alpha.val[k.val]? = some q ∧ CanonF q ∧ absF q = x k)
    (hy : ∀ k : Fin 10, ∃ q, wide.val[k.val]? = some q ∧ CanonF q ∧ absF q = y k)
    (hmu : ∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = mu)
    (htheta : ∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = theta)
    (hcopy_ch : ∃ q13 q14 q15 q16,
      wide.val[13]? = some q13 ∧ CanonF q13 ∧ absF q13 = z.1.1 ∧
      wide.val[14]? = some q14 ∧ CanonF q14 ∧ absF q14 = z.1.2 ∧
      wide.val[15]? = some q15 ∧ CanonF q15 ∧ absF q15 = z.2.1 ∧
      wide.val[16]? = some q16 ∧ CanonF q16 ∧ absF q16 = z.2.2) :
    ∃ val, terminal_f5w24 pub claims alpha wide = Result.ok (.Ok val) ∧
      CanonF val ∧
      absF val = (∏ i : Fin 10, ((1 - y i) * (1 - x i) + y i * x i)) *
          (Polynomial.ofFn 33 (Payment.Pin3.atPoint pay.toStatement z x a)).eval theta +
        (mu + mu ^ 2 * (1 - Payment.Pin3.activeAt x)) * (a 0 27 + mu ^ 2 * a 0 28) := by
  obtain ⟨hv_pay, ap, ad, eap, ead, hv_tr⟩ := hValid
  have htfu : ∀ {N : Usize} (s : Slice Quintic), s.val.length = N.val →
      ∃ arr : Array Quintic N,
        core.array.TryFromArrayCopySlice.try_from N Quintic.Insts.CoreMarkerCopy s = Result.ok (.Ok arr) ∧
        arr.val = s.val := by
    intro N s hlen
    let arr : Array Quintic N := Array.from s.val hlen
    refine ⟨arr, ?_, by simp [arr]⟩
    simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, hlen, arr]
  obtain ⟨row0, _, hrow0, _, _, _⟩ := hclaims 0 0
  obtain ⟨row1, _, hrow1, _, _, _⟩ := hclaims 1 0
  obtain ⟨row2, _, hrow2, _, _, _⟩ := hclaims 2 0
  have hrow_elem (k : Fin 3) {row : Array Quintic 30#usize} (hrow : claims.val[k.val]? = some row)
      (c : Fin 30) : ∃ q, row.val[c.val]? = some q ∧ CanonF q ∧ absF q = a ⟨k.val, by omega⟩ c := by
    obtain ⟨row', q, hrow', hq, cq, vq⟩ := hclaims k c
    rw [hrow] at hrow'; injection hrow' with hEq; subst hEq
    exact ⟨q, hq, cq, vq⟩
  obtain ⟨s0, es0, hs0⟩ := array_range_to_ok row0 24#usize (by decide)
  obtain ⟨a3, ea3, ha3⟩ := htfu (N := 24#usize) s0 (by rw [hs0, List.length_take, row0.property]; decide)
  obtain ⟨s1, es1, hs1⟩ := array_range_to_ok row1 24#usize (by decide)
  obtain ⟨a5, ea5, ha5⟩ := htfu (N := 24#usize) s1 (by rw [hs1, List.length_take, row1.property]; decide)
  obtain ⟨s2, es2, hs2⟩ := array_range_to_ok row2 24#usize (by decide)
  obtain ⟨a7, ea7, ha7⟩ := htfu (N := 24#usize) s2 (by rw [hs2, List.length_take, row2.property]; decide)
  obtain ⟨s3, es3, hs3⟩ := array_range_ok row0 24#usize 27#usize (by decide) (by decide)
  obtain ⟨a8, ea8, ha8⟩ := htfu (N := 3#usize) s3 (by rw [hs3, List.length_take, List.length_drop, row0.property]; decide)
  let st : Fin 4 → Payment.State := fun b k => a b (baseCol ⟨k % 27, by omega⟩)
  have ha3_v : ∀ k < 24, ∃ q, a3.val[k]? = some q ∧ CanonF q ∧ absF q = st 0 k := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := hrow_elem 0 hrow0 ⟨k, by omega⟩
    exact ⟨q, by rw [ha3, hs0, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; exact hk)]; exact hq,
      cq, by rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : k < 27)]; rfl⟩
  have ha5_v : ∀ k < 24, ∃ q, a5.val[k]? = some q ∧ CanonF q ∧ absF q = st 1 k := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := hrow_elem 1 hrow1 ⟨k, by omega⟩
    exact ⟨q, by rw [ha5, hs1, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; exact hk)]; exact hq,
      cq, by rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : k < 27)]; rfl⟩
  have ha7_v : ∀ k < 24, ∃ q, a7.val[k]? = some q ∧ CanonF q ∧ absF q = st 2 k := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := hrow_elem 2 hrow2 ⟨k, by omega⟩
    exact ⟨q, by rw [ha7, hs2, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; exact hk)]; exact hq,
      cq, by rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : k < 27)]; rfl⟩
  have ha8_v : ∀ k < 3, ∃ q, a8.val[k]? = some q ∧ CanonF q ∧ absF q = st 0 (24 + k) := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := hrow_elem 0 hrow0 ⟨24 + k, by omega⟩
    exact ⟨q, by rw [ha8, hs3, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; omega), List.getElem?_drop]; simpa only [UScalar.ofNatCore_val_eq] using hq,
      cq, by rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : 24 + k < 27)]; rfl⟩
  obtain ⟨sel, esel, hsel⟩ := boxed_at_point_refines alpha x halpha
  obtain ⟨pblk, epblk, cpblk, _⟩ := poseidon_block_refines hsel
  have hloc_v : ∀ k < 11, ∃ q, sel.low.val[k]? = some q ∧ CanonF q ∧ absF q = Payment.localSelector x k :=
    fun k hk => hsel.2 ⟨k, by omega⟩
  obtain ⟨poseidon, epos, hpos⟩ := evaluate_poseidon24_quad_f_refines
    { z := a3, succ_z := a5, xor12_z := a7, aux := a8 }
    { block := pblk, «local» := sel.low }
    (st 0) (st 1) (st 2) (Payment.localSelector x)
    ha3_v ha5_v ha7_v ha8_v cpblk hloc_v
  obtain ⟨semantic, esem, hsem⟩ := semantic_packed_24_refines pub pay.toStatement hStmt
    { z := a3, succ_z := a5, xor12_z := a7, aux := a8 } (st 0) (st 1) (st 2) ha3_v ha5_v ha7_v sel x hsel
  obtain ⟨h1_z, hh1, ch1, vh1⟩ := hrow_elem 0 hrow0 ⟨27, by decide⟩
  obtain ⟨h2_z, hh2, ch2, vh2⟩ := hrow_elem 0 hrow0 ⟨28, by decide⟩
  have hH1 : H1_COL_W24 = 27#usize := by unfold H1_COL_W24; rfl
  have hH2 : H2_COL_W24 = 28#usize := by unfold H2_COL_W24; rfl
  have er_h1 : Array.index_usize row0 H1_COL_W24 = Result.ok h1_z := by
    rw [hH1]; exact array_index_of_getElem? row0 27#usize hh1
  have er_h2 : Array.index_usize row0 H2_COL_W24 = Result.ok h2_z := by
    rw [hH2]; exact array_index_of_getElem? row0 28#usize hh2
  have hvar_ex : ∃ variant : Variant24,
      (match pub.payment with
      | .PrivateTransfer _ => Result.ok Variant24.PrivateTransfer
      | .Withdrawal _ => Result.ok Variant24.Withdrawal) = Result.ok variant ∧
      VariantMatches variant pay.toStatement := by
    have hv := hStmt.payment_variant
    cases hp : pub.payment with
    | PrivateTransfer p => rw [hp] at hv; exact ⟨.PrivateTransfer, rfl, hv.1⟩
    | Withdrawal w => rw [hp] at hv; exact ⟨.Withdrawal, rfl, hv.1⟩
  obtain ⟨variant, evar, hvar⟩ := hvar_ex
  rcases hcopy_ch with ⟨q13, q14, q15, q16, hq13, cq13, vq13, hq14, cq14, vq14, hq15, cq15, vq15, hq16, cq16, vq16⟩
  have hcopy_ch' : ∃ q13 q14 q15 q16,
      wide.val[13]? = some q13 ∧ CanonF q13 ∧ absF q13 = z.1.1 ∧
      wide.val[14]? = some q14 ∧ CanonF q14 ∧ absF q14 = z.1.2 ∧
      wide.val[15]? = some q15 ∧ CanonF q15 ∧ absF q15 = z.2.1 ∧
      wide.val[16]? = some q16 ∧ CanonF q16 ∧ absF q16 = z.2.2 :=
    ⟨q13, q14, q15, q16, hq13, cq13, vq13, hq14, cq14, vq14, hq15, cq15, vq15, hq16, cq16, vq16⟩
  have hopen_a3 : ∀ (k : ℕ) (hk : k < 24), ∃ q, a3.val[k]? = some q ∧ CanonF q ∧ absF q = a 0 (baseCol ⟨k, by omega⟩) := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := ha3_v k hk
    exact ⟨q, hq, cq, by simpa only [st, Nat.mod_eq_of_lt (by omega : k < 27)] using vq⟩
  obtain ⟨copy, ecopy, cact, _, cres1, _, cres2, _⟩ :=
    evaluate_pair_with_selectors_24_total hDrop a3 h1_z h2_z sel q13 q14 q15 q16
      pub.transition.live_snapshot.next_pair_index variant pay.toStatement x a z
      hopen_a3 ch1 vh1 ch2 vh2 hsel cq13 vq13 cq14 vq14 cq15 vq15 cq16 vq16
      hStmt.append_index hvar
  rcases htheta with ⟨qTh, hqTh, cqTh, vqTh⟩
  obtain ⟨p_th, ep_th, _, hp_th⟩ := build_multiplier qTh cqTh
  obtain ⟨comp, ecomp, ccomp, _⟩ := prepared_mul_add p_th copy.residual2 copy.residual1 hp_th cres2 cres1
  have hsem_len : Slice.len (Array.to_slice semantic) = 24#usize := by
    apply UScalar.eq_of_val_eq; simp [Array.to_slice, semantic.property]
  have hpos_len : Slice.len (Array.to_slice poseidon) = 7#usize := by
    apply UScalar.eq_of_val_eq; simp [Array.to_slice, poseidon.property]
  obtain ⟨comp1, ecomp1, ccomp1⟩ := term_loop1_total semantic
    (fun k hk => by obtain ⟨q, hq, cq, _⟩ := hsem ⟨k, hk⟩; exact ⟨q, hq, cq⟩) p_th hp_th comp ccomp 24#usize (by decide)
  obtain ⟨comp2, ecomp2, ccomp2⟩ := term_loop2_total poseidon
    (fun k hk => by obtain ⟨q, hq, cq, _⟩ := hpos ⟨k, hk⟩; exact ⟨q, hq, cq⟩) p_th hp_th comp1 ccomp1 7#usize (by decide)
  obtain ⟨z_rand, ez_rand, hz_rand⟩ := z_rand_from_fn_rev wide y hy
  obtain ⟨eqQ, eeqQ, ceqQ, _⟩ := equality_value_24_refines z_rand alpha y x hz_rand halpha
  rcases hmu with ⟨qMu, hqMu, cqMu, vqMu⟩
  obtain ⟨mu2, emu2, cmu2, _⟩ := f_square qMu cqMu
  obtain ⟨q5, eq5, cq5, _⟩ := f_sub Quintic.ONE copy.active canon_quintic_one cact
  obtain ⟨q6, eq6, cq6, _⟩ := f_mul mu2 q5 cmu2 cq5
  obtain ⟨coeff, ecoeff, ccoeff, _⟩ := f_add qMu q6 cqMu cq6
  obtain ⟨q7, eq7, cq7, _⟩ := f_mul mu2 h2_z cmu2 ch2
  obtain ⟨h_comb, eh_comb, ch_comb, _⟩ := f_add h1_z q7 ch1 cq7
  obtain ⟨q8, eq8, cq8, _⟩ := f_mul eqQ comp2 ceqQ ccomp2
  obtain ⟨q9, eq9, cq9, _⟩ := f_mul coeff h_comb ccoeff ch_comb
  obtain ⟨q10, eq10, _, _⟩ := f_add q8 q9 cq8 cq9
  have hrun : terminal_f5w24 pub claims alpha wide = Result.ok (.Ok q10) := by
    unfold terminal_f5w24
    simp only [hv_pay, core.result.Result.Insts.CoreOpsTry.branch, eap, ead, hv_tr,
      array_index_of_getElem? claims 0#usize hrow0, array_index_of_getElem? claims 1#usize hrow1,
      array_index_of_getElem? claims 2#usize hrow2, es0, es1, es2, es3,
      ea3, ea5, ea7, ea8, core.result.Result.unwrap,
      esel, epblk, epos, esem, er_h1, er_h2,
      array_index_of_getElem? wide 13#usize hq13, array_index_of_getElem? wide 14#usize hq14,
      array_index_of_getElem? wide 15#usize hq15, array_index_of_getElem? wide 16#usize hq16,
      bind_ok, Aeneas.Std.uncurry]
    cases hp : pub.payment <;> simp only [hp, bind_ok] at evar ⊢ <;>
    · rw [Result.ok.injEq] at evar; subst evar
      simp only [ecopy, array_index_of_getElem? wide 12#usize hqTh, ep_th, ecomp, bind_lift,
        hsem_len, ecomp1, hpos_len, ecomp2, ez_rand, eeqQ,
        array_index_of_getElem? wide 10#usize hqMu, emu2, eq5, eq6, ecoeff, eq7, eh_comb,
        eq8, eq9, eq10, bind_ok]
  exact ⟨q10, hrun, terminal_f5w24_refines pub pay hStmt claims alpha wide q10 z theta y mu x a
    hrun hclaims halpha hy ⟨qMu, hqMu, cqMu, vqMu⟩ ⟨qTh, hqTh, cqTh, vqTh⟩ hcopy_ch'⟩

/-! ### 4. Total `read_rows` and Stage 1a reverse theorem (`read_state_f5_with_slices_rev`) -/

private def u8Of (r : ℕ) (hr : r < 256) : U8 :=
  UScalar.ofNatCore r (by show r < 256; exact hr)

@[simp] private theorem u8Of_val (r : ℕ) (hr : r < 256) : (u8Of r hr).val = r := rfl

/-- Deterministic semantic-prefix state chain computed by `H` from `pin3Header ++ pubBytes ++ root0`
through rows `0..26`. -/
def semState (H : Bytes → Block) (x pubBytes : Bytes) : ℕ → Block
  | 0 => H (Pin3Wire.pin3Header ++ pubBytes ++ slice x 16 32)
  | r + 1 =>
    if hr : r < 27 then
      let d := H (rowKey (semState H x pubBytes r) x (u8Of r (by omega)))
      H (suffix d 2)
    else semState H x pubBytes r

private theorem rowRecord_swapMagic (x : Bytes) (r : ℕ) (hr : r ≤ 27) :
    rowRecord (Pin3Wire.swapMagic x) (u8Of r (by omega)) = rowRecord x (u8Of r (by omega)) := by
  have hoff : 7 ≤ recordOffset r := by
    have : ∀ n : Fin 28, 7 ≤ recordOffset n.val := by decide
    exact this ⟨r, by omega⟩
  unfold rowRecord
  exact Pin3Wire.swapMagic_slice_ge7 x _ _ hoff

private theorem pin3H_suffix (H : Bytes → Block) (d : Block) (b : UInt8) :
    pin3H H (suffix d b) = H (suffix d b) := by
  have hlen : (suffix d b).length = 33 := by simp [suffix, octets]
  exact pin3H_of_len_ne (by omega) (by omega)

private theorem pin3H_rowKey (H : Bytes → Block) (st : Block) (x : Bytes) (r : ℕ) (hr : r ≤ 27)
    (hlen : (rowRecord x (u8Of r (by omega))).length = 5 + (tagged (u8Of r (by omega))).2.val) :
    pin3H H (rowKey st x (u8Of r (by omega))) = H (rowKey st x (u8Of r (by omega))) := by
  have hlen_key : (rowKey st x (u8Of r (by omega))).length = 39 + (tagged (u8Of r (by omega))).2.val := by
    simp only [rowKey, rowFrame, List.length_append, octets, List.length_ofFn, List.length_cons,
      List.length_nil, hlen]
    omega
  have hne : 39 + (tagged (u8Of r (by omega))).2.val ≠ 2142 ∧
      39 + (tagged (u8Of r (by omega))).2.val ≠ 2139 := by
    have : ∀ n : Fin 28,
        39 + (tagged (u8Of n.val (Nat.lt_trans n.isLt (by decide)))).2.val ≠ 2142 ∧
        39 + (tagged (u8Of n.val (Nat.lt_trans n.isLt (by decide)))).2.val ≠ 2139 := by decide
    exact this ⟨r, by omega⟩
  exact pin3H_of_len_ne (by omega) (by omega)

private theorem shape_eq_tagged_all : ∀ n : Fin 28,
    shape n.val = some ([byte (tagged (u8Of n.val (Nat.lt_trans n.isLt (by decide)))).1],
      (tagged (u8Of n.val (Nat.lt_trans n.isLt (by decide)))).2.val) := by decide

private theorem header_len_all : ∀ n : Fin 28,
    ([byte (tagged (u8Of n.val (Nat.lt_trans n.isLt (by decide)))).1] ++
      le32 (tagged (u8Of n.val (Nat.lt_trans n.isLt (by decide)))).2.val).length = 5 := by decide

theorem frameBytes_eq_rowFrame {x claims : Bytes} {r : ℕ} (hr : r ≤ 27) {f : Bytes}
    (hf : frameBytes x claims r = some f) :
    let ru : U8 := u8Of r (by omega)
    validRecord ru (rowRecord x ru) ∧
    (r ≠ 4 → wordsOK ((rowRecord x ru).drop 5) (tagged ru).2.val) ∧
    f = rowFrame ru (rowRecord x ru) := by
  intro ru
  have hsh : shape r = some ([byte (tagged ru).1], (tagged ru).2.val) := shape_eq_tagged_all ⟨r, by omega⟩
  unfold frameBytes at hf
  rw [hsh] at hf
  simp only [Option.bind_eq_bind, Option.bind_some] at hf
  by_cases hcond :
      (r ≤ 27 → slice x (recordOffset r) 5 = [byte (tagged ru).1] ++ le32 (tagged ru).2.val) ∧
      (Sequential.pieces x claims r (tagged ru).2.val).length = (tagged ru).2.val ∧
      (r ≠ 4 → if r = 33 then wordsOK ((Sequential.pieces x claims r (tagged ru).2.val).drop 32) 240
               else wordsOK (Sequential.pieces x claims r (tagged ru).2.val) (tagged ru).2.val)
  · rw [ite_eq_left hcond] at hf
    have hfeq := Option.some.inj hf
    have hhdr := hcond.1 hr
    have hlen_p := hcond.2.1
    have hru_val : ru.val = r := rfl
    have hrec_eq : rowRecord x ru = ([byte (tagged ru).1] ++ le32 (tagged ru).2.val) ++
        Sequential.pieces x claims r (tagged ru).2.val := by
      unfold rowRecord Sequential.pieces
      rw [ite_eq_left hr, ← hhdr, hru_val]
      exact (slice_append_adjacent x (recordOffset r) 5 (tagged ru).2.val).symm
    have hhdr_len : ([byte (tagged ru).1] ++ le32 (tagged ru).2.val).length = 5 := header_len_all ⟨r, by omega⟩
    have hdrop : (rowRecord x ru).drop 5 = Sequential.pieces x claims r (tagged ru).2.val := by
      rw [hrec_eq, List.drop_append_of_le_length hhdr_len.ge, ← hhdr_len, List.drop_length, List.nil_append]
    have hval : validRecord ru (rowRecord x ru) := by
      refine ⟨?_, ?_⟩
      · rw [hrec_eq, List.length_append, hhdr_len, hlen_p]
      · rw [hrec_eq, List.take_append_of_le_length hhdr_len.ge, List.take_of_length_le hhdr_len.le]
        rfl
    refine ⟨hval, fun hne4 => ?_, ?_⟩
    · rw [hdrop]
      have hw := hcond.2.2 hne4
      rwa [ite_eq_right (by omega : r ≠ 33)] at hw
    · rw [← hfeq, rowFrame, hrec_eq]
      simp only [List.append_assoc]
      rfl
  · rw [ite_eq_right hcond] at hf; cases hf

/-- Under `TraceSound (pin3H H) t`, `parseProof`'s first 27 steps (`List.range 27`) deterministically
track `semState H x pubBytes` and match `absorbed t (script log) r` for every `r ≤ 27`. -/
theorem parseProof_semState {Q : ℕ} {H : Bytes → Block} {t : Exchange.Trace}
    (ht : TraceSound (pin3H H) t) (ord : OrderedStates t Q)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {x claims pubBytes : Bytes} {stops : Stops} {z : RO.Digest}
    (ok : parseProof t (script log) (Pin3Wire.swapMagic x) claims stops pubBytes = some z) :
    (∀ r : ℕ, (hr : r < 27) →
      let ru : U8 := u8Of r (by omega)
      validRecord ru (rowRecord x ru) ∧
      (r ≠ 4 → wordsOK ((rowRecord x ru).drop 5) (tagged ru).2.val) ∧
      absorbed t (script log) r = value (H (rowKey (semState H x pubBytes r) x ru))) ∧
    (validRecord 27#u8 (rowRecord x 27#u8) ∧
      wordsOK ((rowRecord x 27#u8).drop 5) 2400 ∧
      absorbed t (script log) 27 = value (H (rowKey (semState H x pubBytes 27) x 27#u8)) ∧
      ∃ st28, Sequential.step t (script log) (Pin3Wire.swapMagic x) claims stops
          (value (semState H x pubBytes 27)) 27 = some st28 ∧
        (List.range' 30 6 ++ List.range' 49 7).foldlM
          (Sequential.step t (script log) (Pin3Wire.swapMagic x) claims stops) st28 = some z) := by
  have hhdr := parseProof_header ok
  have hlen_x : x.length = 65372 := by
    have := hhdr.2.1; rwa [Pin3Wire.swapMagic_length] at this
  have hroot_len : (slice x 16 32).length = 32 := slice_length_le x 16 32 (by omega)
  have hparse := ok
  unfold parseProof at hparse
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hparse
  obtain ⟨_, _, _, _, init, hinit, hfold⟩ := hparse
  have hinit_eq : init = value (semState H x pubBytes 0) := by
    have h1 := ht.lookup hinit
    rw [Pin3Wire.swapMagic_slice_ge7 x 16 32 (by decide)] at h1
    simp only [pin3H, Function.comp_apply,
      Pin3Wire.swapHeader_pin2Initial pubBytes (slice x 16 32) hhdr.1 hroot_len] at h1
    exact h1
  subst hinit_eq
  have hrows_split : rows = List.range 27 ++ (27 :: (List.range' 30 6 ++ List.range' 49 7)) := by decide
  rw [hrows_split, List.foldlM_append] at hfold
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, List.foldlM_cons] at hfold
  obtain ⟨d27_in, hfold27, st28, hstep27, hrest⟩ := hfold
  have hprefix : ∀ (n : ℕ) (hn : n ≤ 27),
      (List.range n).foldlM (Sequential.step t (script log) (Pin3Wire.swapMagic x) claims stops)
        (value (semState H x pubBytes 0)) = some (value (semState H x pubBytes n)) ∧
      ∀ r : ℕ, (hr : r < n) →
        let ru : U8 := u8Of r (by omega)
        validRecord ru (rowRecord x ru) ∧
        (r ≠ 4 → wordsOK ((rowRecord x ru).drop 5) (tagged ru).2.val) ∧
        absorbed t (script log) r = value (H (rowKey (semState H x pubBytes r) x ru)) := by
    intro n hn
    induction n with
    | zero => exact ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨hfk, hark⟩ := ih (by omega)
      have hsub : List.range 27 = List.range k ++ (k :: List.range' (k + 1) (26 - k)) := by
        have : ∀ idx : Fin 27, List.range 27 = List.range idx.val ++ (idx.val :: List.range' (idx.val + 1) (26 - idx.val)) := by
          decide
        exact this ⟨k, by omega⟩
      have hfold_k := hfold27
      rw [hsub, List.foldlM_append, hfk] at hfold_k
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, Option.bind_eq_some_iff] at hfold_k
      obtain ⟨uk, hstepk, _⟩ := hfold_k
      obtain ⟨fk, hfk_fr, hink, _, huk⟩ :=
        step_ordinary_traceSound ht (by omega : k ≠ 27) (by omega : k ≠ 34) hstepk
      obtain ⟨hv, hw, hfeq⟩ := frameBytes_eq_rowFrame (by omega : k ≤ 27) hfk_fr
      rw [rowRecord_swapMagic x k (by omega)] at hv hw hfeq
      have hkey : octets (value (semState H x pubBytes k)) ++ fk =
          rowKey (semState H x pubBytes k) x (u8Of k (by omega)) := by
        rw [hfeq, rowKey]
      have hpin_rk : pin3H H (rowKey (semState H x pubBytes k) x (u8Of k (by omega))) =
          H (rowKey (semState H x pubBytes k) x (u8Of k (by omega))) :=
        pin3H_rowKey H _ x k (by omega) hv.1
      have huk_eq : uk = value (semState H x pubBytes (k + 1)) := by
        rw [huk, hkey, pin3H_suffix, hpin_rk]
        conv_rhs => unfold semState
        rw [dite_eq_left (by omega : k < 27)]
      have hab_k : absorbed t (script log) k =
          value (H (rowKey (semState H x pubBytes k) x (u8Of k (by omega)))) := by
        unfold absorbed absorbPos
        rw [ht.output_eq ord.size, hink, hkey, hpin_rk]
      refine ⟨?_, fun r hr => ?_⟩
      · rw [List.range_succ, List.foldlM_append, hfk]
        simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
          Option.pure_def, hstepk, huk_eq]
      · by_cases hlt : r < k
        · exact hark r hlt
        · have heq : r = k := by omega
          subst heq
          exact ⟨hv, hw, hab_k⟩
  obtain ⟨h27_fold, h0_26⟩ := hprefix 27 le_rfl
  rw [h27_fold, Option.some.injEq] at hfold27
  subst d27_in
  obtain ⟨f27, _, hf27, hin27, _, _⟩ :=
    absorbedBefore t (script log) (Pin3Wire.swapMagic x) claims stops hstep27
  obtain ⟨hv27, hw27, hf27_eq⟩ := frameBytes_eq_rowFrame (by decide : 27 ≤ 27) hf27
  rw [rowRecord_swapMagic x 27 (by decide)] at hv27 hw27 hf27_eq
  have hkey27 : octets (value (semState H x pubBytes 27)) ++ f27 =
      rowKey (semState H x pubBytes 27) x 27#u8 := by
    rw [hf27_eq, rowKey]; rfl
  have hab27 : absorbed t (script log) 27 = value (H (rowKey (semState H x pubBytes 27) x 27#u8)) := by
    unfold absorbed absorbPos
    rw [ht.output_eq ord.size, hin27, hkey27]
    exact congrArg value (pin3H_rowKey H _ x 27 (by decide) hv27.1)
  exact ⟨h0_26, hv27, hw27 (by decide), hab27, st28, hstep27, hrest⟩

/-- Total reverse evaluation of `read_rows`: under `parseProof` + `TraceSound (pin3H H) t`, `read_rows`
returns `Result.ok (.Ok (5619#usize, semState H x pubBytes 27, sum), wide, alpha)` with exact
canonical coin arrays matching `Online.attempt`'s `.copy`, `.theta`, `.equality`, `.mu`, `.eta`,
and `.masked` coins, and exact running-sum value `IOP.Sequential.running ... 10`. -/
theorem read_rows_total {Q : ℕ} (H : Bytes → Block) (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin3H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {x claims pubBytes : Bytes} {stops : Stops} {z : RO.Digest}
    (ok : parseProof t (script log) (Pin3Wire.swapMagic x) claims stops pubBytes = some z)
    (ord : OrderedStates t Q)
    (semSlice : Slice U8) (len : semSlice.val.length = 8024) (wire : bytes semSlice.val = slice x 16 8024)
    (s : SolanaDigest) :
    ∃ (sum : Quintic) (wide : Samples17) (alpha : Samples10),
      read_rows sha semSlice s (semState H x pubBytes 0)
          (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO) =
        Result.ok (.Ok (5619#usize, semState H x pubBytes 27, sum), wide, alpha) ∧
      CanonF sum ∧
      absF sum = IOP.Sequential.running
        (fun j : Fin 10 => sem (Sequential.pieces x claims (17 + j.val) 540))
        (fun j : Fin 10 => absF (alpha.val[j.val]?.getD Quintic.ZERO))
        (readF (Sequential.pieces x claims 16 20) 0) 10 ∧
      (∀ r : ℕ, (hr : r < 27) →
        let d := H (rowKey (semState H x pubBytes r) x (u8Of r (by omega)))
        (r < 17 → ∃ q, wide.val[wideSlot r]? = some q ∧ CanonF q ∧
          absF q = RO.reduce bF (value (H (suffix d 1)))) ∧
        (17 ≤ r → ∃ q, alpha.val[r - 17]? = some q ∧ CanonF q ∧
          absF q = RO.reduce bF (value (H (suffix d 1))))) := by
  obtain ⟨h0_26, _⟩ := parseProof_semState ht ord ok
  have hloop : ∀ (n : ℕ) (i : U8) (w : Samples17) (a : Samples10) (v : Quintic) (cursor : Usize)
      (hsum : i.val + n = 27) (hcur : 16 + cursor.val = recordOffset i.val),
      (17 ≤ i.val → CanonF v ∧
        absF v = IOP.Sequential.running
          (fun j : Fin 10 => sem (Sequential.pieces x claims (17 + j.val) 540))
          (fun j : Fin 10 => absF (a.val[j.val]?.getD Quintic.ZERO))
          (readF (Sequential.pieces x claims 16 20) 0) (i.val - 17)) →
      (∀ r : ℕ, (hr : r < i.val) →
        let d := H (rowKey (semState H x pubBytes r) x (u8Of r (by omega)))
        (r < 17 → ∃ q, w.val[wideSlot r]? = some q ∧ CanonF q ∧
          absF q = RO.reduce bF (value (H (suffix d 1)))) ∧
        (17 ≤ r → ∃ q, a.val[r - 17]? = some q ∧ CanonF q ∧
          absF q = RO.reduce bF (value (H (suffix d 1))))) →
      ∃ (sum : Quintic) (wOut : Samples17) (aOut : Samples10),
        read_rows_loop sha (rowRange i) semSlice s (semState H x pubBytes i.val) w a v cursor =
          Result.ok (semState H x pubBytes 27, wOut, aOut, sum, 5619#usize, none) ∧
        CanonF sum ∧
        absF sum = IOP.Sequential.running
          (fun j : Fin 10 => sem (Sequential.pieces x claims (17 + j.val) 540))
          (fun j : Fin 10 => absF (aOut.val[j.val]?.getD Quintic.ZERO))
          (readF (Sequential.pieces x claims 16 20) 0) 10 ∧
        (∀ r : ℕ, (hr : r < 27) →
          let d := H (rowKey (semState H x pubBytes r) x (u8Of r (by omega)))
          (r < 17 → ∃ q, wOut.val[wideSlot r]? = some q ∧ CanonF q ∧
            absF q = RO.reduce bF (value (H (suffix d 1)))) ∧
          (17 ≤ r → ∃ q, aOut.val[r - 17]? = some q ∧ CanonF q ∧
            absF q = RO.reduce bF (value (H (suffix d 1))))) := by
    intro n
    induction n with
    | zero =>
      intro i w a v cursor hsum hcur hv hpre
      have hi27 : i = 27#u8 := UScalar.val_eq_imp _ _ hsum
      subst i
      have hc5619 : cursor = 5619#usize := UScalar.val_eq_imp _ _ (by
        have hcur' : 16 + cursor.val = recordOffset 27 := hcur
        have h27off : recordOffset 27 = 5635 := by decide
        change cursor.val = 5619
        omega)
      subst cursor
      obtain ⟨cv, vv⟩ := hv (by decide)
      refine ⟨v, w, a, ?_, cv, vv, fun r hr => hpre r hr⟩
      unfold read_rows_loop; rw [loop]
      simp only [read_rows_loop.body, row_done, bind_ok, Aeneas.Std.uncurry]
      rfl
    | succ k ih =>
      intro i w a v cursor hsum hcur hv hpre
      have hilt : i.val < 27 := by omega
      obtain ⟨j, hjv, hnext⟩ := row_next i hilt
      obtain ⟨hvi, hwi, _⟩ := h0_26 i.val hilt
      have hiu : u8Of i.val (by omega) = i := UScalar.val_eq_imp _ _ rfl
      rw [hiu] at hvi hwi
      have hw16 : i.val = 16 → wordsOK ((rowRecord x i).drop 5) 20 := by
        intro heq
        have hw := hwi (by omega)
        have ht20 : (tagged i).2.val = 20 := by
          have : i = 16#u8 := UScalar.val_eq_imp _ _ heq
          subst this; rfl
        rwa [ht20] at hw
      have hw17 : 17 ≤ i.val → wordsOK ((rowRecord x i).drop 5) 540 ∧ CanonF v := by
        intro hge
        have hw := hwi (by omega)
        have ht540 : (tagged i).2.val = 540 := by
          unfold tagged
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          rfl
        rw [ht540] at hw
        exact ⟨hw, (hv hge).1⟩
      obtain ⟨pos1, sample, sum1, erow, hpos1, csample, vsample, hlt16, heq16, hge17⟩ :=
        read_row_total H h x claims i hilt semSlice cursor s (semState H x pubBytes i.val) v len wire hcur hvi hw16 hw17
      have hst_next : H (suffix (H (rowKey (semState H x pubBytes i.val) x i)) 2) =
          semState H x pubBytes j.val := by
        rw [hjv]
        conv_rhs => unfold semState
        rw [dite_eq_left hilt, hiu]
      have vsample_bF : absF sample = RO.reduce bF (value (H (suffix (H (rowKey (semState H x pubBytes i.val) x i)) 1))) := by
        rw [vsample, ← reduce_basis]
      -- Compute the array update `(w1, a1)` performed by `read_rows_loop.body`.
      have hstep_body : ∃ w1 a1,
          read_rows_loop.body sha semSlice s (rowRange i) (semState H x pubBytes i.val) w a v cursor =
            Result.ok (.cont (rowRange j, semState H x pubBytes j.val, w1, a1, sum1, pos1)) ∧
          (i.val < 17 → w1.val = w.val.set (wideSlot i.val) sample ∧ a1 = a) ∧
          (17 ≤ i.val → w1 = w ∧ a1.val = a.val.set (i.val - 17) sample) := by
        have hlow : 0#u8 ≤ i := by scalar_tac
        unfold read_rows_loop.body
        rw [hnext]
        simp only [Aeneas.Std.uncurry, erow, hst_next, hlow, ↓reduceIte, bind_ok, Aeneas.Std.lift]
        by_cases h3 : i.val ≤ 3
        · have h3u : i ≤ 3#u8 := h3
          rw [ite_eq_left h3u]
          have hidx : (Usize.wrapping_add 13#usize (UScalar.cast .Usize i)).val = 13 + i.val := by
            have hS : 17 < UScalar.size .Usize := UScalar.hSize 17#usize
            rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, U8.cast_Usize_val_eq,
              Nat.mod_eq_of_lt (by omega)]
          have hupd := array_update_eq w (Usize.wrapping_add 13#usize (UScalar.cast .Usize i)) sample
            (by change (Usize.wrapping_add 13#usize (UScalar.cast .Usize i)).val < 17; rw [hidx]; omega)
          rw [hupd, bind_ok]
          refine ⟨_, a, rfl, fun _ => ⟨?_, rfl⟩, fun h => by omega⟩
          simp [Aeneas.Std.Array.set, hidx, wideSlot, h3]
        · have h3u : ¬ (i ≤ 3#u8) := h3
          rw [ite_eq_right h3u]
          by_cases h4 : i.val = 4
          · have h4u : i = 4#u8 := UScalar.eq_of_val_eq h4
            subst h4u
            have hupd := array_update_eq w 12#usize sample (by decide)
            refine ⟨Aeneas.Std.Array.set w 12#usize sample, a, ?_, fun _ => ⟨?_, rfl⟩, fun h => by omega⟩
            · split
              · rw [hupd, bind_ok]
              · contradiction
            · simp [Aeneas.Std.Array.set, wideSlot]
          · have h5 : 5#u8 ≤ i := by show 5 ≤ i.val; omega
            have hS8 : UScalar.size UScalarTy.U8 = 256 := by rw [UScalar.size_def]; rfl
            by_cases h16 : i.val ≤ 16
            · have h16u : i ≤ 16#u8 := h16
              have hsub : (U8.wrapping_sub i 5#u8).val = i.val - 5 := by
                rw [U8.wrapping_sub_val_eq, UScalar.ofNatCore_val_eq, hS8,
                  show i.val + (256 - 5) = (i.val - 5) + 256 by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              have hidx : (UScalar.cast .Usize (U8.wrapping_sub i 5#u8)).val = i.val - 5 := by
                rw [U8.cast_Usize_val_eq, hsub]
              have hupd := array_update_eq w (UScalar.cast .Usize (U8.wrapping_sub i 5#u8)) sample
                (by change (UScalar.cast .Usize (U8.wrapping_sub i 5#u8)).val < 17; rw [hidx]; omega)
              refine ⟨Aeneas.Std.Array.set w (UScalar.cast .Usize (U8.wrapping_sub i 5#u8)) sample, a,
                ?_, fun _ => ⟨?_, rfl⟩, fun h => by omega⟩
              · split
                · exact absurd rfl h4
                · rw [ite_eq_left h5, ite_eq_left h16u, hupd, bind_ok]
              · simp [Aeneas.Std.Array.set, hidx, wideSlot, h3, h4]
            · have h16u : ¬ (i ≤ 16#u8) := h16
              have hsub : (U8.wrapping_sub i 17#u8).val = i.val - 17 := by
                rw [U8.wrapping_sub_val_eq, UScalar.ofNatCore_val_eq, hS8,
                  show i.val + (256 - 17) = (i.val - 17) + 256 by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              have hidx : (UScalar.cast .Usize (U8.wrapping_sub i 17#u8)).val = i.val - 17 := by
                rw [U8.cast_Usize_val_eq, hsub]
              have hupd := array_update_eq a (UScalar.cast .Usize (U8.wrapping_sub i 17#u8)) sample
                (by change (UScalar.cast .Usize (U8.wrapping_sub i 17#u8)).val < 10; rw [hidx]; omega)
              refine ⟨w, Aeneas.Std.Array.set a (UScalar.cast .Usize (U8.wrapping_sub i 17#u8)) sample,
                ?_, fun h => by omega, fun _ => ⟨rfl, ?_⟩⟩
              · split
                · exact absurd rfl h4
                · rw [ite_eq_left h5, ite_eq_right h16u, hupd, bind_ok]
              · simp [Aeneas.Std.Array.set, hidx]
      obtain ⟨w1, a1, hbody, hw1_lt, hw1_ge⟩ := hstep_body
      have hcur_j : 16 + pos1.val = recordOffset j.val := by rw [hjv]; exact hpos1
      have hrunning_eq : ∀ (rCoin1 rCoin2 : Fin 10 → F) (m' : ℕ),
          (∀ idx : Fin 10, idx.val < m' → rCoin1 idx = rCoin2 idx) →
          IOP.Sequential.running (fun j : Fin 10 => sem (Sequential.pieces x claims (17 + j.val) 540))
            rCoin1 (readF (Sequential.pieces x claims 16 20) 0) m' =
          IOP.Sequential.running (fun j : Fin 10 => sem (Sequential.pieces x claims (17 + j.val) 540))
            rCoin2 (readF (Sequential.pieces x claims 16 20) 0) m' := by
        intro r1 r2 m' hagree
        induction m' with
        | zero => rfl
        | succ m' ihm =>
          unfold IOP.Sequential.running
          by_cases hlt : m' < 10
          · rw [dite_eq_left hlt, dite_eq_left hlt, ihm (fun idx h => hagree idx (by omega)),
              hagree ⟨m', hlt⟩ (Nat.lt_succ_self m')]
          · rw [dite_eq_right hlt, dite_eq_right hlt]
      have hv1 : 17 ≤ j.val → CanonF sum1 ∧
          absF sum1 = IOP.Sequential.running
            (fun j : Fin 10 => sem (Sequential.pieces x claims (17 + j.val) 540))
            (fun j : Fin 10 => absF (a1.val[j.val]?.getD Quintic.ZERO))
            (readF (Sequential.pieces x claims 16 20) 0) (j.val - 17) := by
        intro hj17
        by_cases hi16 : i.val = 16
        · have hsub0 : j.val - 17 = 0 := by omega
          rw [hsub0, IOP.Sequential.running]
          exact heq16 hi16
        · have hi17 : 17 ≤ i.val := by omega
          obtain ⟨cv_old, vv_old⟩ := hv hi17
          obtain ⟨csum1, vsum1⟩ := hge17 hi17
          obtain ⟨_, ha1_set⟩ := hw1_ge hi17
          refine ⟨csum1, ?_⟩
          have hstep_idx : j.val - 17 = (i.val - 17) + 1 := by omega
          rw [hstep_idx, IOP.Sequential.running, dite_eq_left (by omega : i.val - 17 < 10)]
          have ha1_self : a1.val[i.val - 17]? = some sample := by
            rw [ha1_set, List.getElem?_set_self (by rw [a.property]; simp; omega)]
          have hprev_eq : IOP.Sequential.running
              (fun j : Fin 10 => sem (Sequential.pieces x claims (17 + j.val) 540))
              (fun j : Fin 10 => absF (a.val[j.val]?.getD Quintic.ZERO))
              (readF (Sequential.pieces x claims 16 20) 0) (i.val - 17) =
            IOP.Sequential.running
              (fun j : Fin 10 => sem (Sequential.pieces x claims (17 + j.val) 540))
              (fun j : Fin 10 => absF (a1.val[j.val]?.getD Quintic.ZERO))
              (readF (Sequential.pieces x claims 16 20) 0) (i.val - 17) := by
            apply hrunning_eq
            intro idx hidx
            rw [ha1_set, List.getElem?_set_ne (by omega)]
          rw [vsum1, vv_old, hprev_eq, ha1_self, Option.getD_some]
          have hidx_add : 17 + (i.val - 17) = i.val := by omega
          simp only [hidx_add]
      have hpre1 : ∀ r : ℕ, (hr : r < j.val) →
          let d := H (rowKey (semState H x pubBytes r) x (u8Of r (by omega)))
          (r < 17 → ∃ q, w1.val[wideSlot r]? = some q ∧ CanonF q ∧
            absF q = RO.reduce bF (value (H (suffix d 1)))) ∧
          (17 ≤ r → ∃ q, a1.val[r - 17]? = some q ∧ CanonF q ∧
            absF q = RO.reduce bF (value (H (suffix d 1)))) := by
        intro r hr
        by_cases hlt : r < i.val
        · obtain ⟨hpr_lt, hpr_ge⟩ := hpre r hlt
          by_cases hi17 : i.val < 17
          · obtain ⟨hw1s, _⟩ := hw1_lt hi17
            refine ⟨fun hr17 => ?_, fun hr17 => by omega⟩
            obtain ⟨q, hq, cq, vq⟩ := hpr_lt hr17
            have hne_slot : wideSlot i.val ≠ wideSlot r := by
              unfold wideSlot
              split_ifs <;> omega
            exact ⟨q, by rw [hw1s, List.getElem?_set_ne hne_slot]; exact hq, cq, vq⟩
          · obtain ⟨hw1s, ha1s⟩ := hw1_ge (by omega)
            refine ⟨fun hr17 => by rw [hw1s]; exact hpr_lt hr17, fun hr17 => ?_⟩
            obtain ⟨q, hq, cq, vq⟩ := hpr_ge hr17
            exact ⟨q, by rw [ha1s, List.getElem?_set_ne (by omega)]; exact hq, cq, vq⟩
        · have heq : r = i.val := by omega
          subst heq
          by_cases hi17 : i.val < 17
          · obtain ⟨hw1s, _⟩ := hw1_lt hi17
            refine ⟨fun _ => ?_, fun h => by omega⟩
            have hslot_lt : wideSlot i.val < w.val.length := by
              rw [w.property]; simp only [UScalar.ofNatCore_val_eq]
              unfold wideSlot; split_ifs <;> omega
            exact ⟨sample, by rw [hw1s, List.getElem?_set_self hslot_lt], csample, by simpa [hiu] using vsample_bF⟩
          · obtain ⟨_, ha1s⟩ := hw1_ge (by omega)
            refine ⟨fun h => by omega, fun _ => ?_⟩
            have hslot_lt : i.val - 17 < a.val.length := by
              rw [a.property]; simp only [UScalar.ofNatCore_val_eq]; omega
            exact ⟨sample, by rw [ha1s, List.getElem?_set_self hslot_lt], csample, by simpa [hiu] using vsample_bF⟩
      obtain ⟨sumOut, wOut, aOut, erest, csum, vsum, hall⟩ := ih j w1 a1 sum1 pos1 (by omega) hcur_j hv1 hpre1
      refine ⟨sumOut, wOut, aOut, ?_, csum, vsum, hall⟩
      unfold read_rows_loop; rw [loop]
      simp only [hbody, bind_ok]
      exact erest
  obtain ⟨sumOut, wOut, aOut, eloop, csum, vsum, hall⟩ :=
    hloop 27 0#u8 (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
      Quintic.ZERO 32#usize (by decide) (by decide) (fun h => by simp at h) (fun r hr => by simp at hr)
  refine ⟨sumOut, wOut, aOut, ?_, csum, vsum, hall⟩
  have eloop' : read_rows_loop sha (rowRange 0#u8) semSlice s (semState H x pubBytes 0)
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
      Quintic.ZERO 32#usize = Result.ok (semState H x pubBytes 27, wOut, aOut, sumOut, 5619#usize, none) := eloop
  unfold read_rows
  rw [show ({ start := 0#u8, «end» := 27#u8 } : core.ops.range.Range U8) = rowRange 0#u8 from rfl,
    eloop', bind_ok]
  rfl

/-- Helper: computes the initial SHA-256 digest state in `read_state_f5_with_slices` for
`slices = none`, matching `semState H x data 0`. -/
theorem init_state_none_key {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (v : alloc.vec.Vec U8) (root : Slice U8) (x data : Bytes)
    (hdata : data = bytes v.val) (hlen : data.length = 2037)
    (hroot : bytes root.val = slice x 16 32) :
    let s0 := Array.to_slice (Array.make 1#usize [0#u8])
    let i2 := alloc.vec.Vec.len v
    let i3 := UScalar.cast .U32 i2
    let a := core.num.U32.to_le_bytes i3
    let s1 := Array.to_slice a
    let s2 := alloc.vec.Vec.deref v
    let s3 := Array.to_slice (Array.make 6#usize
      [r1_wire.DOMAIN, DOMAIN_TAG, s0, s1, s2, root])
    sha.digest s s3 = Result.ok (semState H x data 0) := by
  intro s0 i2 i3 a s1 s2 s3
  have hvlen : v.val.length = 2037 := by
    have h1 : (bytes v.val).length = 2037 := by rw [← hdata]; exact hlen
    simpa [bytes] using h1
  have hkey : keyBytes s3 = Pin3Wire.pin3Header ++ data ++ slice x 16 32 := by
    change keyBytes (publicParts v root) = _
    rw [public_key v root hvlen, hdata, hroot]
  rw [digest_call h s s3, hkey]
  rfl

/-- Helper: computes the initial SHA-256 digest state in `read_state_f5_with_slices` for
`slices = some cps`, matching `semState H x (supplied pub cps) 0`. -/
theorem init_state_some_cont {β : Type} {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (cps : CanonicalPublicSlices) (sizes : SliceSizes cps)
    (semSlice : Slice U8) (s : SolanaDigest) (x : Bytes)
    (len : semSlice.val.length = 8024) (wire : bytes semSlice.val = slice x 16 8024)
    (root : Slice U8) (hroot_idx : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) semSlice { «end» := 32#usize } = Result.ok root)
    (k : Block → Result β) :
    (do
      let i2 := Slice.len cps.pay_bytes
      let i3 ← lift (Std.Usize.wrapping_add 8#usize i2)
      let i4 ← lift (Std.Usize.wrapping_add i3 1#usize)
      let i5 ← lift (Std.Usize.wrapping_add i4 8#usize)
      let i6 ← lift (Std.Usize.wrapping_add i5 8#usize)
      let i7 := Slice.len cps.live_tree_bytes
      let i8 ← lift (Std.Usize.wrapping_add i6 i7)
      let i9 := Slice.len cps.afterstate_bytes
      let i10 ← lift (Std.Usize.wrapping_add i8 i9)
      let total_len ← lift (UScalar.cast .U32 i10)
      let hdr := Array.repeat 96#usize 0#u8
      let i11 := Slice.len r1_wire.DOMAIN
      let i12 ← lift (Std.Usize.wrapping_add 0#usize i11)
      let (s0, back0) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) hdr { start := 0#usize, «end» := i12 }
      let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 r1_wire.DOMAIN
      let i13 := Slice.len r1_wire.DOMAIN
      let hlen ← lift (Std.Usize.wrapping_add 0#usize i13)
      let hdr1 := back0 s1
      let i14 := Slice.len DOMAIN_TAG
      let i15 ← lift (Std.Usize.wrapping_add hlen i14)
      let (s2, back1) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) hdr1 { start := hlen, «end» := i15 }
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 DOMAIN_TAG
      let i16 := Slice.len DOMAIN_TAG
      let hlen1 ← lift (Std.Usize.wrapping_add hlen i16)
      let hdr2 := back1 s3
      let hdr3 ← Array.update hdr2 hlen1 0#u8
      let hlen2 ← lift (Std.Usize.wrapping_add hlen1 1#usize)
      let i17 ← lift (Std.Usize.wrapping_add hlen2 4#usize)
      let (s4, back2) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) hdr3 { start := hlen2, «end» := i17 }
      let a ← lift (core.num.U32.to_le_bytes total_len)
      let s5 ← lift (Array.to_slice a)
      let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
      let hlen3 ← lift (Std.Usize.wrapping_add hlen2 4#usize)
      let hdr4 := back2 s6
      let i18 ← lift (Std.Usize.wrapping_add hlen3 8#usize)
      let (s7, back3) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) hdr4 { start := hlen3, «end» := i18 }
      let s8 ← lift (Array.to_slice
        (Array.make 8#usize [65#u8, 83#u8, 70#u8, 50#u8, 52#u8, 86#u8, 48#u8, 49#u8]))
      let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
      let hlen4 ← lift (Std.Usize.wrapping_add hlen3 8#usize)
      let «meta» := Array.repeat 17#usize 0#u8
      let meta1 ← Array.update «meta» 0#usize pub.transition.output_lane
      let (s10, back4) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) meta1 { start := 1#usize, «end» := 9#usize }
      let a1 ← lift (core.num.U64.to_le_bytes pub.transition.checkpoint_sequence)
      let s11 ← lift (Array.to_slice a1)
      let s12 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s10 s11
      let meta2 := back4 s12
      let (s13, back5) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) meta2 { start := 9#usize, «end» := 17#usize }
      let a2 ← lift (core.num.U64.to_le_bytes pub.transition.live_snapshot.sequence)
      let s14 ← lift (Array.to_slice a2)
      let s15 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s13 s14
      let hdr5 := back3 s9
      let s16 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) hdr5 { «end» := hlen4 }
      let meta3 := back5 s15
      let s17 ← lift (Array.to_slice meta3)
      let s18 ← lift (Array.to_slice (Array.make 6#usize
        [s16, cps.pay_bytes, s17, cps.live_tree_bytes, cps.afterstate_bytes, root]))
      let state ← sha.digest s s18
      k state) = k (semState H x (supplied pub cps) 0) := by
  obtain ⟨ld, lt, dl, tl⟩ := domain_lengths
  have htot := total_length sizes
  unfold total at htot
  obtain ⟨u0, back0, eu0, ec0, rhdr1⟩ := write_prefix (Array.repeat 96#usize 0#u8) 0#usize 42#usize
    r1_wire.DOMAIN [] (by simp) (by simp [dl]) (by decide)
  obtain ⟨u1, back1, eu1, ec1, rhdr2⟩ := write_prefix (back0 r1_wire.DOMAIN) 42#usize 68#usize
    DOMAIN_TAG ([] ++ r1_wire.DOMAIN.val) rhdr1 (by simp [tl]) (by decide)
  obtain ⟨hdr3, ehdr3, rhdr3_set⟩ := set_byte (back1 DOMAIN_TAG) 68#usize 0#u8 (by decide)
  have rhdr3 : hdr3.val.take 69 = ([] ++ r1_wire.DOMAIN.val ++ DOMAIN_TAG.val) ++ [0#u8] :=
    wrote_byte rhdr2 ehdr3 (by decide)
  let sl2037 := Array.to_slice (core.num.U32.to_le_bytes 2037#u32)
  obtain ⟨u2, back2, eu2, ec2, rhdr4⟩ := write_prefix hdr3 69#usize 73#usize sl2037
    (([] ++ r1_wire.DOMAIN.val ++ DOMAIN_TAG.val) ++ [0#u8]) rhdr3 (by simp [sl2037]) (by decide)
  let slMagic := Array.to_slice (Array.make 8#usize [65#u8, 83#u8, 70#u8, 50#u8, 52#u8, 86#u8, 48#u8, 49#u8])
  obtain ⟨u3, back3, eu3, ec3, rhdr5⟩ := write_prefix (back2 sl2037) 73#usize 81#usize slMagic
    ((([] ++ r1_wire.DOMAIN.val ++ DOMAIN_TAG.val) ++ [0#u8]) ++ sl2037.val) rhdr4
    (by simp [slMagic]) (by decide)
  obtain ⟨meta1, emeta1, _⟩ := set_byte (Array.repeat 17#usize 0#u8) 0#usize pub.transition.output_lane (by decide)
  have rmeta1 : meta1.val.take 1 = [] ++ [pub.transition.output_lane] :=
    wrote_byte (p := []) (by simp) emeta1 (by decide)
  let slCk := Array.to_slice (core.num.U64.to_le_bytes pub.transition.checkpoint_sequence)
  obtain ⟨u4, back4, eu4, ec4, rmeta2⟩ := write_prefix meta1 1#usize 9#usize slCk
    ([] ++ [pub.transition.output_lane]) rmeta1 (by simp [slCk]) (by decide)
  let slSeq := Array.to_slice (core.num.U64.to_le_bytes pub.transition.live_snapshot.sequence)
  obtain ⟨u5, back5, eu5, ec5, rmeta3⟩ := write_prefix (back4 slCk) 9#usize 17#usize slSeq
    (([] ++ [pub.transition.output_lane]) ++ slCk.val) rmeta2 (by simp [slSeq]) (by decide)
  have ehdr_sl_ex : ∃ s16, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (back3 slMagic) { «end» := 81#usize } =
      Result.ok s16 ∧ s16.val = (back3 slMagic).val.take 81 := by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice, Slice.length, List.slice]
  obtain ⟨s16, es16, hs16⟩ := ehdr_sl_ex
  have hrmeta3 : (back5 slSeq).val = [pub.transition.output_lane] ++ slCk.val ++ slSeq.val := by
    have h : (back5 slSeq).val.take 17 = ([] ++ [pub.transition.output_lane]) ++ slCk.val ++ slSeq.val := rmeta3
    have hle : (back5 slSeq).val.length ≤ 17 := by rw [(back5 slSeq).property]; decide
    rw [List.take_of_length_le hle] at h
    simpa [List.nil_append, List.append_assoc] using h
  have rhdr5' : (back3 slMagic).val.take 81 =
      ((([] ++ r1_wire.DOMAIN.val ++ DOMAIN_TAG.val) ++ [0#u8]) ++ sl2037.val) ++ slMagic.val := rhdr5
  have hkey : keyBytes (Array.to_slice (Array.make 6#usize
      [s16, cps.pay_bytes, Array.to_slice (back5 slSeq), cps.live_tree_bytes, cps.afterstate_bytes, root])) =
      Pin3Wire.pin3Header ++ supplied pub cps ++ slice x 16 32 := by
    have hwb : bytes (core.num.U32.to_le_bytes 2037#u32).val = le32 2037 := word_bytes 2037#u32
    simp only [keyBytes, Array.val_to_slice, Array.make_val, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hs16, root_prefix semSlice root x wire len hroot_idx]
    rw [rhdr5', hrmeta3, ← domain_header, ← hwb]
    simp only [supplied, identifier, laneBytes, sl2037, slMagic, slCk, slSeq, Array.val_to_slice,
      Array.make_val, bytes, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc]
    rfl
  dsimp only [sl2037, slMagic, slCk, slSeq] at ec2 eu3 ec3 eu4 ec4 eu5 ec5 es16 hkey
  simp only [Aeneas.Std.lift, bind_ok, Aeneas.Std.uncurry, htot, ld, lt,
    usize_wrapping_add_eq 0#usize 42#usize 42#usize rfl,
    usize_wrapping_add_eq 42#usize 26#usize 68#usize rfl,
    usize_wrapping_add_eq 68#usize 1#usize 69#usize rfl,
    usize_wrapping_add_eq 69#usize 4#usize 73#usize rfl,
    usize_wrapping_add_eq 73#usize 8#usize 81#usize rfl,
    eu0, ec0, eu1, ec1, ehdr3, eu2, ec2, eu3, ec3, emeta1, eu4, ec4, eu5, ec5, es16]
  have hdig : sha.digest s (Array.to_slice (Array.make 6#usize
      [s16, cps.pay_bytes, Array.to_slice (back5 (Array.to_slice (core.num.U64.to_le_bytes pub.transition.live_snapshot.sequence))),
        cps.live_tree_bytes, cps.afterstate_bytes, root])) = Result.ok (semState H x (supplied pub cps) 0) := by
    rw [digest_call h, hkey]; rfl
  change (sha.digest s _ >>= k) = _
  rw [hdig, bind_tc_ok]

/-- Stage 1a reverse theorem: `read_state_f5_with_slices` succeeds and returns `(alpha, vals, last)`
matching `semState H x (publicBytes pay env) 27`, `r.w .masked`, and decoded row 27. -/
theorem read_state_f5_with_slices_rev {Q : ℕ} {D : Geometry M F G} {layout : Layout M F G Bytes}
    (H : Bytes → Block) (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin3H H) t)
    {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {x claims : Bytes} {stops : Stops} {z : RO.Digest}
    (hInput : InputBytesMatch pub o (publicBytes pay env))
    (hValid : StatementValid pub) (hStmt : StatementMatch pub pay.toStatement)
    (hRes120 : Reservation 120#usize) (hDrop : DropScratchRawOk) (hChunks : SliceAsChunks)
    (ord : OrderedStates t Q) (uniq : Uncontested bF t Q)
    (ok : parseProof t (script log) (Pin3Wire.swapMagic x) claims stops (publicBytes pay env) = some z)
    (semSlice : Slice U8) (len : semSlice.val.length = 8024) (wire : bytes semSlice.val = slice x 16 8024)
    (s : SolanaDigest)
    (hSem : let r := Online.attempt bF D (v2Packing D) t log success leaves
            let c := Sequential.claim D layout t r
            IOP.Chain (fun i => (c.messages.semantic i).val) (r.w .masked) c.messages.total
              (terminal D (Payment.Pin3.completeAir pay.toStatement D) m r.w c.messages.answers)) :
    let r := Online.attempt bF D (v2Packing D) t log success leaves
    ∃ (alpha : Samples10) (vals : alloc.vec.Vec Quintic),
      read_state_f5_with_slices sha pub o semSlice s =
        Result.ok (.Ok (alpha, vals, semState H x (publicBytes pay env) 27)) ∧
      (∀ j : Fin 10, ∃ q, alpha.val[j.val]? = some q ∧ CanonF q ∧ absF q = (r.w .masked : Fin 10 → F) j) ∧
      vals.val.length = 120 ∧
      (∀ k : Fin 120, ∃ q, vals.val[k.val]? = some q ∧ CanonF q ∧
        absF q = readF (slice x (recordOffset 27 + 5) 2400) k.val) := by
  intro r
  let c := Sequential.claim D layout t r
  have exec := Online.execution bF D (v2Packing D) t log success leaves
  obtain ⟨h0_26, hv27, hw27, hab27, _⟩ := parseProof_semState ht ord ok
  obtain ⟨sum, wide, alpha, erows, csum, vsum, hcoins⟩ :=
    read_rows_total H h ht ok ord semSlice len wire s
  -- Connect every coin in `alpha` and `wide` to `r.w` via `probe_ordinary_traceSound`.
  have halpha : ∀ j : Fin 10, ∃ q, alpha.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (r.w .masked : Fin 10 → F) j := by
    intro j
    obtain ⟨_, hq_ge⟩ := hcoins (17 + j.val) (by omega)
    obtain ⟨q, hq, cq, vq⟩ := hq_ge (by omega)
    have hab := (h0_26 (17 + j.val) (by omega)).2.2
    obtain ⟨u, hu, ru⟩ := exec.semanticWords j
    have hs : Single .masked := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_traceSound ht ord uniq ok hs j (0 : Fin 1) rfl hab
    rw [pin3H_suffix] at hp
    have eu := Option.some.inj (hu.symm.trans hp)
    subst eu
    refine ⟨q, by simpa using hq, cq, vq.trans ru⟩
  have hwide_eq : ∀ j : Fin 10, ∃ q, wide.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (r.w .equality : Fin 10 → F) j := by
    intro j
    obtain ⟨hq_lt, _⟩ := hcoins (5 + j.val) (by omega)
    obtain ⟨q, hq, cq, vq⟩ := hq_lt (by omega)
    have hab := (h0_26 (5 + j.val) (by omega)).2.2
    obtain ⟨u, hu, ru⟩ := exec.groups .equality (by decide) (by decide) j
    have hs : Single .equality := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_traceSound ht ord uniq ok hs j (0 : Fin 1) rfl hab
    rw [pin3H_suffix] at hp
    have eu := Option.some.inj (hu.symm.trans hp)
    subst eu
    have hidx : wideSlot (5 + j.val) = j.val := by
      unfold wideSlot; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [hidx] at hq
    exact ⟨q, hq, cq, vq.trans ru⟩
  have hwide_mu : ∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = r.w .mu := by
    obtain ⟨hq_lt, _⟩ := hcoins 15 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hq_lt (by decide)
    have hab := (h0_26 15 (by decide)).2.2
    obtain ⟨u, hu, ru⟩ := exec.groups .mu (by decide) (by decide) (0 : Fin 1)
    have hs : Single .mu := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_traceSound ht ord uniq ok hs (0 : Fin 1) (0 : Fin 1) rfl hab
    rw [pin3H_suffix] at hp
    have eu := Option.some.inj (hu.symm.trans hp)
    subst eu
    exact ⟨q, by simpa [wideSlot] using hq, cq, vq.trans ru⟩
  have hwide_eta : ∃ q, wide.val[11]? = some q ∧ CanonF q ∧ absF q = r.w .eta := by
    obtain ⟨hq_lt, _⟩ := hcoins 16 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hq_lt (by decide)
    have hab := (h0_26 16 (by decide)).2.2
    obtain ⟨u, hu, ru⟩ := exec.groups .eta (by decide) (by decide) (0 : Fin 1)
    have hs : Single .eta := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_traceSound ht ord uniq ok hs (0 : Fin 1) (0 : Fin 1) rfl hab
    rw [pin3H_suffix] at hp
    have eu := Option.some.inj (hu.symm.trans hp)
    subst eu
    exact ⟨q, by simpa [wideSlot] using hq, cq, vq.trans ru⟩
  have hwide_theta : ∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = r.w .theta := by
    obtain ⟨hq_lt, _⟩ := hcoins 4 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hq_lt (by decide)
    have hab := (h0_26 4 (by decide)).2.2
    obtain ⟨u, hu, ru⟩ := exec.groups .theta (by decide) (by decide) (0 : Fin 1)
    have hs : Single .theta := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_traceSound ht ord uniq ok hs (0 : Fin 1) (0 : Fin 1) rfl hab
    rw [pin3H_suffix] at hp
    have eu := Option.some.inj (hu.symm.trans hp)
    subst eu
    exact ⟨q, by simpa [wideSlot] using hq, cq, vq.trans ru⟩
  have hwide_copy : ∀ k : Fin 4, ∃ q, wide.val[13 + k.val]? = some q ∧ CanonF q ∧
      absF q = (v2Packing D .copy).symm (r.w .copy) k := by
    intro k
    obtain ⟨hq_lt, _⟩ := hcoins k.val (by omega)
    obtain ⟨q, hq, cq, vq⟩ := hq_lt (by omega)
    have hab := (h0_26 k.val (by omega)).2.2
    obtain ⟨u, hu, ru⟩ := exec.groups .copy (by decide) (by decide) k
    have hs : Single .copy := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_traceSound ht ord uniq ok hs k (0 : Fin 1) rfl hab
    rw [pin3H_suffix] at hp
    have eu := Option.some.inj (hu.symm.trans hp)
    subst eu
    have hidx : wideSlot k.val = 13 + k.val := by unfold wideSlot; rw [ite_eq_left (by omega)]
    rw [hidx] at hq
    exact ⟨q, hq, cq, vq.trans ru⟩
  -- Row 27 tail, record parsing, and 120-element decoding (using explicit `Reservation 120#usize`)
  obtain ⟨tail, etail, _⟩ := padding_tail semSlice 5619#usize (by simp [len])
  have htail_bytes : bytes tail.val = rowRecord x 27#u8 := tail_record x semSlice tail len wire etail
  obtain ⟨data27, vals, eparse27, edec27, hdec120⟩ :=
    (record_decoder hRes120 tail).mpr (by rw [htail_bytes]; exact ⟨hv27, hw27⟩)
  have hdata27_bytes : bytes data27.val = slice x (recordOffset 27 + 5) 2400 := by
    have hp := parse_tagged 27#u8 (by decide) tail
    rw [htail_bytes, ite_eq_left hv27] at hp
    obtain ⟨d', ed', hd'⟩ := hp
    rw [eparse27, Result.ok.injEq, core.result.Result.Ok.injEq] at ed'
    subst ed'
    rw [hd', bytes, List.map_drop, ← bytes, htail_bytes]
    unfold rowRecord
    have ht2400 : (tagged 27#u8).2.val = 2400 := rfl
    change (slice x (recordOffset 27) (5 + (tagged 27#u8).2.val)).drop 5 = slice x (recordOffset 27 + 5) 2400
    rw [ht2400, slice_drop_eq x (recordOffset 27) (5 + 2400) 5]
  have hb27 : (packet D t r).body .ood 0 = slice x (recordOffset 27 + 5) 2400 := by
    have h := boundBody t (script log) (Pin3Wire.swapMagic x) claims stops (publicBytes pay env) z ok 27 [3] 2400
      (by decide) rfl (by decide)
    change bodies t (script log) .ood 0 = _
    rw [Pin3Wire.pieces_swapMagic] at h
    simpa [stageOf, Sequential.pieces] using h
  have hvals_at : ∀ (k : Fin 4) (col : Fin 30),
      ∃ q, vals.val[30 * k.val + col.val]? = some q ∧ CanonF q ∧
        absF q = c.messages.answers (Fin.castLE (by decide : 4 ≤ 7) k) col := by
    intro k col
    obtain ⟨q, hq, cq, vq⟩ := hdec120.2 (30 * k.val + col.val) (by omega)
    refine ⟨q, hq, cq, ?_⟩
    rw [vq, hdata27_bytes]
    simp only [c, Sequential.claim, Sequential.messages, readAnswers, Fin.val_castLE,
      ite_eq_left k.isLt, ← hb27]
    rfl
  -- Slice first 90 elements into 3 chunks of 30 (`hChunks : SliceAsChunks`)
  have h90 : Usize.wrapping_mul 3#usize COLS = 90#usize := by
    rw [COLS]; exact wrapping_product 3#usize 30#usize 90#usize rfl
  have es4_ex : ∃ s4 : Slice Quintic,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Quintic) vals
        { «end» := Usize.wrapping_mul 3#usize COLS } = Result.ok s4 ∧
      s4.val = vals.val.take 90 := by
    rw [h90]
    have hle90 : (90#usize).val ≤ vals.slice.val.length := by
      rw [show vals.slice.val = vals.val from rfl, hdec120.1]; decide
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Slice.length, hle90, ↓reduceIte]
    exact ⟨_, rfl, by simp [Slice.from_val, List.slice]; rfl⟩
  obtain ⟨s4, es4, hs4_val⟩ := es4_ex
  have hs4_len : s4.val.length = 90 := by rw [hs4_val, List.length_take, hdec120.1]; decide
  obtain ⟨s5, rem_s, ech, _, hs5_len, hs5_at⟩ := hChunks s4 hs4_len
  have htry : ∃ claims3 : Array (Array Quintic 30#usize) 3#usize,
      core.array.TryFromSharedArraySlice.try_from 3#usize s5 = Result.ok (.Ok claims3) ∧
      claims3.val = s5.val := by
    have hlen3 : s5.len = 3#usize := UScalar.eq_of_val_eq (by simpa [Slice.len] using hs5_len)
    refine ⟨Array.from s5.val (by simpa [Slice.len] using hs5_len), ?_, by simp⟩
    unfold core.array.TryFromSharedArraySlice.try_from
    rw [dite_eq_left hlen3]
  obtain ⟨claims3, etry, hclaims3_val⟩ := htry
  have hclaims_at : ∀ (k : Fin 3) (col : Fin 30),
      ∃ row q, claims3.val[k.val]? = some row ∧ row.val[col.val]? = some q ∧ CanonF q ∧
        absF q = c.messages.answers (Fin.castLE (by decide : 4 ≤ 7) ⟨k.val, by omega⟩) col := by
    intro k col
    obtain ⟨row, hrow, hrow_val⟩ := hs5_at k
    obtain ⟨q, hq, cq, vq⟩ := hvals_at ⟨k.val, by omega⟩ col
    refine ⟨row, q, by rw [hclaims3_val]; exact hrow, ?_, cq, vq⟩
    rw [hrow_val, hs4_val, List.getElem?_take_of_lt col.isLt, List.getElem?_drop,
      List.getElem?_take_of_lt (by omega)]
    exact hq
  -- Call `terminal_f5w24_total`
  obtain ⟨q0, hq0, cq0, vq0⟩ := hwide_copy 0
  obtain ⟨q1, hq1, cq1, vq1⟩ := hwide_copy 1
  obtain ⟨q2, hq2, cq2, vq2⟩ := hwide_copy 2
  obtain ⟨q3, hq3, cq3, vq3⟩ := hwide_copy 3
  have hcopy_unpack :
      ((v2Packing D .copy).symm (r.w .copy) (0 : Fin 4)) = (r.w .copy : Challenges F).1.1 ∧
      ((v2Packing D .copy).symm (r.w .copy) (1 : Fin 4)) = (r.w .copy : Challenges F).1.2 ∧
      ((v2Packing D .copy).symm (r.w .copy) (2 : Fin 4)) = (r.w .copy : Challenges F).2.1 ∧
      ((v2Packing D .copy).symm (r.w .copy) (3 : Fin 4)) = (r.w .copy : Challenges F).2.2 := by
    rcases (r.w .copy : Challenges F) with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨val5, eterm, cval5, vval5⟩ := terminal_f5w24_total pub pay hValid hStmt hDrop
    claims3 alpha wide (r.w .copy) (r.w .theta) (r.w .equality) (r.w .mu) (r.w .masked)
    (fun i => c.messages.answers (Fin.castLE (by decide : 4 ≤ 7) i))
    hclaims_at halpha hwide_eq hwide_mu hwide_theta
    ⟨q0, q1, q2, q3, hq0, cq0, vq0.trans hcopy_unpack.1, hq1, cq1, vq1.trans hcopy_unpack.2.1,
      hq2, cq2, vq2.trans hcopy_unpack.2.2.1, hq3, cq3, vq3.trans hcopy_unpack.2.2.2⟩
  -- Compute `mask + eta * val5` and prove it equals `sum` via `hSem` + `absF_injective`!
  obtain ⟨qmask, hqmask, cmask, vmask⟩ := hvals_at 3 29
  obtain ⟨qeta, hqeta, ceta, veta⟩ := hwide_eta
  have h119 : Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize = 119#usize := by
    rw [h90]
    exact usize_wrapping_add_eq 90#usize 29#usize 119#usize rfl
  have emask : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) vals
      (Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize) = Result.ok qmask := by
    rw [h119]
    exact vec_idx_eq vals 119#usize hqmask
  have eeta : Array.index_usize wide 11#usize = Result.ok qeta :=
    array_index_of_getElem? wide 11#usize hqeta
  obtain ⟨qmul, emul, cmul, vmul⟩ := f_mul qeta val5 ceta cval5
  obtain ⟨qadd, eadd, cadd, vadd⟩ := f_add qmask qmul cmask cmul
  have hsum_eq_running : absF sum =
      IOP.Sequential.running (fun j : Fin 10 => sem ((packet D t r).body .masked j.val))
        (r.w .masked) c.messages.total 10 := by
    have hbody_sem (j : Fin 10) : (packet D t r).body .masked j.val =
        Sequential.pieces x claims (17 + j.val) 540 := by
      have h := boundBody t (script log) (Pin3Wire.swapMagic x) claims stops (publicBytes pay env) z ok (17 + j.val)
        [2] 540 (by simp [rows]; left; omega)
        (by
          have : ∀ k : Fin 10, shape (17 + k.val) = some ([2], 540) := by decide
          exact this j)
        (by
          have : ∀ k : Fin 10, (stageOf (17 + k.val)).1 = .masked ∧ (stageOf (17 + k.val)).2 = k.val := by decide
          rw [(this j).1, (this j).2]; exact j.isLt)
      have hst : stageOf (17 + j.val) = (.masked, j.val) := by
        have : ∀ k : Fin 10, stageOf (17 + k.val) = (.masked, k.val) := by decide
        exact this j
      rw [hst, Pin3Wire.pieces_swapMagic] at h
      exact h
    have hbody_tot : c.messages.total = readF (Sequential.pieces x claims 16 20) 0 := by
      have h := boundBody t (script log) (Pin3Wire.swapMagic x) claims stops (publicBytes pay env) z ok 16 [2] 20
        (by decide) rfl (by decide)
      have hst16 : stageOf 16 = (.eta, 0) := rfl
      rw [hst16, Pin3Wire.pieces_swapMagic] at h
      change readF (bodies t (script log) .eta 0) 0 = _
      rw [h]
    have halpha_eq : (fun j : Fin 10 => absF (alpha.val[j.val]?.getD Quintic.ZERO)) = r.w .masked := by
      funext j
      obtain ⟨q, hq, _, vq⟩ := halpha j
      rw [hq, Option.getD_some, vq]
    rw [vsum, halpha_eq, hbody_tot]
    exact congrArg (fun f => IOP.Sequential.running f (r.w .masked) _ 10)
      (funext fun j => congrArg sem (hbody_sem j).symm)
  have hchain_eq : IOP.Sequential.running (fun j : Fin 10 => sem ((packet D t r).body .masked j.val))
      (r.w .masked) c.messages.total 10 =
      terminal D (Payment.Pin3.completeAir pay.toStatement D) m r.w c.messages.answers := by
    have hbd := (IOP.Sequential.boundaries
      (fun j : Fin 10 => sem ((packet D t r).body .masked j.val)) (r.w .masked) c.messages.total).last
    exact hbd.symm.trans hSem.last
  have hqadd_eq : absF qadd = terminal D (Payment.Pin3.completeAir pay.toStatement D) m r.w c.messages.answers := by
    rw [vadd, vmul, vmask, veta, vval5]
    simp only [terminal, Payment.Pin3.completeAir, Payment.Pin3.terminalAt]
  have hsum_eq : sum = qadd := absF_injective csum cadd (hsum_eq_running.trans (hchain_eq.trans hqadd_eq.symm))
  have hne_false : core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic sum qadd =
      Result.ok false := by rw [hsum_eq]; exact quintic_ne_false qadd
  -- Extract `root` slice of `semSlice` (`[0..32)`)
  have eroot : ∃ root : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) semSlice
        { «end» := 32#usize } = Result.ok root ∧
      bytes root.val = slice x 16 32 := by
    have hroot_ok : ∃ root : Slice U8,
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) semSlice
          { «end» := 32#usize } = Result.ok root ∧ root.val = semSlice.val.take 32 := by
      simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
        Slice.length, len, List.slice]
    obtain ⟨root, hri, hrv⟩ := hroot_ok
    exact ⟨root, hri, root_prefix semSlice root x wire len hri⟩
  obtain ⟨root, hroot_idx, hroot_bytes⟩ := eroot
  have hsem_len : Slice.len semSlice = 8024#usize := UScalar.val_eq_imp _ _ len
  have hsize_sem : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  have hdata_len : (publicBytes pay env).length = 2037 := (parseProof_header ok).1
  refine ⟨alpha, vals, ?_, halpha, hdec120.1, fun k => ?_⟩
  · unfold read_state_f5_with_slices
    simp only [hsem_len, hsize_sem, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hroot_idx]
    cases o with
    | none =>
      obtain ⟨v, ev, hvbytes⟩ := hInput
      have hinit_call := init_state_none_key h s v root x (publicBytes pay env) hvbytes hdata_len hroot_bytes
      simp only [ev, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, Aeneas.Std.lift, Aeneas.Std.uncurry]
      change (sha.digest s _ >>= _) = _
      rw [hinit_call, bind_tc_ok]
      simp only [erows, etail, eparse27, edec27, es4, ech, etry, eterm, emask, eeta, emul, eadd,
        hne_false, Bool.false_eq_true, ↓reduceIte, bind_ok, Aeneas.Std.uncurry]
    | some cps =>
      obtain ⟨hsizes, hsup⟩ := hInput
      refine (init_state_some_cont h pub cps hsizes semSlice s x len wire root hroot_idx _).trans ?_
      rw [← hsup]
      simp only [erows, core.result.Result.Insts.CoreOpsTry.branch, etail, eparse27, edec27,
        es4, ech, etry, core.result.Result.map_err, eterm, emask, eeta, emul, eadd, hne_false,
        Bool.false_eq_true, ↓reduceIte, bind_ok, Aeneas.Std.lift, Aeneas.Std.uncurry]
  · obtain ⟨q, hq, cq, vq⟩ := hdec120.2 k.val k.isLt
    exact ⟨q, hq, cq, vq.trans (congrArg (fun bs => readF bs k.val) hdata27_bytes)⟩

#print axioms absG_injective
#print axioms quintic_ne_false
#print axioms probe_ordinary_traceSound
#print axioms probe_fold_traceSound
#print axioms probe_affine_traceSound
#print axioms wide_round_f5_total
#print axioms read_row_total
#print axioms evaluate_pair_with_selectors_24_total
#print axioms terminal_f5w24_total
#print axioms read_rows_total
#print axioms read_state_f5_with_slices_rev
end
end V2.Refine.Rev
