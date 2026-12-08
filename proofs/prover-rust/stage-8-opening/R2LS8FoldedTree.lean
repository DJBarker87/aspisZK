import PlatformWord
import R2LS8FoldedEval
import R2LStages8

/-!
# Stage 8 Folded Leaf Bytes, Private Salts, and Folded Tree All-Levels Spec (`R2LS8FoldedTree`)

Proves:
1. `folded_leaf_bytes_match_of_eval`: `FoldedLeafBytesMatchModel` from `WideExact` codeword equality.
2. `derive_private_salts_val_cps_eq`: `derivePrivateSaltsProgram` produces `val3` satisfying
   `PrivateSaltsMatchesModel val3 d` (CPS `.2` equality).
3. `folded_leaves_val_cps_eq`: `foldedLeavesProgram` produces `leaves` matching
   `PModel.leafWord x (foldedHash6 H) d` (CPS `.2` equality).
4. `w8_folded_tree_all_levels_eq`: for any `w8 : Stage8PrefixWitness`, `w8.val3` matches `d.salt`,
   all 19 levels of `w8.val4` match `PModel.foldRow x (foldedHash6 H) d`, and
   `w8.root = sourceState (foldedRoot6 x H d 18)`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Causal PVSim.Round23 PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.Stages PTOP.R2L.X8 PTOP.R2L.S57
open FieldInstance54

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array U8 32#usize) := ⟨Array.repeat 32#usize 0#u8⟩
local instance : Inhabited (alloc.vec.Vec (Array U8 32#usize)) := ⟨alloc.vec.Vec.new _⟩

private abbrev Digest32Arr := Array U8 32#usize

/-! ## 1. `FoldedLeafBytesMatchModel` from Evaluated `WideExact` Codeword -/

private theorem list_take_setSlice {α : Type} (i : Nat) (l s : List α)
    (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).take (i + s.length) = l.take i ++ s := by
  simp only [List.setSlice!, show min s.length (l.length - i) = s.length by omega,
    List.take_of_length_le (le_refl _)]
  have hlen : (l.take i ++ s).length = i + s.length := by
    rw [List.length_append, List.length_take]; omega
  rw [← hlen, List.take_left]

private theorem folded_leaves_inner_loop_spec (platform : I1.PlatformWord64)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (hwlen : word.val.length = 2 ^ 18)
    (wordModel : Vector5 (2 ^ 18))
    (hword : ∀ i : Fin (2 ^ 18), wideExactEqE5 word.val[i.val]! (wordModel i))
    (u : Usize) (hu : u.val < 2 ^ 16) :
    ∀ (rem : Nat) (values : Array U8 128#usize) (s : Usize),
      s.val + rem = 4 →
      (values.val.take (32 * s.val)).map sourceByte =
        ((List.finRange 4).take s.val).flatMap (fun j =>
          (List.finRange 8).flatMap (fun l =>
            PVSim.Prelude.le (wordModel ⟨4 * u.val + j.val, by omega⟩ l).val 4)) →
      ∃ out : Array U8 128#usize,
        prover.folded_leaves_loop0_loop0 word u values s = ok out ∧
        out.val.map sourceByte =
          (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 =>
            wordModel ⟨4 * u.val + j.val, by omega⟩)).1 := by
  intro rem
  induction rem with
  | zero =>
    intro values s hsr hinv
    have h4v : (4#usize).val = 4 := rfl
    have h128 : (128#usize).val = 128 := rfl
    have hnot : ¬ (s < 4#usize) := by intro h; change s.val < (4#usize).val at h; omega
    have hbody : prover.folded_leaves_loop0_loop0.body word u values s = ok (.done values) := by
      unfold prover.folded_leaves_loop0_loop0.body; simp only [hnot, ↓reduceIte]
    unfold prover.folded_leaves_loop0_loop0
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    refine ⟨values, rfl, ?_⟩
    have hvlen : values.val.length = 128 := by rw [values.property, h128]
    have htake128 : values.val.take (32 * s.val) = values.val :=
      List.take_of_length_le (by omega)
    rw [← htake128, hinv, show s.val = 4 by omega, List.take_of_length_le (by simp)]
    rfl
  | succ rem ih =>
    intro values s hsr hinv
    have h4v : (4#usize).val = 4 := rfl
    have h32v : (32#usize).val = 32 := rfl
    have h128 : (128#usize).val = 128 := rfl
    have hs_lt : s.val < 4 := by omega
    have hlt : s < 4#usize := by change s.val < (4#usize).val; omega
    have hi : (Usize.wrapping_mul 32#usize s).val = 32 * s.val := by
      rw [PlatformWord.usize_wrapping_mul_val 32#usize s (by rw [h32v]; omega), h32v]
    have hs1 : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hi2 : (Usize.wrapping_mul 32#usize (Usize.wrapping_add s 1#usize)).val = 32 * (s.val + 1) := by
      rw [PlatformWord.usize_wrapping_mul_val 32#usize (Usize.wrapping_add s 1#usize) (by rw [h32v, hs1]; omega), h32v, hs1]
    have hi3 : (Usize.wrapping_mul 4#usize u).val = 4 * u.val := by
      rw [PlatformWord.usize_wrapping_mul_val 4#usize u (by rw [h4v]; omega), h4v]
    have hi4 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize u) s).val = 4 * u.val + s.val := by
      rw [PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize u) s (by rw [hi3]; omega), hi3]
    let loU := Usize.wrapping_mul 32#usize s
    let hiU := Usize.wrapping_mul 32#usize (Usize.wrapping_add s 1#usize)
    have hlo : loU.val = 32 * s.val := hi
    have hhi : hiU.val = 32 * (s.val + 1) := hi2
    have hord : loU ≤ hiU := by show loU.val ≤ hiU.val; omega
    have hbd : hiU ≤ 128#usize := by show hiU.val ≤ (128#usize).val; omega
    obtain ⟨⟨s1, back⟩, hmut, _, hs1len, hback_val⟩ := wp_ok_of_spec_x8
      (Array.index_mut_SliceIndexRangeUsizeSlice.step values { start := loU, «end» := hiU } hord hbd)
    have hwe : Slice.index_usize word (Usize.wrapping_add (Usize.wrapping_mul 4#usize u) s) =
        ok word.val[4 * u.val + s.val]! := by
      have hl : (Usize.wrapping_add (Usize.wrapping_mul 4#usize u) s).val < word.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec word (Usize.wrapping_add (Usize.wrapping_mul 4#usize u) s) (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos word.val _ hl, hi4]
    let jFin : Fin 4 := ⟨s.val, hs_lt⟩
    obtain ⟨a, ha, ha_map⟩ := wide_to_le_bytes_eq_encodeE23 platform
      word.val[4 * u.val + s.val]! (wordModel ⟨4 * u.val + s.val, by omega⟩)
      (hword ⟨4 * u.val + s.val, by omega⟩)
    have ha_len : (Array.to_slice a).val.length = 32 := by
      simpa [Array.to_slice, h32v] using a.property
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Array.to_slice a) =
        ok (Array.to_slice a) := by
      have hlen_eq : s1.len = (Array.to_slice a).len := by
        apply UScalar.eq_of_val_eq
        have h1 : s1.val.length = hiU.val - loU.val := hs1len
        change s1.val.length = (Array.to_slice a).val.length
        omega
      simp only [core.slice.Slice.copy_from_slice, hlen_eq, ↓reduceIte]
    have hbody : prover.folded_leaves_loop0_loop0.body word u values s =
        ok (.cont (back (Array.to_slice a), Usize.wrapping_add s 1#usize)) := by
      unfold prover.folded_leaves_loop0_loop0.body
      dsimp only [loU, hiU] at hmut
      simp only [hlt, ↓reduceIte, hmut, lift, bind_ok]
      show (do
        let we ← Slice.index_usize word (Usize.wrapping_add (Usize.wrapping_mul 4#usize u) s)
        let a' ← aspis_core.field.wide_exact.WideExact.to_le_bytes we
        let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Array.to_slice a')
        ok (ControlFlow.cont (back s3, Usize.wrapping_add s 1#usize))) = _
      rw [hwe, bind_tc_ok, ha, bind_tc_ok, hcopy, bind_tc_ok]
    unfold prover.folded_leaves_loop0_loop0
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    have htake_next : (back (Array.to_slice a)).val.take (32 * (Usize.wrapping_add s 1#usize).val) =
        values.val.take (32 * s.val) ++ a.val := by
      have h := hback_val (Array.to_slice a)
      rw [hs1, h, hlo]
      have hlen_a : (Array.to_slice a).val.length = 32 := ha_len
      have hlen_v : values.val.length = 128 := by rw [values.property, h128]
      have h32eq : 32 * (s.val + 1) = 32 * s.val + (Array.to_slice a).val.length := by omega
      rw [h32eq]
      simpa [Array.to_slice] using list_take_setSlice (32 * s.val) values.val (Array.to_slice a).val (by omega)
    apply ih (back (Array.to_slice a)) (Usize.wrapping_add s 1#usize) (by omega)
    rw [htake_next, List.map_append, hinv, hs1]
    have hfr : (List.finRange 4).take (s.val + 1) = (List.finRange 4).take s.val ++ [jFin] := by
      rw [List.take_succ_eq_append_getElem (by simp [hs_lt])]
      simp [List.getElem_finRange, jFin]
    rw [hfr, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1

theorem folded_leaf_bytes_match_of_eval (platform : I1.PlatformWord64)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (hwlen : word.val.length = 2 ^ 18)
    (wordModel : Vector5 (2 ^ 18))
    (hword : ∀ i : Fin (2 ^ 18), wideExactEqE5 word.val[i.val]! (wordModel i))
    (d : PModel.Input)
    (hpay : ∀ i, i < 2 ^ 18 → d.payload i =
      if hi : i < 2 ^ 16 then
        (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 => wordModel ⟨4 * i + j.val, by omega⟩)).1
      else List.replicate 128 0) :
    FoldedLeafBytesMatchModel word d := by
  intro u hu
  have h0v : (0#usize).val = 0 := rfl
  have h16v : (Usize.wrapping_shl 1#usize 16#u32).val = 2 ^ 16 := by
    have h1v : (1#usize).val = 1 := rfl
    have hs16 : (16#u32).val = 16 := rfl
    rw [PlatformWord.usize_wrapping_shl_val 1#usize 16#u32 (by rw [hs16]; omega) (by rw [h1v, hs16]; omega), h1v, hs16, Nat.one_mul]
  by_cases hlt : u.val < 2 ^ 16
  · have hlt_u : u < Usize.wrapping_shl 1#usize 16#u32 := by
      change u.val < (Usize.wrapping_shl 1#usize 16#u32).val; omega
    obtain ⟨out, hout, hmap⟩ := folded_leaves_inner_loop_spec platform word hwlen wordModel hword u hlt
      4 (Array.repeat 128#usize 0#u8) 0#usize (by omega) (by simp [h0v])
    refine ⟨out, by simp only [hlt_u, ↓reduceIte, hout], ?_⟩
    rw [hpay u.val hu, dif_pos hlt]
    exact hmap
  · have hnot_u : ¬ (u < Usize.wrapping_shl 1#usize 16#u32) := by
      intro h; change u.val < (Usize.wrapping_shl 1#usize 16#u32).val at h; omega
    refine ⟨Array.repeat 128#usize 0#u8, by simp only [hnot_u, ↓reduceIte], ?_⟩
    rw [hpay u.val hu, dif_neg hlt]
    have h128 : (128#usize).val = 128 := rfl
    simp [Array.repeat, h128, sourceByte]

/-! ## 2. `derivePrivateSaltsProgram` Exact Value CPS Spec -/

private theorem derive_private_salts_loop_cps_eq (platform : I1.PlatformWord64)
    (H : Hash) (reserved : ReservedStateOnlyAttemptSecrets)
    (ctx : Context) (tag : U8) (seed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState seed))) :
    ∀ (n : Nat) (index : Usize) (salts : alloc.vec.Vec Digest32Arr),
      index.val + n ≤ 2 ^ 18 →
      salts.val.length + n ≤ 2 ^ 18 →
      ∃ salts' : alloc.vec.Vec Digest32Arr,
        salts'.val = salts.val ++ (List.range' index.val n).map (fun i =>
          sourceState (answer H (saltFrame H ctx seed (sourceByte tag) i))) ∧
        ∀ {A : Type} (next : core.result.Result (alloc.vec.Vec Digest32Arr) verifier.Error →
          Program Bytes State (Result A)),
          (eval H (derivePrivateSaltsLoopProgram reserved
            (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
            tag n index (.Ok salts) next)).2 = (eval H (next (.Ok salts'))).2 := by
  intro n
  induction n with
  | zero =>
    intro index salts _ _
    exact ⟨salts, by simp [List.range'], fun _ => rfl⟩
  | succ m ih =>
    intro index salts hidx hlen
    have hcast : (UScalar.cast .U32 index).val = index.val := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by change index.val < 2 ^ 32; omega)
    have hlt : salts.val.length < Usize.max := by
      have := PlatformWord.usize_max_ge
      omega
    obtain ⟨salts1, hpush, hval1⟩ :=
      I2.spec_to_ok29 (alloc.vec.Vec.push_spec salts
        (sourceState (answer H (saltFrame H ctx seed (sourceByte tag) index.val))) hlt)
    have hstep : (Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      usize_wrapping_add_one_x8 platform index (by omega)
    obtain ⟨salts', hsalts'_val, hsalts'_cps⟩ :=
      ih (Usize.wrapping_add index 1#usize) salts1 (by omega) (by rw [hval1]; simp; omega)
    refine ⟨salts', ?_, ?_⟩
    · rw [hsalts'_val, hval1, hstep, List.range'_succ]
      simp [List.append_assoc]
    · intro A next
      unfold derivePrivateSaltsLoopProgram derivePrivateSaltStepProgram leafSaltProgram privateBindingProgram
      rw [hval, result_program_ok, context_encode_source, result_program_ok, hbind, hnonce]
      rw [source_private_binding_address ctx.binding ctx.digest ctx.nonce]
      simp only [eval, hseed, result_program_ok]
      rw [source_leaf_salt_address (H (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address)
        ctx.nonce tag (UScalar.cast .U32 index) seed]
      rw [hcast]
      change (eval H (resultProgram
        (core.result.Result.map_err
          (prover.derive_private_salt_step.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
            oracleDigest)
          (.Ok (sourceState (answer H (saltFrame H ctx seed (sourceByte tag) index.val)))) ()) _)).2 = _
      simp only [core.result.Result.map_err, result_program_ok, hpush]
      exact hsalts'_cps next

theorem derive_private_salts_val_cps_eq (platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (H : Hash) (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext) (ctx : Context) (seed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hctx : context = timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed_eq : reserved.leaf_salt_seed = wrap32 (sourceState seed))
    (htry : ∃ out : alloc.vec.Vec (Array U8 32#usize),
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize =
        ok (core.result.Result.Ok (), out) ∧ out.val = [])
    (d : PModel.Input)
    (hd_salt : ∀ i, i < 2 ^ 18 → d.salt i = answer H (saltFrame H ctx seed 0x72 i)) :
    ∃ val3 : host_commitment.PrivateSalts,
      PrivateSaltsMatchesModel val3 d ∧
      ∀ {A : Type} (next : core.result.Result host_commitment.PrivateSalts verifier.Error →
        Program Bytes State (Result A)),
        (eval H (derivePrivateSaltsProgram reserved context 114#u8 next)).2 =
          (eval H (next (.Ok val3))).2 := by
  have h262144 : (262144#usize).val = 262144 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have hfc : aspis_core.r0.FIBRE_COUNT = ok 262144#usize := by
    unfold aspis_core.r0.FIBRE_COUNT
    have h1v : (1#usize).val = 1 := rfl
    have h18v : (18#i32).val = 18 := by decide
    exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 18#i32
      (by rw [h18v]; decide) (by rw [h18v]; decide) (by rw [h1v, h18v]; decide)
      262144#usize (by rw [h262144, h1v, h18v]; decide)
  have hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState seed)) := by
    rw [hseed_eq]; exact hasref (sourceState seed)
  obtain ⟨emptyVec, htry_eq, hempty_nil⟩ := htry
  obtain ⟨salts', hsalts'_val, hsalts'_cps⟩ :=
    derive_private_salts_loop_cps_eq platform H reserved ctx 114#u8 seed
      hbind hnonce hval hseed (2 ^ 18) 0#usize emptyVec (by omega) (by rw [hempty_nil]; simp)
  have htag : sourceByte 114#u8 = 0x72 := rfl
  refine ⟨salts', ?_, ?_⟩
  · intro u hu
    have hlen : salts'.val.length = 2 ^ 18 := by
      rw [hsalts'_val, hempty_nil]; simp
    have hu_lt : u.val < salts'.val.length := by omega
    have hget_val : salts'.val[u.val]! = sourceState (d.salt u.val) := by
      rw [hsalts'_val, hempty_nil, List.nil_append, h0v, htag,
          getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range']
      simp [hd_salt u.val hu]
    unfold host_commitment.PrivateSalts.get
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 32#usize)) salts' u =
        ok salts'.val[u.val]! := by
      have hu_lt' : u.val < salts'.slice.val.length := hu_lt
      rw [getElem!_pos salts'.val u.val hu_lt]
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, Slice.index_usize, List.getElem?_eq_getElem hu_lt']
      rfl
    rw [hidx, hget_val]
  · intro A next
    subst hctx
    unfold derivePrivateSaltsProgram
    rw [eval_resultProgram_ok_x8 H hfc]
    rw [eval_resultProgram_ok_x8 H htry_eq]
    have hme : core.result.Result.map_err
        (prover.derive_private_salts.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError oracleDigest)
        (core.result.Result.Ok () : core.result.Result Unit alloc.collections.TryReserveError) () = ok (.Ok ()) := rfl
    rw [eval_resultProgram_ok_x8 H hme]
    dsimp only
    rw [show (262144#usize).val = 2 ^ 18 by omega]
    rw [hsalts'_cps]
    have hmap : core.result.Result.map
        P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts
        (core.result.Result.Ok salts' : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error)
        host_commitment.PrivateSalts.new = ok (.Ok salts') := by
      simp [core.result.Result.map, P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts,
        P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts.call_once,
        host_commitment.PrivateSalts.new]
    rw [eval_resultProgram_ok_x8 H hmap]

/-! ## 3. `foldedLeavesProgram` Exact Value CPS Spec -/

theorem folded_leaves_loop_val_cps_eq (platform : I1.PlatformWord64)
    (H : Hash) (x : Public)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) (d : PModel.Input)
    (hpay : FoldedLeafBytesMatchModel word d)
    (hsalt : PrivateSaltsMatchesModel salts d) :
    ∀ (n : Nat) (leaves : alloc.vec.Vec Digest32Arr) (u : Usize),
      u.val + n ≤ 2 ^ 18 →
      leaves.val.length + n ≤ 2 ^ 18 →
      ∃ leaves' : alloc.vec.Vec Digest32Arr,
        leaves'.val = leaves.val ++
          (List.range' u.val n).map (fun i =>
            sourceState (H (frameAddress x (.leaf 0x72 (d.payload i) (d.salt i))))) ∧
        ∀ {A : Type} (cont : alloc.vec.Vec Digest32Arr → Program Bytes State (Result A)),
          (eval H (foldedLeavesLoopProgram word salts n leaves u cont)).2 =
            (eval H (cont leaves')).2 := by
  intro n
  induction n with
  | zero =>
    intro leaves u _ _
    exact ⟨leaves, by simp [List.range'], fun _ => rfl⟩
  | succ m ih =>
    intro leaves u hub hlen
    have hu : u.val < 2 ^ 18 := by omega
    obtain ⟨values1, hvals, hbytes⟩ := hpay u hu
    have hsg := hsalt u hu
    have htag : sourceByte 114#u8 = 0x72 := rfl
    have hlt_push : leaves.val.length < Usize.max := by
      have := PlatformWord.usize_max_ge
      omega
    let leafH := sourceState (H (frameAddress x (.leaf 0x72 (d.payload u.val) (d.salt u.val))))
    obtain ⟨leaves1, hpush, hleaves1val⟩ :=
      I2.spec_to_ok29 (alloc.vec.Vec.push_spec leaves leafH hlt_push)
    have hustep : (Usize.wrapping_add u 1#usize).val = u.val + 1 :=
      usize_wrapping_add_one_x8 platform u (by omega)
    obtain ⟨leaves', hleaves'_val, hleaves'_cps⟩ :=
      ih leaves1 (Usize.wrapping_add u 1#usize) (by omega) (by rw [hleaves1val]; simp; omega)
    refine ⟨leaves', ?_, ?_⟩
    · rw [hleaves'_val, hleaves1val, hustep, List.range'_succ]
      simp [leafH, List.append_assoc]
    · intro A cont
      unfold foldedLeavesLoopProgram
      dsimp only
      rw [eval_resultProgram_ok_x8 H hvals, eval_resultProgram_ok_x8 H hsg]
      have hsl : (Array.to_slice values1).val.map sourceByte = d.payload u.val := by
        simpa [Array.to_slice] using hbytes
      have haddr : digestAddress (privateLeafParts 114#u8 (Array.to_slice values1)
          (sourceState (d.salt u.val))) = frameAddress x (.leaf 0x72 (d.payload u.val) (d.salt u.val)) := by
        rw [private_leaf_hash_address, htag, hsl]
        rfl
      unfold privateLeafHashProgram
      simp only [eval, haddr]
      rw [eval_resultProgram_ok_x8 H hpush]
      exact hleaves'_cps cont

/-- Whole Stage 8 folded tree + salts value theorem for any `w8 : Stage8PrefixWitness`:
`w8.val3` matches `d.salt`, all 19 levels of `w8.val4` match `PModel.foldRow x (foldedHash6 H) d`,
and `w8.root = sourceState (foldedRoot6 x H d 18)`. -/
theorem w8_folded_tree_all_levels_eq (platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (H : Hash) (x : Public)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (w8 : Stage8PrefixWitness H backend built reserved context)
    (htry : ∃ out : alloc.vec.Vec (Array U8 32#usize),
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize =
        ok (core.result.Result.Ok (), out) ∧ out.val = [])
    (d : PModel.Input)
    (hpay : FoldedLeafBytesMatchModel (alloc.vec.Vec.deref w8.val2) d)
    (hd_salt : ∀ i, i < 2 ^ 18 → d.salt i = answer H (saltFrame H ctx saltSeed 0x72 i)) :
    PrivateSaltsMatchesModel w8.val3 d ∧
    w8.val4.levels.val.length = 19 ∧
    (∀ lv, lv < 19 → (w8.val4.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
    (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
      (w8.val4.levels.val[lv]!).val[j]! = sourceState (PModel.foldRow x (foldedHash6 H) d lv j)) ∧
    w8.root = sourceState (foldedRoot6 x H d 18) := by
  have hshl : (Usize.wrapping_shl 1#usize 18#u32).val = 2 ^ 18 := by
    have h1v : (1#usize).val = 1 := rfl
    have hs18 : (18#u32).val = 18 := rfl
    rw [PlatformWord.usize_wrapping_shl_val 1#usize 18#u32 (by rw [hs18]; omega) (by rw [h1v, hs18]; omega), h1v, hs18, Nat.one_mul]
  have h0v : (0#usize).val = 0 := rfl
  have hval_ctx : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()) := by
    rw [← hI.context_eq]
    exact validate_pool_v1_context_of_interface hI
  obtain ⟨val3', hsalts_match, hsalts_cps⟩ :=
    derive_private_salts_val_cps_eq platform hasref H reserved context ctx saltSeed
      hI.precommit_binding_eq hI.mask_nonce_eq hI.context_eq hval_ctx hI.salt_seed_eq
      htry d hd_salt
  have hval3_eq : w8.val3 = val3' := by
    have h1 := (w8.hsalts72 (fun r => .done (ok r))).2
    have h2 := hsalts_cps (fun r => .done (ok r))
    have h3 : (ok (.Ok w8.val3) : Result (core.result.Result host_commitment.PrivateSalts verifier.Error)) =
        ok (.Ok val3') := h1.symm.trans h2
    simpa using h3
  rw [hval3_eq]
  let cap := alloc.vec.Vec.with_capacity (Array U8 32#usize) (Usize.wrapping_shl 1#usize 18#u32)
  have hcap : cap.val = [] := rfl
  obtain ⟨leaves', hleaves'_val, hleaves'_cps⟩ :=
    folded_leaves_loop_val_cps_eq platform H x (alloc.vec.Vec.deref w8.val2) val3' d hpay hsalts_match
      (2 ^ 18) cap 0#usize (by omega) (by rw [hcap]; simp)
  have hleaves_eq : w8.leaves = leaves' := by
    have h1 := (w8.hleaves (fun l => .done (ok l))).2
    have h2 : (eval H (foldedLeavesProgram (alloc.vec.Vec.deref w8.val2) val3' (fun l => .done (ok l)))).2 =
        ok leaves' := by
      unfold foldedLeavesProgram
      dsimp only
      rw [hshl]
      exact hleaves'_cps (fun l => .done (ok l))
    rw [hval3_eq] at h1
    simpa [eval] using h1.symm.trans h2
  have hleaves_len : leaves'.val.length = 2 ^ 18 := by
    rw [hleaves'_val, hcap]; simp
  have hrow0 : ∀ j, j < 2 ^ 18 → leaves'.val[j]! = sourceState (PModel.leafWord x (foldedHash6 H) d j) := by
    intro j hj
    rw [hleaves'_val, hcap, List.nil_append, h0v, getElem!_pos _ _ (by simp; omega),
        List.getElem_map, List.getElem_range']
    simp only [Nat.zero_add, Nat.one_mul, PModel.leafWord, foldedHash6]
    rfl
  obtain ⟨tree', htree_len, htree_lvlen, htree_lv, htree_top, htree_cps⟩ :=
    binary_tree_new_all_levels_cps_eq platform H x (PModel.leafWord x (foldedHash6 H) d)
      leaves' hleaves_len hrow0
  have htree_eq : w8.val4 = tree' := by
    have h1 := (w8.htree (fun t => .done (ok t))).2
    have h2 := (htree_cps (fun t => .done (ok t))).2
    rw [hleaves_eq] at h1
    simpa [eval] using h1.symm.trans h2
  have hiter_eq : ∀ lv j, iterNodeRow x H (PModel.leafWord x (foldedHash6 H) d) lv j =
      PModel.foldRow x (foldedHash6 H) d lv j := by
    intro lv
    induction lv with
    | zero => intro j; rfl
    | succ lv ih =>
      intro j
      simp only [iterNodeRow, PModel.foldRow, PModel.parentRow, ih]
      rfl
  have hroot_ok : multiproof.BinaryTree.root tree' = ok (sourceState (foldedRoot6 x H d 18)) := by
    unfold multiproof.BinaryTree.root
    have hi18 : (UScalar.cast .Usize multiproof.LEAF_BITS).val = 18 := by
      rw [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
      have h18 : multiproof.LEAF_BITS.bv.toNat = 18 := by simp [multiproof.LEAF_BITS]
      rw [h18]; exact PlatformWord.mod_two_pow_usize_numBits_of_lt_2_32 (by decide)
    have h18_lt : 18 < tree'.levels.slice.val.length := by
      change 18 < tree'.levels.val.length; omega
    have hlv18 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec (Array U8 32#usize)))
        tree'.levels (UScalar.cast .Usize multiproof.LEAF_BITS) = ok tree'.levels.val[18]! := by
      rw [getElem!_pos tree'.levels.val 18 (by omega)]
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, Slice.index_usize, hi18, List.getElem?_eq_getElem h18_lt]
      rfl
    have htop0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 32#usize))
        tree'.levels.val[18]! 0#usize = ok (sourceState (foldedRoot6 x H d 18)) := by
      have h2 : (tree'.levels.val[18]!).slice.val =
          [sourceState (iterNodeRow x H (PModel.leafWord x (foldedHash6 H) d) 18 0)] := htree_top
      have h0lt : (0#usize).val < (tree'.levels.val[18]!).slice.length := by
        change (0#usize).val < (tree'.levels.val[18]!).slice.val.length
        rw [h2, h0v]; simp
      obtain ⟨r, hr, hrv⟩ := I2.spec_to_ok29 (Slice.index_usize_spec (tree'.levels.val[18]!).slice 0#usize h0lt)
      unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
      dsimp only
      rw [hr, hrv]
      have hr2 : (tree'.levels.val[18]!).slice.val[(0#usize).val]'(by simpa [Slice.length] using h0lt) =
          sourceState (foldedRoot6 x H d 18) := by
        rw [← getElem!_pos (tree'.levels.val[18]!).slice.val (0#usize).val (by simpa [Slice.length] using h0lt),
            h0v, h2, hiter_eq 18 0]
        rfl
      rw [hr2]
    simp only [lift, bind_tc_eq, bind_ok, hlv18, htop0]
  have hroot_eq : w8.root = sourceState (foldedRoot6 x H d 18) := by
    have h := w8.hroot
    rw [htree_eq, hroot_ok] at h
    simpa using h.symm
  refine ⟨hsalts_match, by rw [htree_eq]; exact htree_len,
    by rw [htree_eq]; exact htree_lvlen, ?_, hroot_eq⟩
  intro lv hlv j hj
  rw [htree_eq, htree_lv lv hlv j hj, hiter_eq lv j]

#print axioms w8_folded_tree_all_levels_eq

end PTOP.R2L.S8
end
