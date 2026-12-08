import R2LGlueStage2Material
import R2LS8Interface

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_hiding
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Model PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Exits
open PTOP.R2L.S57 PTOP.R2L.S8

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-!
# Clean Stages 1–4 Bridge (Zero `hmat_built`, Zero `hd_sampled_canon`),
  `Stage5EntryRelation`, and `Stage7To8Values` Fields 1–5

1. Discharges `dExhausted` on `prover.prove_masked_attempt_timed_with_digest` without `hmat_built`.
2. Proves `h1_pad_inactive_sum_zero_of_emitted` connecting `prover.inactive_sum_k = ok QM31.ZERO`
   to `PVSim.Semantic.sum ... = PVSim.Semantic.zero`.
3. Constructs `Stage1To4SuccessWitness` + ALL emitted-side fields of `Stage5EntryRelation` +
   ALL 5 fields of `Stage7To8Values` assigned to `gm-r2lb4` without `hmat_built` or `hd_sampled_canon`.
4. Packages `Stage5EntryRelation` and `Stage7To8Values`.
-/

/-! ## 1. `Semantic.sum` of inactive `h1_pad_arr` entries equals `Semantic.zero` -/

private theorem foldl_semantic_add_val (c : Fin 4) :
    ∀ (l : List Semantic.Q) (acc : Semantic.Q),
      ((l.foldl Semantic.add acc) c).val =
        ((acc c).val + (l.map (fun q => (q c).val)).sum) % pM31
  | [], acc => by
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
    have hlt : (acc c).val < pM31 := (acc c).isLt
    exact (Nat.mod_eq_of_lt hlt).symm
  | q :: rest, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_semantic_add_val c rest (Semantic.add acc q)]
    have hadd : ((Semantic.add acc q) c).val = ((acc c).val + (q c).val) % pM31 := rfl
    rw [hadd, Nat.mod_add_mod, Nat.add_assoc]

private theorem natSumFrom_eq_filterMap_range' (f : aspis_core.field.QM31 → Nat)
    (values : List aspis_core.field.QM31) (pred : Nat → Bool) :
    ∀ n r acc,
      (natSumFrom f values pred n r acc) % pM31 =
        (acc + ((List.range' r n).filterMap (fun i =>
          if pred i then some (f values[i]!) else none)).sum) % pM31
  | 0, r, acc => by
    simp [natSumFrom, List.range']
  | m + 1, r, acc => by
    rw [List.range'_succ, List.filterMap_cons]
    cases hp : pred r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [natSumFrom_succ_false f values pred m r acc hp,
        natSumFrom_eq_filterMap_range' f values pred m (r + 1) acc]
    · simp only [↓reduceIte, List.sum_cons]
      rw [natSumFrom_succ_true f values pred m r acc hp,
        natSumFrom_eq_filterMap_range' f values pred m (r + 1) ((acc + f values[r]!) % pM31),
        Nat.mod_add_mod, Nat.add_assoc]

private theorem filterMap_finRange_map_eq (g : Nat → Option Nat) (n : Nat) :
    (List.finRange n).filterMap (fun i : Fin n => g i.val) =
      (List.range' 0 n).filterMap g := by
  have hmap : (List.finRange n).map Fin.val = List.range' 0 n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [← hmap, List.filterMap_map]
  rfl

private theorem qm31ToQ4_coord_val (q : aspis_core.field.QM31) (hq : CanonQM31 q) (c : Fin 4) :
    (qm31ToQ4 q c).val =
      match c.val with
      | 0 => q.c0.a.val
      | 1 => q.c0.b.val
      | 2 => q.c1.a.val
      | _ => q.c1.b.val := by
  fin_cases c
  · change (f4 q.c0.a.val).val = q.c0.a.val
    exact Nat.mod_eq_of_lt hq.1
  · change (f4 q.c0.b.val).val = q.c0.b.val
    exact Nat.mod_eq_of_lt hq.2.1
  · change (f4 q.c1.a.val).val = q.c1.a.val
    exact Nat.mod_eq_of_lt hq.2.2.1
  · change (f4 q.c1.b.val).val = q.c1.b.val
    exact Nat.mod_eq_of_lt hq.2.2.2

/-- Derives `Stage5EntryRelation.h1_pad_inactive_sum_zero` directly from emitted
`prover.inactive_sum_k (Array.to_slice h1_pad_arr) COPY_ACTIVE_ROW_MASKS = ok QM31.ZERO`
and canonicality `∀ r < 1024, CanonQM31 h1_pad_arr.val[r]!`. -/
theorem h1_pad_inactive_sum_zero_of_emitted (platform : I1.PlatformWord64)
    (h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (hcan : ∀ r < 1024, CanonQM31 h1_pad_arr.val[r]!)
    (hbal : prover.inactive_sum_k (Array.to_slice h1_pad_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO) :
    Semantic.sum ((List.finRange 1024).filterMap (fun i =>
      if Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
      then none else some (qm31ToQ4 h1_pad_arr.val[i.val]!))) = Semantic.zero := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hts_val : (Array.to_slice h1_pad_arr).val = h1_pad_arr.val := by
    simp [Array.to_slice, Slice.from_val]
  have hvlen : (Array.to_slice h1_pad_arr).val.length = 1024 := by
    rw [hts_val, h1_pad_arr.property, h1024]
  have hcan_mem : ∀ q ∈ (Array.to_slice h1_pad_arr).val, CanonQM31 q := by
    intro q hq
    rw [hts_val] at hq
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hq
    have hr1024 : r < 1024 := by rw [h1_pad_arr.property, h1024] at hr; exact hr
    have h := hcan r hr1024
    rwa [getElem!_pos h1_pad_arr.val r hr] at h
  obtain ⟨res, hloop, _, hr0a, hr0b, hr1a, hr1b⟩ :=
    inactive_sum_k_loop_val platform (Array.to_slice h1_pad_arr) hvlen hcan_mem
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS 1024 aspis_core.field.QM31.ZERO 0#usize 0#u32
      (by simp) (by simp) qm31_zero_canon
  have hres_eq : res = aspis_core.field.QM31.ZERO := by
    unfold prover.inactive_sum_k at hbal
    exact ok.injEq.mp (hloop.symm.trans hbal)
  subst hres_eq
  funext c
  apply Fin.ext
  rw [Semantic.sum, foldl_semantic_add_val c]
  have hzero_c : (Semantic.zero c).val = 0 := by fin_cases c <;> rfl
  rw [hzero_c, Nat.zero_add]
  let coordFn : aspis_core.field.QM31 → Nat := fun q =>
    match c.val with
    | 0 => q.c0.a.val
    | 1 => q.c0.b.val
    | 2 => q.c1.a.val
    | _ => q.c1.b.val
  have hmap_fm :
      (((List.finRange 1024).filterMap (fun i : Fin 1024 =>
        if Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
        then none else some (qm31ToQ4 h1_pad_arr.val[i.val]!))).map (fun q => (q c).val)) =
      (List.range' 0 1024).filterMap (fun i =>
        if !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16)
        then some (coordFn (Array.to_slice h1_pad_arr).val[i]!) else none) := by
    rw [List.map_filterMap]
    rw [← filterMap_finRange_map_eq]
    apply List.filterMap_congr
    intro i _
    cases htb : Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Option.map_some, hts_val]
      exact congrArg some (qm31ToQ4_coord_val h1_pad_arr.val[i.val]! (hcan i.val i.isLt) c)
    · simp
  rw [hmap_fm]
  have hnat := natSumFrom_eq_filterMap_range' coordFn (Array.to_slice h1_pad_arr).val
    (fun i => !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16))
    1024 0 0
  simp only [Nat.zero_add] at hnat
  rw [← hnat]
  fin_cases c
  · have h0 : natSumFrom coordFn (Array.to_slice h1_pad_arr).val
        (fun i => !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16))
        1024 0 0 = 0 := by
      simpa [coordFn, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
        aspis_core.field.M31.ZERO] using hr0a.symm
    rw [h0]; rfl
  · have h0 : natSumFrom coordFn (Array.to_slice h1_pad_arr).val
        (fun i => !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16))
        1024 0 0 = 0 := by
      simpa [coordFn, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
        aspis_core.field.M31.ZERO] using hr0b.symm
    rw [h0]; rfl
  · have h0 : natSumFrom coordFn (Array.to_slice h1_pad_arr).val
        (fun i => !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16))
        1024 0 0 = 0 := by
      simpa [coordFn, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
        aspis_core.field.M31.ZERO] using hr1a.symm
    rw [h0]; rfl
  · have h0 : natSumFrom coordFn (Array.to_slice h1_pad_arr).val
        (fun i => !Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16))
        1024 0 0 = 0 := by
      simpa [coordFn, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
        aspis_core.field.M31.ZERO] using hr1b.symm
    rw [h0]; rfl

/-! ## 2. Clean `dExhausted` Target (Zero `hmat_built`) -/

theorem stage13_exit_d_exhausted_target_clean {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (returned : I3.CompileReturn32 payment compiled)
    (available : Fin 8 → Fin 16 → Bool)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (pc : PC50) (H : Hash) (store ns : Store) (k : Fin 8) (sec : Secrets) (ms : List Nat)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (hvar : s.variant = 2)
    (havail : (s.data k.val).available = available k)
    (hsec : getSecrets (coinsOf50 pc k) (available k) = .ok sec)
    (hattempt_nonce : (secret pc k.val).mask_nonce = sourceState sec.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (secret pc k.val).field_mask_entropy = ok (sourceState sec.root))
    (hasref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (secret pc k.val).field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hres_model :
      reserve (answer H (ExtraFrame.statement (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes))
        sec.nonce store = some ns)
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (true, ns))
    (hm :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd_none :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      (stream H true (answer H df) 4096 initial).value = none) :
    prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
      (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H (secret pc k.val) store () =
      attemptEncoding payload fatal k.val
        (eval H (attemptCode21 (withCoins50 { s with publicCheck := dec } pc) k.val store)).2 := by
  have hroot : nonzero sec.root := (getSecrets_ok_props (coinsOf50 pc k) (available k) sec hsec).1
  let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let pf := ExtraFrame.statement pub.pubBytes
  let digest := answer H pf
  let bf := ExtraFrame.precommit pub.pubBytes 2 digest sec.nonce
  let ctx : Context := ⟨digest, answer H bf, sec.nonce⟩
  obtain ⟨srcSeed, hsrc_new, _, _⟩ := zRow.new_ok (sourceState (answer H (sourceFrame ctx sec.root)))
  obtain ⟨z0, hzeroize⟩ := zRow.zeroize_ok (secret pc k.val).field_mask_entropy
  obtain ⟨cellsV0, active0, mat0, hc0, ha0, hbuilt0, _, h2_0⟩ :=
    stage2_mask_success_21345_built platform contents reserve72 hrange hpair
      sortTotal sortPerm dedupTotal dedupMem st H ctx sec.root hroot ms hm
      (secret pc k.val) store ns hattempt_nonce hderef hasref srcSeed hsrc_new z0 hzeroize hres_rust
  exact stage13_exit_d_exhausted_target s st chk dec payment compiled platform
    contents reserve72 hrange hpair sortTotal sortPerm dedupTotal dedupMem intoIter
    mt1 mt2 mt3 zRow returned available secret payload fatal pc H store ns k sec ms
    hpub hvar havail hsec hattempt_nonce hderef hasref hres_model hres_rust hm
    (fun mat cellsV active hc ha ⟨_, hex⟩ => by
      have hce : cellsV = cellsV0 := by have h := ok.injEq.mp (hc.symm.trans hc0); cases h; rfl
      have hae : active = active0 := by have h := ok.injEq.mp (ha.symm.trans ha0); cases h; rfl
      have hme : mat = mat0 := by
        have h := ok.injEq.mp (hex.symm.trans (congrArg Prod.snd h2_0))
        cases h; rfl
      subst hce; subst hae; subst hme; exact hbuilt0.shape)
    hd_none

/-! ## 3. Clean Stages 1–4 Success Theorem (Zero `hmat_built`, Zero `hd_sampled_canon`) -/

private theorem listN_heq_c {α : Type} :
    ∀ {n1 n2 : Nat} (v1 : Data.ListN.ListN α n1) (v2 : Data.ListN.ListN α n2),
      v1.toList = v2.toList → n1 = n2 ∧ HEq v1 v2
  | _, _, .nil, .nil, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .cons a v1', .cons b v2', h => by
      simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      obtain ⟨hn, hv⟩ := listN_heq_c v1' v2' h'
      subst hn; cases eq_of_heq hv; exact ⟨rfl, HEq.rfl⟩

private theorem slice_eq_of_val_eq_c {α : Type} {s1 s2 : Slice α} (h : s1.val = s2.val) : s1 = s2 := by
  cases s1 with
  | mk l1 v1 b1 =>
    cases s2 with
    | mk l2 v2 b2 =>
      obtain ⟨hl, hv⟩ := listN_heq_c v1 v2 h
      subst hl; cases eq_of_heq hv; rfl

private theorem vec_from_elem_29_wide_exact_spec_c :
    ∃ messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize),
      alloc.vec.from_elem
        (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
        (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) 29#usize = ok messages0 ∧
      messages0.val = List.replicate 29 (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) := by
  have hcl :
      (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone).clone
        (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) =
        ok (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) := by
    have hsp := core.array.CloneArray.clone_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone
      (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) (fun _ _ => rfl)
    obtain ⟨a, ha, heq⟩ := exists_of_wp_spec hsp
    change core.array.CloneArray.clone aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone
      (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) = _
    rw [ha, ← heq]
  have hsp := alloc.vec.from_elem_spec
    (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
    (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) 29#usize hcl
  obtain ⟨m, hm, hval⟩ := exists_of_wp_spec hsp
  exact ⟨m, hm, hval.1⟩

/-- Complete Stages 1–4 success theorem with ZERO `hmat_built` and ZERO `hd_sampled_canon`:
produces `w14 : Stage1To4SuccessWitness`, ALL emitted-side value fields of `Stage5EntryRelation`
(including `h1_pad_active_zero` and `h1_pad_inactive_sum_zero` on `COPY_ACTIVE_ROW_MASKS`),
AND ALL 5 fields of `Stage7To8Values` assigned to `gm-r2lb4`. -/
theorem stage14_success_to_stage5_clean
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (halloc : Stage4AllocSuccess)
    (returned : I3.CompileReturn32 payment compiled)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (store ns : Store)
    (sec : Secrets) (hroot : nonzero sec.root) (ms ds : List Nat)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (hattempt_nonce : attempt.mask_nonce = sourceState sec.nonce)
    (hsalt_seed : attempt.leaf_salt_seed = wrap32 (sourceState sec.saltSeed))
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState sec.root))
    (hasref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hsalt_asref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.leaf_salt_seed = ok (Array.to_slice (sourceState sec.saltSeed)))
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (true, ns))
    (hm :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      (stream H true (answer H df) 4096 initial).value = some ds) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    let hctx := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    ∃ w14 : Stage1To4SuccessWitness st payment compiled H attempt sec.nonce store,
      w14.store1 = ns ∧
      -- Stage5EntryRelation emitted-side fields
      (∀ i, i < 16 → (w14.noised_c1'.c1[i]!).val.length = 1024) ∧
      (∀ i, i < 16 → ∀ r, r < 1024 → CanonM31 (w14.noised_c1'.c1[i]!).val[r]!) ∧
      I3.MaskFramePoseidon25 w14.noised_c1' compiled ∧
      (∀ i, i < 10 → (w14.val1.mask_only_c1[i]!).val.length = 1024) ∧
      (∀ i, i < 10 → ∀ r, r < 1024 → CanonM31 (w14.val1.mask_only_c1[i]!).val[r]!) ∧
      (∀ r, r < 1024 → CanonQM31 w14.d_arr.val[r]!) ∧
      (∀ r, r < 1024 → CanonQM31 w14.g_arr.val[r]!) ∧
      (∀ r, r < 1024 → CanonQM31 w14.h1_pad_arr.val[r]!) ∧
      (∀ i : Fin 1024,
        Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) = true →
        w14.h1_pad_arr.val[i.val]! = aspis_core.field.QM31.ZERO) ∧
      Semantic.sum ((List.finRange 1024).filterMap (fun i =>
        if Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
        then none else some (qm31ToQ4 w14.h1_pad_arr.val[i.val]!))) = Semantic.zero ∧
      w14.c1_salts.val.length = 2 ^ 18 ∧
      (∀ u, u < 2 ^ 18 → w14.c1_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0x71 u))) ∧
      w14.c2_salts.val.length = 2 ^ 18 ∧
      (∀ u, u < 2 ^ 18 → w14.c2_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0xf1 u))) ∧
      PTOP.R2L.X8.DomainLevelsOk w14.domain ∧
      w14.messages0.val.length = 29 ∧
      (∀ l, l < 29 → ∀ i, i < 1024 →
        (w14.messages0.val[l]!).val[i]! = aspis_core.field.wide_exact.WideExact.ZERO) ∧
      -- Stage7To8Values fields 1–5 (gm-r2lb4)
      w14.reserved.precommit_binding = sourceState ctx.binding ∧
      w14.reserved.mask_nonce = sourceState ctx.nonce ∧
      w14.reserved.reserved_context = hctx ∧
      hctx = timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce) ∧
      w14.reserved.leaf_salt_seed = wrap32 (sourceState sec.saltSeed) := by
  intro pub pf bf ctx hctx
  let digest := answer H pf
  let binding := answer H bf
  obtain ⟨srcSeed, hsrc_new, _, hsrc_asref⟩ := zRow.new_ok (sourceState (answer H (sourceFrame ctx sec.root)))
  obtain ⟨z0, hzeroize⟩ := zRow.zeroize_ok attempt.field_mask_entropy
  obtain ⟨cellsV, active, mat, hcellsV, hactiveV, hmb, hh1_actz, h2⟩ :=
    stage2_mask_success_21345_built platform contents reserve72 hrange hpair
      sortTotal sortPerm dedupTotal dedupMem st H ctx sec.root hroot ms hm
      attempt store ns hattempt_nonce hderef hasref srcSeed hsrc_new z0 hzeroize hres_rust
  let reserved : ReservedStateOnlyAttemptSecrets :=
    { mask_nonce := attempt.mask_nonce
      precommit_binding := sourceState binding
      reserved_context := hctx
      leaf_salt_seed := attempt.leaf_salt_seed
      source_mask_seed := srcSeed }
  obtain ⟨applied, noised, happ, hinv_noised, hpos_noised, hc1_bal_each, hmo_eq, hg_eq, hh1_eq⟩ :=
    apply_pool_v1_mask_material_total platform contents reserve72 hrange hpair
      mt1 mt2 mt3 payment compiled returned cellsV active mat hmb.shape
  have hclone := state_only_trace_foundation_clone_eq compiled.semantic_c1
  have hmasks : pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS) :=
    dynamic_active_masks_match_pinned platform contents reserve72 sortTotal sortPerm dedupTotal dedupMem intoIter
  have hval_ctx : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved hctx = ok (.Ok ()) :=
    validate_pool_v1_context_timed reserved digest sec.nonce rfl hattempt_nonce
  let af := bindingFrame ctx
  let df := ExtraFrame.dSeed (answer H af) (answer H (sourceFrame ctx sec.root))
  obtain ⟨dseedZ, hdseed_new, hdseed_deref, _⟩ := zRow.new_ok (sourceState (answer H df))
  let exp0 : Profile21SourceExpander Hash :=
    { hash := H, seed := dseedZ, counter := 0#u64,
      block := Array.repeat 32#usize 0#u8, word := 8#usize }
  have hexp_new : Profile21SourceExpander.new oracleDigest H (sourceState (answer H df)) = ok exp0 := by
    unfold Profile21SourceExpander.new; rw [hdseed_new]; simp only [bind_ok]; rfl
  obtain ⟨sampled, hsampled_len, hsampled_can, h3_inner⟩ :=
    zeroFactorDProgram_4096_canon platform H ctx sec.root reserved
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hval_ctx rfl hsrc_asref exp0 hexp_new hdseed_deref ds hd
  have h3_pre : eval H (zeroFactorDWithDigestProgram H reserved hctx (fun out => .done (ok out))) =
      (reads H ([af, df] ++ (stream H true (answer H df) 4096 initial).trace),
       balanceZeroFactorD aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS sampled) := by
    unfold zeroFactorDWithDigestProgram
    rw [hmasks, result_program_ok]
    simp only [core.result.Result.map_err, result_program_ok]
    exact h3_inner
  obtain ⟨d_vec, hd_bal_ok, hd_vec_len, hd_vec_can, hd_vec_zero⟩ :=
    balanceZeroFactorD_ok_and_zero platform sampled hsampled_len hsampled_can mt3
  have h3_eval : eval H (zeroFactorDWithDigestProgram H reserved hctx (fun out => .done (ok out))) =
      (reads H ([af, df] ++ (stream H true (answer H df) 4096 initial).trace), ok (.Ok d_vec)) := by
    rw [h3_pre, hd_bal_ok]
  have h1024 : (1024#usize).val = 1024 := rfl
  have hd_len_val : d_vec.val.length = (1024#usize).val := by rw [hd_vec_len, h1024]
  let d_arr : Array aspis_core.field.QM31 1024#usize := Array.from d_vec.val hd_len_val
  have hd_arr_val : d_arr.val = d_vec.val := by simp [d_arr, Array.from_val]
  have hd_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
      core.array.from_fn 1024#usize
        (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          oracleDigest AttemptCheckInst st) d_vec = ok d_arr :=
    fun AttemptCheckInst => from_fn_closure2_eq st d_vec hd_len_val AttemptCheckInst
  have hg_len_val : applied.g.val.length = (1024#usize).val := by rw [hg_eq, hmb.shape.hg_len, h1024]
  have hh1_len_val : applied.h1_padding.val.length = (1024#usize).val := by rw [hh1_eq, hmb.shape.hh1_len, h1024]
  let g_arr : Array aspis_core.field.QM31 1024#usize := Array.from applied.g.val hg_len_val
  let h1_pad_arr : Array aspis_core.field.QM31 1024#usize := Array.from applied.h1_padding.val hh1_len_val
  have hg_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
      core.array.from_fn 1024#usize
        (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          oracleDigest AttemptCheckInst st) applied.g = ok g_arr :=
    fun AttemptCheckInst => from_fn_closure3_eq st applied.g hg_len_val AttemptCheckInst
  have hh1_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
      core.array.from_fn 1024#usize
        (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          oracleDigest AttemptCheckInst st) applied.h1_padding = ok h1_pad_arr :=
    fun AttemptCheckInst => from_fn_closure4_eq st applied.h1_padding hh1_len_val AttemptCheckInst
  have hc1_bal : prover.count_inactive_balanced (Array.to_slice noised.c1)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok 16#usize := by
    apply count_inactive_balanced_c1_16 platform
    intro i hi
    have h := hc1_bal_each i hi
    rw [Array.getElem!_Nat_eq, getElem!_pos noised.c1.val i (by rw [noised.c1.property]; exact hi)] at h
    exact h
  have hmask_bal : prover.count_inactive_balanced (Array.to_slice applied.mask_only_c1)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok 10#usize := by
    apply count_inactive_balanced_mask_only_10 platform
    intro i hi
    have h := hmb.mo_bal i hi
    rw [getElem!_pos mat.mask_only_c1.val i (by rw [mat.mask_only_c1.property]; exact hi)] at h
    simpa [hmo_eq] using h
  have hd_bal : prover.inactive_sum_k (Array.to_slice d_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    have hseq : Array.to_slice d_arr = alloc.vec.Vec.deref d_vec :=
      slice_eq_of_val_eq_c (by simp [Array.to_slice, alloc.vec.Vec.deref, Slice.from_val, hd_arr_val])
    rw [hseq]; exact hd_vec_zero
  have hg_bal : prover.inactive_sum_k (Array.to_slice g_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    have hseq : Array.to_slice g_arr = alloc.vec.Vec.deref mat.g :=
      slice_eq_of_val_eq_c (by simp [g_arr, Array.to_slice, alloc.vec.Vec.deref, Slice.from_val, Array.from_val, hg_eq])
    rw [hseq]; exact hmb.g_bal
  have hh1_bal : prover.inactive_sum_k (Array.to_slice h1_pad_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    have hseq : Array.to_slice h1_pad_arr = alloc.vec.Vec.deref mat.h1_padding :=
      slice_eq_of_val_eq_c (by simp [h1_pad_arr, Array.to_slice, alloc.vec.Vec.deref, Slice.from_val, Array.from_val, hh1_eq])
    rw [hseq]; exact hmb.h1_bal
  obtain ⟨c1_salts, hc1_len, hc1_eq, hc1_eval⟩ :=
    stage4_derive_private_salts_values platform H reserved ctx aspis_core.r0.merkle.C1_TAG sec.saltSeed
      rfl hattempt_nonce hval_ctx hsalt_asref halloc.salts_reserve (fun out => .done (ok out))
  obtain ⟨c2_salts, hc2_len, hc2_eq, hc2_eval⟩ :=
    stage4_derive_private_salts_values platform H reserved ctx aspis_core.r0.merkle.C2_TAG sec.saltSeed
      rfl hattempt_nonce hval_ctx hsalt_asref halloc.salts_reserve (fun out => .done (ok out))
  obtain ⟨domain, hdom, hdom_ok⟩ := halloc.domain_new
  obtain ⟨messages0, hmsgs, hmsgs_val⟩ := vec_from_elem_29_wide_exact_spec_c
  have h2_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => reserveAndBuildMaterialProgram st H attempt (sourceState binding) hctx store cont)
    (reserve_and_build_material_bind_law H st H attempt (sourceState binding) hctx store)
    _ (.Ok (reserved, mat), ns) h2
  have h3_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => zeroFactorDWithDigestProgram H reserved hctx cont)
    (zero_factor_d_with_digest_bind_law H H reserved hctx)
    _ (.Ok d_vec) h3_eval
  have hc1_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => derivePrivateSaltsProgram reserved hctx aspis_core.r0.merkle.C1_TAG cont)
    (derive_private_salts_bind_law H reserved hctx aspis_core.r0.merkle.C1_TAG)
    _ (.Ok c1_salts) (by simpa [eval] using hc1_eval)
  have hc2_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => derivePrivateSaltsProgram reserved hctx aspis_core.r0.merkle.C2_TAG cont)
    (derive_private_salts_bind_law H reserved hctx aspis_core.r0.merkle.C2_TAG)
    _ (.Ok c2_salts) (by simpa [eval] using hc2_eval)
  let w14 : Stage1To4SuccessWitness st payment compiled H attempt sec.nonce store :=
    { store1 := ns
      reserved := reserved
      material := mat
      r2 := _
      hreserve := fun {_} k => h2_cps _ k
      noised_c1 := compiled.semantic_c1
      hclone := hclone
      val1 := applied
      noised_c1' := noised
      happly := happ
      active_masks := aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
      hmasks := hmasks
      d_vec := d_vec
      r3 := _
      hd_prog := fun {_} k => h3_cps _ k
      d_arr := d_arr
      hd_len := UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len_val] using hd_len_val)
      hd_fn := fun {_} inst => hd_fn inst
      hg_len := UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len_val] using hg_len_val)
      hh1_len := UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len_val] using hh1_len_val)
      g_arr := g_arr
      h1_pad_arr := h1_pad_arr
      hg_fn := fun {_} inst => hg_fn inst
      hh1_fn := fun {_} inst => hh1_fn inst
      hc1_bal := hc1_bal
      hmask_bal := hmask_bal
      hd_bal := hd_bal
      hg_bal := hg_bal
      hh1_bal := hh1_bal
      hq_zero_eq := qm31_zero_eq_zero
      c1_salts := c1_salts
      c2_salts := c2_salts
      r4_c1 := _
      r4_c2 := _
      hc1_salts := fun {_} k => hc1_cps _ k
      hc2_salts := fun {_} k => hc2_cps _ k
      domain := domain
      hdom := hdom
      messages0 := messages0
      hmsgs := hmsgs }
  have hh1_can : ∀ r, r < 1024 → CanonQM31 w14.h1_pad_arr.val[r]! := by
    intro r hr
    change CanonQM31 (Array.from applied.h1_padding.val hh1_len_val).val[r]!
    rw [Array.from_val, hh1_eq, getElem!_pos _ r (by rw [hmb.shape.hh1_len]; exact hr)]
    exact hmb.h1_can _ (List.getElem_mem _)
  have hh1_actz_arr : ∀ i : Fin 1024,
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) = true →
      w14.h1_pad_arr.val[i.val]! = aspis_core.field.QM31.ZERO := by
    intro i htb
    change (Array.from applied.h1_padding.val hh1_len_val).val[i.val]! = aspis_core.field.QM31.ZERO
    rw [Array.from_val, hh1_eq]
    exact hh1_actz i.val i.isLt (by rw [hmb.shape.hmatch i.val i.isLt]; exact htb)
  have hh1_inact_sum : Semantic.sum ((List.finRange 1024).filterMap (fun i =>
      if Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
      then none else some (qm31ToQ4 w14.h1_pad_arr.val[i.val]!))) = Semantic.zero :=
    h1_pad_inactive_sum_zero_of_emitted platform h1_pad_arr hh1_can hh1_bal
  refine ⟨w14, rfl, ?_, ?_, hpos_noised, ?_, ?_, ?_, ?_, hh1_can, hh1_actz_arr, hh1_inact_sum,
    hc1_len, ?_, hc2_len, ?_, hdom_ok, ?_, ?_, rfl, hattempt_nonce, rfl, rfl, hsalt_seed⟩
  · exact fun i hi => (hinv_noised i hi).1
  · intro i hi r hr
    have hlen_i := (hinv_noised i hi).1
    rw [getElem!_pos _ r (by rw [hlen_i]; exact hr)]
    exact (hinv_noised i hi).2 _ (List.getElem_mem _)
  · intro i hi
    change (applied.mask_only_c1[i]!).val.length = 1024
    rw [hmo_eq, Array.getElem!_Nat_eq]; exact hmb.shape.hmo_len i hi
  · intro i hi r hr
    change CanonM31 (applied.mask_only_c1[i]!).val[r]!
    rw [hmo_eq, Array.getElem!_Nat_eq]
    have hlen_i := hmb.shape.hmo_len i hi
    rw [getElem!_pos _ r (by rw [hlen_i]; exact hr)]
    exact hmb.mo_can i hi _ (List.getElem_mem _)
  · intro r hr
    change CanonQM31 d_arr.val[r]!
    rw [hd_arr_val, getElem!_pos d_vec.val r (by rw [hd_vec_len]; exact hr)]
    exact hd_vec_can _ (List.getElem_mem _)
  · intro r hr
    change CanonQM31 (Array.from applied.g.val hg_len_val).val[r]!
    rw [Array.from_val, hg_eq, getElem!_pos _ r (by rw [hmb.shape.hg_len]; exact hr)]
    exact hmb.g_can _ (List.getElem_mem _)
  · intro u hu
    have htag : sourceByte aspis_core.r0.merkle.C1_TAG = 0x71 := by
      unfold sourceByte aspis_core.r0.merkle.C1_TAG; decide
    simpa [htag] using hc1_eq u hu
  · intro u hu
    have htag : sourceByte aspis_core.r0.merkle.C2_TAG = 0xf1 := by
      unfold sourceByte aspis_core.r0.merkle.C2_TAG; decide
    simpa [htag] using hc2_eq u hu
  · rw [hmsgs_val, List.length_replicate]
  · intro l hl i hi
    rw [hmsgs_val, getElem!_pos _ l (by rw [List.length_replicate]; exact hl), List.getElem_replicate]
    rw [Array.repeat_val, getElem!_pos _ i (by rw [List.length_replicate, h1024]; exact hi), List.getElem_replicate]

/-! ## 4. Direct Constructors for `Stage5EntryRelation` and `Stage7To8Values` -/

private theorem pvCanonM31_of_glue {x : aspis_core.field.M31} (hx : CanonM31 x) :
    PVQM31.CanonM31 x := hx

private theorem pvCanonQM31_of_glue {q : aspis_core.field.QM31} (hq : CanonQM31 q) :
    PVQM31.CanonQM31 q := ⟨⟨hq.1, hq.2.1⟩, ⟨hq.2.2.1, hq.2.2.2⟩⟩

/-- Packages `stage14_success_to_stage5_clean` directly into `PTOP.R2L.S57.Stage5EntryRelation`
for any model `(ready, pad)` aligned with the Stage 2–4 outputs. -/
theorem stage5_entry_relation_of_stage14
    {st : StateOnlyMaskNonceStore Store}
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {H : Hash} {attempt : StateOnlyAttemptSecrets} {store : Store}
    {sec : Secrets} {ctx : Context}
    (w14 : Stage1To4SuccessWitness st payment compiled H attempt sec.nonce store)
    (ready : Ready) (pad : Semantic.Padding)
    (hnc_len : ∀ i, i < 16 → (w14.noised_c1'.c1[i]!).val.length = 1024)
    (hnc_can : ∀ i, i < 16 → ∀ r, r < 1024 → CanonM31 (w14.noised_c1'.c1[i]!).val[r]!)
    (hnc_pos : I3.MaskFramePoseidon25 w14.noised_c1' compiled)
    (hmo_len : ∀ i, i < 10 → (w14.val1.mask_only_c1[i]!).val.length = 1024)
    (hmo_can : ∀ i, i < 10 → ∀ r, r < 1024 → CanonM31 (w14.val1.mask_only_c1[i]!).val[r]!)
    (hd_can : ∀ r, r < 1024 → CanonQM31 w14.d_arr.val[r]!)
    (hg_can : ∀ r, r < 1024 → CanonQM31 w14.g_arr.val[r]!)
    (hh1_can : ∀ r, r < 1024 → CanonQM31 w14.h1_pad_arr.val[r]!)
    (hh1_actz : ∀ i : Fin 1024,
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) = true →
      w14.h1_pad_arr.val[i.val]! = aspis_core.field.QM31.ZERO)
    (hh1_inact_sum : Semantic.sum ((List.finRange 1024).filterMap (fun i =>
      if Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
      then none else some (qm31ToQ4 w14.h1_pad_arr.val[i.val]!))) = Semantic.zero)
    (hc1_len : w14.c1_salts.val.length = 2 ^ 18)
    (hc1_eq : ∀ u, u < 2 ^ 18 → w14.c1_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0x71 u)))
    (hc2_len : w14.c2_salts.val.length = 2 ^ 18)
    (hc2_eq : ∀ u, u < 2 ^ 18 → w14.c2_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0xf1 u)))
    (hdom_ok : PTOP.R2L.X8.DomainLevelsOk w14.domain)
    (hmsg_len : w14.messages0.val.length = 29)
    (hmsg_zero : ∀ l, l < 29 → ∀ i, i < 1024 →
      (w14.messages0.val[l]!).val[i]! = aspis_core.field.wide_exact.WideExact.ZERO)
    -- Pure model-alignment links for this payment's `ready` and `pad`
    (hready_c1 : ∀ u, u < 2 ^ 18 → ready.c1Salt u = answer H (saltFrame H ctx sec.saltSeed 0x71 u))
    (hready_c2 : ∀ u, u < 2 ^ 18 → ready.c2Salt u = answer H (saltFrame H ctx sec.saltSeed 0xf1 u))
    (hpad_active : ∀ i : Fin 1024, pad.active i =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16))
    (hpad_vals : ∀ i : Fin 1024, qm31ToQ4 w14.h1_pad_arr.val[i.val]! = pad.values i)
    (hc1_pay : ∀ u, u < 2 ^ 18 →
      emittedC1FibreBytes w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.domain w14.messages0 u =
        ready.payload u) :
    Stage5EntryRelation payment compiled w14.noised_c1' w14.val1.mask_only_c1
      w14.d_arr w14.g_arr w14.h1_pad_arr w14.c1_salts w14.c2_salts
      w14.domain w14.messages0 ready pad where
  noised_c1_len := hnc_len
  noised_c1_canon := fun i hi r hr => pvCanonM31_of_glue (hnc_can i hi r hr)
  noised_c1_poseidon := hnc_pos
  mask_only_len := hmo_len
  mask_only_canon := fun i hi r hr => pvCanonM31_of_glue (hmo_can i hi r hr)
  d_canon := fun r hr => pvCanonQM31_of_glue (hd_can r hr)
  g_canon := fun r hr => pvCanonQM31_of_glue (hg_can r hr)
  h1_pad_canon := fun r hr => pvCanonQM31_of_glue (hh1_can r hr)
  h1_pad_matches := hpad_vals
  h1_pad_active_zero := fun i ha => hh1_actz i (by rw [← hpad_active i]; exact ha)
  h1_pad_inactive_sum_zero := by
    have hcongr : (List.finRange 1024).filterMap (fun i =>
        if pad.active i then none else some (pad.values i)) =
      (List.finRange 1024).filterMap (fun i =>
        if Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
        then none else some (qm31ToQ4 w14.h1_pad_arr.val[i.val]!)) := by
      apply List.filterMap_congr
      intro i _
      rw [hpad_active i, hpad_vals i]
    rw [hcongr]; exact hh1_inact_sum
  c1_salts_len := hc1_len
  c1_salts_eq := fun u hu => by rw [hready_c1 u hu]; exact hc1_eq u hu
  c2_salts_len := hc2_len
  c2_salts_eq := fun u hu => by rw [hready_c2 u hu]; exact hc2_eq u hu
  domain_ok := hdom_ok
  messages0_len := hmsg_len
  messages0_zero := hmsg_zero
  c1_payload_eq := hc1_pay

/-- The 5 fields of `PTOP.R2L.S8.Stage7To8Values` owned by Stages 1–4 (`gm-r2lb4`):
`precommit_binding_eq`, `mask_nonce_eq`, `reserved_context_eq`, `context_eq`, and `salt_seed_eq`. -/
structure Stage7To8Fields1To5
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (ctx : Context)
    (saltSeed : State) : Prop where
  precommit_binding_eq : reserved.precommit_binding = sourceState ctx.binding
  mask_nonce_eq : reserved.mask_nonce = sourceState ctx.nonce
  reserved_context_eq : reserved.reserved_context = context
  context_eq : context = timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
  salt_seed_eq : reserved.leaf_salt_seed = wrap32 (sourceState saltSeed)

/-- Constructs `Stage7To8Fields1To5` directly from `stage14_success_to_stage5_clean`. -/
theorem stage7_to_8_fields1to5_of_stage14
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {ctx : Context} {saltSeed : State}
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hrctx : reserved.reserved_context = context)
    (hctx : context = timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
    (hsalt : reserved.leaf_salt_seed = wrap32 (sourceState saltSeed)) :
    Stage7To8Fields1To5 wrap32 reserved context ctx saltSeed where
  precommit_binding_eq := hbind
  mask_nonce_eq := hnonce
  reserved_context_eq := hrctx
  context_eq := hctx
  salt_seed_eq := hsalt

#print axioms h1_pad_inactive_sum_zero_of_emitted
#print axioms stage13_exit_d_exhausted_target_clean
#print axioms stage14_success_to_stage5_clean
#print axioms stage5_entry_relation_of_stage14
#print axioms stage7_to_8_fields1to5_of_stage14

end PTOP.R2L.Glue
