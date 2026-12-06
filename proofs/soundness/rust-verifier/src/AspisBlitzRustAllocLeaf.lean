import AspisBlitzRustAllocFilter

/-! Wave 17 (allocation): Leaf and fold converse theorems under `VerifierSevenAllocsOK`
instead of `ProposedVerifierTryReserveExactSuccess25015`.
Each theorem uses only the exact static `try_reserve_exact` witnesses from `VerifierSevenAllocsOK`
and the adopted `tryReserveExact` preservation contract. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustAlloc
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Relation AspisRefine.Messages
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisV8R15.ExactTowerBase AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustConvW4 AspisBlitzRustConvW6

theorem parseSummed_source_cut_alloc
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : VerifierSevenAllocsOK)
    (proof : Slice U8) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed) :
    verifier.candidate.one_tx.parse_packed_shape proof = .ok (.Ok ()) ∧
    verifier.candidate.canonical_scan proof = .ok (.Ok ()) ∧
    ∃ scratch source,
      aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8 = .ok (.Ok scratch) ∧
      Parser.packedAllocatedParsePath proof scratch source ∧
      Parser.abstractPackedParsed proof source = parsed ∧
      ∀ (H : Bytes → State) (pub : Join.Public) (g : Array aspis_core.field.wide_exact.WideExact 29#usize),
        verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE g =
          Parser.preparePackedAfterPrefix (dig H) pub () .NONE g source := by
  obtain ⟨scratch, hscratch, _⟩ := filled_of_try_reserve_exact ContractReserve
    core.marker.CopyU8 14759#usize 0#u8 rfl hAlloc.1
  have hp' : AspisOneTx.parseSummed (Parser.modelBytes proof) = some parsed := hp
  obtain ⟨source, hcut, habs⟩ := (Parser.allocated_cut_parse_iff ContractNe proof scratch
    (Parser.filled_scratch_length scratch hscratch) parsed).mpr hp'
  refine ⟨hcut.1, hcut.2.1, scratch, source, hscratch, hcut, habs, ?_⟩
  intro H pub g
  exact Parser.prepare_packed_allocated_cut (dig H) pub proof () .NONE g scratch source hscratch hcut

theorem claims_converse_alloc
    (hAlloc : VerifierSevenAllocsOK)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (box3 : ProposedClaimsBoxArray3Success)
    (p : r1_wire.Prefix) (vr : r1_wire.ValidatedRecord)
    (c0 c1 c2 : Array aspis_core.field.QM31 29#usize)
    (hvr : r1_wire.Prefix.validated_record p 25#u8 = .ok (.Ok vr))
    (h0 : r1_wire.ValidatedRecord.decode_k 29#usize vr 0#usize = .ok (.Ok c0))
    (h1 : r1_wire.ValidatedRecord.decode_k 29#usize vr 29#usize = .ok (.Ok c1))
    (h2 : r1_wire.ValidatedRecord.decode_k 29#usize vr 58#usize = .ok (.Ok c2)) :
    ∃ claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize,
      r1_semantic.claims p = .ok (.Ok claims) ∧
      ∀ j : Fin 3, arrayAt claims j = ![c0, c1, c2] j := by
  let zero29 := Array.repeat 29#usize aspis_core.field.QM31.ZERO
  obtain ⟨vec, hvec, hveclen⟩ := filled_of_try_reserve_exact reserve
    (Array.Insts.CoreMarkerCopy 29#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
    3#usize zero29 (qm31_array_clone 29#usize zero29) hAlloc.2.1
  obtain ⟨box, hbox, hboxlen⟩ := box3.1 vec hveclen
  obtain ⟨seed, hseed⟩ := box3.2 box hboxlen
  let s1 := Aeneas.Std.Array.set seed 0#usize c0
  let s2 := Aeneas.Std.Array.set s1 1#usize c1
  let s3 := Aeneas.Std.Array.set s2 2#usize c2
  refine ⟨s3, ?_, ?_⟩
  · unfold r1_semantic.claims
    rw [hvr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine (first_bind_return _ _ _).2 ⟨.Ok vec, hvec, ?_⟩
    simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    refine (first_bind_return _ _ _).2 ⟨box, hbox, ?_⟩
    refine (first_bind_return _ _ _).2 ⟨.Ok seed, hseed, ?_⟩
    simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, h0]
    rw [Array.index_mut_usize, array_index_at seed 0#usize (by scalar_tac)]
    simp! only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, uncurry, h1,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [Array.index_mut_usize, array_index_at s1 1#usize (by scalar_tac)]
    simp! only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, uncurry, h2,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [array_update_at s2 2#usize (by scalar_tac), bind_ok]
  · intro j
    fin_cases j <;> simp [s3, s2, s1, arrayAt_set]

theorem coefficients_success_alloc (hAlloc : VerifierSevenAllocsOK)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry)
    (hs : g.start.val = 0) (lg : g.inverses.val.length = 22)
    (cg : ∀ j (hj : j < 22) (k : Fin 5), CanonM31
      ((g.inverses.val[j]'(by omega)).val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients rho g = .ok (.Ok out) := by
  obtain ⟨l, hl, ll⟩ := filled_of_try_reserve_exact reserve
    (Array.Insts.CoreMarkerCopy 6#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
    22#usize (Array.repeat 6#usize aspis_core.field.QM31.ZERO)
    (qm31_array_clone 6#usize _) hAlloc.2.2.1
  obtain ⟨c, hc, lc⟩ := filled_of_try_reserve_exact reserve
    (Array.Insts.CoreMarkerCopy 4#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
    22#usize (Array.repeat 4#usize aspis_core.field.QM31.ZERO)
    (qm31_array_clone 4#usize _) hAlloc.2.2.2.1
  obtain ⟨p, hp, lp⟩ := filled_of_try_reserve_exact reserve
    aspis_core.field.QM31.Insts.CoreMarkerCopy
    22#usize aspis_core.field.QM31.ZERO (by rfl) hAlloc.2.2.2.2.1
  change l.val.length = 22 at ll
  change c.val.length = 22 at lc
  change p.val.length = 22 at lp
  obtain ⟨l1, c1, p1, hloop, _, _, _, _⟩ := first_coefficients_loop rho aspis_core.field.QM31.ONE
    g 0#usize l c p cr qm31_one_canon (by decide) hs lg ll lc lp cg
    (by simpa only [UScalar.ofNatCore_val_eq, pow_zero] using absQM31_one)
    (by intro j hj; change j < 0 at hj; omega)
  refine ⟨⟨c1, l1, p1⟩, ?_⟩
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients
  try dsimp only
  simp only [aspis_r1_cost_probe.compact.QUERIES]
  refine (first_bind_return _ _ _).2 ⟨.Ok l, hl, ?_⟩
  simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
  try dsimp only
  refine (first_bind_return _ _ _).2 ⟨.Ok c, hc, ?_⟩
  simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
  try dsimp only
  refine (first_bind_return _ _ _).2 ⟨.Ok p, hp, ?_⟩
  simp! only [
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, hloop]

theorem base_lanes_success_alloc (hAlloc : VerifierSevenAllocsOK)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight openings circle = .ok (.Ok out) := by
  obtain ⟨raw, hraw, lr⟩ := filled_of_try_reserve_exact reserve core.marker.CopyU64
    416#usize 0#u64 (by rfl) hAlloc.2.2.2.2.2.1
  change alloc.vec.Vec U64 at raw
  change raw.val.length = 416 at lr
  have eraw := first_heap_filled_u64 reserve 416#usize 0#u64 raw hraw
  let init : Array U64 416#usize := Array.from raw.val (by simpa using lr)
  have iz (a : Fin 26) (b c : Fin 4) : firstBaseAt init a b c = 0#u64 := by
    have hb := first_base_index_bound a b c
    have hraw' : firstBaseIndex a b c < raw.val.length := by rw [lr]; exact hb
    have h := congrArg (fun xs : List U64 => xs[firstBaseIndex a b c]?) eraw
    simp only [List.getElem?_replicate, UScalar.ofNatCore_val_eq, if_pos hb] at h
    rw [List.getElem?_eq_getElem hraw'] at h
    simpa only [firstBaseAt, init, Array.from_val] using Option.some.inj h
  obtain ⟨mid, hacc, _, _⟩ := first_base_accumulate_refines init openings circle hlen hcircle scan cc (by
    intro a b c
    rw [iz a b c]
    decide)
  obtain ⟨seed, hseed, lseed⟩ := filled_of_try_reserve_exact reserve
    (Array.Insts.CoreMarkerCopy 4#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
    26#usize (Array.repeat 4#usize aspis_core.field.QM31.ZERO) (qm31_array_clone 4#usize _)
    hAlloc.2.2.2.2.2.2
  change alloc.vec.Vec (Array aspis_core.field.QM31 4#usize) at seed
  change seed.val.length = 26 at lseed
  have eb := first_base_storage_back raw lr mid
  obtain ⟨result, ho, _, _⟩ := first_base_output_refines mid (firstBaseVec mid) seed
    (by simp only [firstBaseVec, alloc.vec.Vec.from_val]) lseed
  have mul : Usize.wrapping_mul 26#usize 16#usize = 416#usize := by
    apply UScalar.val_eq_imp
    rw [geometry_small_mul]
    · rfl
    · decide
  have hs : raw.slice.len = 416#usize := by
    apply UScalar.val_eq_imp
    change raw.val.length = 416
    exact lr
  refine ⟨result, ?_⟩
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight
  simp only [mul, bind_lift]
  refine (first_bind_return _ _ _).2 ⟨.Ok raw, hraw, ?_⟩
  simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_eq, pure_tc_eq,
    core.array.TryFromMutArraySlice.try_from, hs, _root_.dite_true]
  change Aeneas.Std.bind (aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate init openings circle) _ = _
  rw [hacc]
  simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine (first_bind_return _ _ _).2 ⟨.Ok seed, hseed, ?_⟩
  simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.map_err]
  change Aeneas.Std.bind
    (aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0
      ⟨0#usize, 26#usize⟩ (⟨firstBaseMutBack raw (.Ok mid)⟩ : alloc.vec.Vec U64) seed) _ = _
  rw [eb, ho]
  simp only [bind_ok]

theorem fold_sums_success_alloc (hAlloc : VerifierSevenAllocsOK)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (hlen : openings.val.length = 22 * 832)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (ca : ∀ j : Fin 2, CanonE (alpha.val[j.val]'(by simp; omega)))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (cg : ∀ j : Fin 29, CanonE (g.val[j.val]'(by simp)))
    (geometry : verifier.QueryGeometry)
    (hg : verifier.QueryGeometry.for_range queries 0#usize 22#usize = .ok (.Ok geometry))
    (sb : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j
      (first_base_window_bound openings (by omega) j)))
    (se : ∀ w : Fin 3, ∀ j : Fin 22, FirstExtensionScan (firstQuery608 openings j
      (first_extension_window_bound openings (by omega) j)) w.val)
    (sr : ∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val * 832) 832))
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (gm : ∀ (i : Usize) (hi : i.val < 22), ∃ a : Array aspis_core.field.M31 5#usize,
      verifier.QueryGeometry.for_query geometry i = .ok a ∧ ∀ k : Fin 5,
        CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) = (modelGeometry (q ⟨i.val, hi⟩) k)⁻¹)
    (hf : ∀ i : Fin 22, ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings i.val)) k.val)) =
        some (d.V (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q i)) k)))
    (ea : absE (alpha.val[1]'(by simp)) = d.alpha1) :
    ∃ sums, verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry .NONE = .ok (.Ok sums) := by
  have dom := (geometry_for_range_success_iff queries 0#usize 22#usize).mp ⟨geometry, hg⟩
  obtain ⟨geo, hgeo, gs, lg, lz, eg, ez⟩ := geometry_for_range_refines queries 0#usize 22#usize
    (by decide) (by decide) dom.2.2
  have same : geo = geometry := by simpa only [hg, Result.ok.injEq, core.result.Result.Ok.injEq] using hgeo.symm
  subst geo
  obtain ⟨coeff, hcoeff⟩ := coefficients_success_alloc hAlloc reserve rho cr geometry
    (by rw [gs]; rfl) (by simpa using lg)
    (by intro j hj k; simpa only [List.slice, List.take_of_length_le (show queries.val.length ≤ 22 by simp)] using (eg j hj k).1)
  obtain ⟨lc, lp, cdata⟩ := first_physical_coefficients reserve queries rho cr geometry coeff hg hcoeff
  have ls : 22 ≤ (alloc.vec.Vec.deref coeff.circle).val.length := by simpa only [first_vec_deref_val] using lc.ge
  have cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31
      (((alloc.vec.Vec.deref coeff.circle).val[j.val]'(Nat.lt_of_lt_of_le j.isLt ls)).val[k.val]'(by simp)) := by
    intro j k; simpa only [first_vec_deref_val] using ((cdata j).2.2 k).1
  obtain ⟨base, hbase⟩ := base_lanes_success_alloc hAlloc reserve openings _ (by omega) ls sb cc
  have hl : 18304 ≤ openings.val.length := by omega
  obtain ⟨lb, bdata⟩ := first_physical_base_rows reserve openings hl queries rho cr geometry coeff base hg hcoeff sb hbase
  have lbs : 26 ≤ (alloc.vec.Vec.deref base).val.length := by simpa only [first_vec_deref_val] using lb.ge
  have bc : ∀ j : Fin 26, ∀ k : Fin 4, CanonQM31
      (((alloc.vec.Vec.deref base).val[j.val]'(Nat.lt_of_lt_of_le j.isLt lbs)).val[k.val]'(by simp)) := by
    intro j k
    have h := (bdata j k).1
    rw [first_base_output_get base lb j k] at h
    simpa only [first_vec_deref_val] using h
  obtain ⟨zero, hzero, nzero, bzero, vzero⟩ := first_e_new
  let dots := Array.make 4#usize [zero, zero, zero, zero]
  have seed : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val = 0 ∧ FirstEBound (dots.val[k.val]'(by simp)) := by
    intro k; fin_cases k <;> exact ⟨nzero, bzero⟩
  obtain ⟨fb, hfb, vb⟩ := first_base_contraction_refines dots g (alloc.vec.Vec.deref base) lbs 0 (by decide)
    (fun j => cg ⟨j.val, by omega⟩) bc (fun k => (seed k).1) (fun k => (seed k).2)
  have ext (w : Fin 3) := first_extension_lane_refines openings (alloc.vec.Vec.deref coeff.circle)
    (Usize.ofNatCore w.val (by have := w.isLt; scalar_tac)) (by simpa using w.isLt) (by omega) ls (se w) cc
  obtain ⟨ex0, he0, ce0⟩ := ext ⟨0, by decide⟩
  obtain ⟨ex1, he1, ce1⟩ := ext ⟨1, by decide⟩
  obtain ⟨ex2, he2, ce2⟩ := ext ⟨2, by decide⟩
  change verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) 0#usize = .ok (.Ok ex0) at he0
  change verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) 1#usize = .ok (.Ok ex1) at he1
  change verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) 2#usize = .ok (.Ok ex2) at he2
  let ex := Array.make 3#usize [ex0, ex1, ex2]
  have cex : ∀ w : Fin 3, ∀ k : Fin 4, CanonQM31 ((ex.val[w.val]'(by simp)).val[k.val]'(by simp)) := by
    intro w k; fin_cases w
    · exact (ce0 k).1
    · exact (ce1 k).1
    · exact (ce2 k).1
  obtain ⟨fx, hfx, vx⟩ := first_extension_contraction_refines fb g ex 26 (by decide)
    (fun w => cg ⟨26 + w.val, by omega⟩) cex (fun k => by simpa using (vb k).1) (fun k => (vb k).2.1)
  obtain ⟨values, hvalues, cv⟩ := first_finish_e4 fx
  obtain ⟨lhs, hlhs, _, _⟩ := first_cubic_refines (alpha.val[0]'(by simp)) values (ca ⟨0, by decide⟩)
    (by intro x hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact (cv ⟨j, by simpa using hj⟩).1)
  obtain ⟨fresh, second, right, values2, rhs2, hfresh, hsecond, hvalues2, hrhs2, _, _⟩ := second_fold_model
    openings queries rho cr geometry q d hlen gm hf coeff hcoeff _ (ca ⟨1, by decide⟩) ea
  have fresh_eq : fresh = zero := Result.ok_injective (hfresh.symm.trans hzero)
  subst fresh
  obtain ⟨rhs1, hrhs1, _, _⟩ := first_rhs1_refines openings queries coeff geometry dots second right hl lp.ge sr
    (fun j => (cdata j).1) (by simpa only [hzero, bind_tc_eq, bind_ok, dots] using hsecond)
  have len : Slice.len openings = 18304#usize := by apply UScalar.val_eq_imp; simpa only [Slice.len_val, UScalar.ofNatCore_val_eq] using hlen
  have mul : Usize.wrapping_mul compact.QUERIES 832#usize = 18304#usize := by
    apply UScalar.val_eq_imp
    rw [geometry_small_mul]
    · simp only [compact.QUERIES, UScalar.ofNatCore_val_eq]
    · simpa only [compact.QUERIES, UScalar.ofNatCore_val_eq] using (by decide : 22 * 832 < 4294967296)
  have ar (i : Usize) (hi : i.val < 2) : Array.index_usize alpha i = .ok (alpha.val[i.val]'(by simp; omega)) := by simp [Array.index_usize, hi]
  change verifier.candidate.one_tx.first_fold_base (Array.make 4#usize [zero, zero, zero, zero]) g
    (alloc.vec.Vec.deref base) = .ok (.Ok (), fb) at hfb
  change verifier.candidate.one_tx.first_fold_extension fb g (Array.make 3#usize [ex0, ex1, ex2]) = .ok (.Ok (), fx) at hfx
  refine ⟨⟨lhs, rhs1, rhs2⟩, ?_⟩
  unfold verifier.candidate.one_tx.fold_sums
  simp! only [Parser.opening_bytes, bind_lift, bind_tc_eq, bind_ok, mul, len, bne_self_eq_false,
    Bool.false_eq_true, ite_false, hcoeff, hzero, hbase, hfb, he0, he1, he2, hfx, hvalues, hlhs,
    hsecond, hvalues2, hrhs2, hrhs1, ar 0#usize (by decide), ar 1#usize (by decide),
    verifier.candidate.one_tx.Hook.note, core.result.Result.Insts.CoreOpsTry.branch, UScalar.ofNatCore_val_eq]

theorem first_fold_converse_alloc (hAlloc : VerifierSevenAllocsOK)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (hlen : openings.val.length = 22 * 832)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (ca : ∀ j : Fin 2, CanonE (alpha.val[j.val]'(by simp; omega)))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (gamma : aspis_core.field.wide_exact.WideExact) (cgamma : CanonE gamma)
    (hpowers : weights.powers 29#usize gamma = .ok g)
    (geometry : verifier.QueryGeometry)
    (hg : verifier.QueryGeometry.for_range queries 0#usize 22#usize = .ok (.Ok geometry))
    (sb : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j
      (first_base_window_bound openings (by omega) j)))
    (se : ∀ w : Fin 3, ∀ j : Fin 22, FirstExtensionScan (firstQuery608 openings j
      (first_extension_window_bound openings (by omega) j)) w.val)
    (sr : ∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val * 832) 832))
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (gm : ∀ (i : Usize) (hi : i.val < 22), ∃ a : Array aspis_core.field.M31 5#usize,
      verifier.QueryGeometry.for_query geometry i = .ok a ∧ ∀ k : Fin 5,
        CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) = (modelGeometry (q ⟨i.val, hi⟩) k)⁻¹)
    (hf : ∀ i : Fin 22, ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings i.val)) k.val)) =
        some (d.V (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q i)) k)))
    (ea : absE (alpha.val[1]'(by simp)) = d.alpha1)
    (hq : ∀ j : Fin 22, (queries.val[j.val]'(by simp)).val = (q j).val)
    (halpha : absE (alpha.val[0]'(by simp)) = d.alpha0)
    (hgamma : absE gamma = d.gamma)
    (hw : FirstInitialRepresentation openings (by omega) q d)
    (hv : FirstSelectedRepresentation openings queries q d)
    (model : AspisAcceptance.FirstBatch (algebraMap QM31Exact AspisWideTower.WideExact) (absQM31 rho) d q) :
    ∃ sums, verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry .NONE = .ok (.Ok sums) ∧
      core.cmp.PartialEq.ne.trait_default
        aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact sums.lhs1 sums.rhs1 = .ok false := by
  have gp := first_gamma_producer gamma cgamma g hpowers
  obtain ⟨sums, hsums⟩ := fold_sums_success_alloc hAlloc reserve openings hlen queries rho cr alpha ca
    g (fun j => (gp j).1) geometry hg sb se sr q d gm hf ea
  exact ⟨sums, hsums, AspisBlitzRustConvW2.first_fold_comparison_converse reserve openings (by omega)
    queries rho cr alpha (ca ⟨0, by decide⟩) g gamma cgamma hpowers geometry hg sb se sr sums hsums
    q d hq halpha hgamma hw hv model⟩

#check @parseSummed_source_cut_alloc
#check @claims_converse_alloc
#check @first_fold_converse_alloc
end AspisBlitzRustAlloc
end
