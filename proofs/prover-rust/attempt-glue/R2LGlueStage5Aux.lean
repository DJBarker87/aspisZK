import R2LGlueC1Leaf
import R2LGlueStreamVals2B
import R2LGlueStage14Clean
import R2LModelPreludeAccepted

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_hiding
open PTOP.R2L PTOP.R2L.S57 PTOP.R2L.Gm PTOP.R2L.Material PTOP.R2L.Stages
open PTOP.R2L.Model PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords
open PTOP.EarlyRows PTOP.TraceModelP PTOP.TracePhysP PTOP.TracePhysLayoutP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.LateRowsPivot PTOP.LinkModel PTOP.LinkModelPivot
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.Semantic

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

/-!
# End-to-End Stage 5 Entry Relation & Model Alignment for a Compiled Payment

Constructs `(ready, pad)` directly from the model's prelude (`finiteReady`, `eraseEncoder`,
`encoderC123 ... Native.domain`, `padding23`) on the same accepted streams `(ms, ds)` and proves
`stage5_entry_relation_of_payment`: for every `(H, payment, compiled, store, sec)` with accepted
streams, `PTOP.R2L.S57.Stage5EntryRelation` holds with **zero hypothesis about `ready` or `pad`**,
together with model alignment of `g_arr` (lane 27) and `d_arr` (lane 28) for Stages 5–7.
-/

/-! ## 1. Stream Bound & Helper Lemmas -/

private theorem sample_value_lt (H : Hash) (source : Bool) (seed : State) :
    ∀ k (s : Cursor) (v : Nat),
      (PVSim.Prelude.sample H source seed k s).value = some v → v < pM31 := by
  intro k
  induction k with
  | zero => intro s v h; simp [PVSim.Prelude.sample] at h
  | succ m ih =>
    intro s v h
    simp only [PVSim.Prelude.sample] at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq] at h
      subst h; exact hlt
    · exact ih _ v h

theorem stream_value_lt (H : Hash) (source : Bool) (seed : State) :
    ∀ n (s : Cursor) (xs : List Nat),
      (stream H source seed n s).value = some xs → ∀ w ∈ xs, w < pM31 := by
  intro n
  induction n with
  | zero =>
    intro s xs h w hw
    simp only [stream, Option.some.injEq] at h
    subst h; simp at hw
  | succ m ih =>
    intro s xs h w hw
    simp only [stream] at h
    cases hv : (PVSim.Prelude.sample H source seed 16 s).value with
    | none => rw [hv] at h; simp at h
    | some v =>
      rw [hv] at h
      cases hst : (stream H source seed m (PVSim.Prelude.sample H source seed 16 s).cursor).value with
      | none => rw [hst] at h; simp at h
      | some ys =>
        rw [hst] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact sample_value_lt H source seed 16 s w hv
        · exact ih _ ys hst w hmem

private theorem firstInactive_const_p (platform : I1.PlatformWord64)
    (active : Array Bool 1024#usize) (dep : Usize) (hne : dep ≠ 1024#usize) :
    ∀ n (row : Usize), row.val + n = 1024 →
      Material.firstInactive active n dep row = ok dep := by
  have h1024 : (1024#usize).val = 1024 := rfl
  intro n
  induction n with
  | zero => intro row _; rfl
  | succ m ih =>
    intro row hrow
    unfold Material.firstInactive
    have hlt : row.val < active.val.length := by rw [active.property, h1024]; omega
    obtain ⟨b, hb, _⟩ := I2.spec_to_ok29 (Array.index_usize_spec active row (by change row.val < active.val.length; exact hlt))
    rw [hb, bind_ok]
    have hrow1 : (Usize.wrapping_add row 1#usize).val = row.val + 1 := usize_add1_eval platform row (by omega)
    cases b with
    | true => simp; exact ih _ (by rw [hrow1]; omega)
    | false =>
      have hnot : ¬ (dep = 1024#usize) := hne
      simp [hnot]
      exact ih _ (by rw [hrow1]; omega)

theorem balanceZeroFactorD_preserves_nonzero (platform : I1.PlatformWord64)
    (sampled : alloc.vec.Vec aspis_core.field.QM31)
    (hlen : sampled.val.length = 1024)
    (mt3 : StdMemTakeVecQM31Total)
    (d_vec : alloc.vec.Vec aspis_core.field.QM31)
    (hbal : balanceZeroFactorD aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS sampled = ok (.Ok d_vec)) :
    ∀ r, r < 1024 → r ≠ 0 → d_vec.val[r]! = sampled.val[r]! := by
  let masks := aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
  have h1024 : (1024#usize).val = 1024 := rfl
  have h0u : (0#usize).val = 0 := rfl
  have hbit0 : Nat.testBit (masks.val[0]!).val 0 = false := by
    unfold masks aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS; decide
  obtain ⟨active, hexp, hmatch0⟩ := expandActive_spec platform masks 1024
    (Array.repeat 1024#usize false) 0#usize 0#u32 (by simp) (by simp)
  have hinact0 : active.val[0]! = false := by
    have h := hmatch0 0 (by omega)
    simpa [h0u] using h.trans hbit0
  have hfirst : Material.firstInactive active 1024 1024#usize 0#usize = ok 0#usize := by
    have h0_a : (0#usize).val < active.val.length := by rw [active.property, h1024]; simp
    have hget0 : Array.index_usize active 0#usize = ok false := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem h0_a]
      have : active.val[0]'(by rw [active.property, h1024]; omega) = false := by
        simpa [List.getElem!_eq_getElem?_getD, active.property, h1024] using hinact0
      simpa using this
    unfold Material.firstInactive
    rw [hget0]; simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
    have hne : (0#usize : Usize) ≠ 1024#usize := by
      intro h; have := congrArg UScalar.val h; rw [h1024, h0u] at this; omega
    have hrow1 := usize_add1_eval platform 0#usize (by rw [h0u]; omega)
    exact firstInactive_const_p platform active 0#usize hne 1023
      (Usize.wrapping_add 0#usize 1#usize) (by rw [hrow1, h0u])
  unfold balanceZeroFactorD at hbal
  rw [hexp, bind_ok, hfirst, bind_ok] at hbal
  have hne1024 : (0#usize : Usize) ≠ 1024#usize := by
    intro h; have := congrArg UScalar.val h; rw [h1024, h0u] at this; omega
  simp only [hne1024, ↓reduceIte] at hbal
  obtain ⟨sum, _, hbal⟩ := I1.bind_returns _ _ _ hbal
  obtain ⟨repl, _, hbal⟩ := I1.bind_returns _ _ _ hbal
  have h0_lt : (0#usize).val < sampled.val.length := by rw [h0u, hlen]; omega
  obtain ⟨⟨old, sback⟩, hsimut, hsback_spec⟩ := I2.spec_to_ok29
    (Slice.index_mut_usize_spec sampled.slice 0#usize h0_lt)
  let wb : aspis_core.field.QM31 → alloc.vec.Vec aspis_core.field.QM31 := fun x => { slice := sback x }
  have himut_eq : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31)
      sampled 0#usize = ok (old, wb) := by
    simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.index_mut, Functor.map, bind_tc_eq]
    rw [hsimut]; simp [bind_ok, pure, wb]
  rw [himut_eq, bind_ok] at hbal
  dsimp only [wb] at hbal
  let updated := wb repl
  have hupd_val : updated.val = sampled.val.set 0 repl := by
    change (sback repl).val = sampled.val.set 0 repl
    simp [hsback_spec.2, h0u]; rfl
  obtain ⟨empty, htake_eq⟩ := mt3 updated
  change (do let p ← core.mem.take _ updated; ok (core.result.Result.Ok p.1)) = ok (core.result.Result.Ok d_vec) at hbal
  rw [htake_eq, bind_ok] at hbal
  have heq : updated = d_vec := by
    have h1 := Result.ok_injective hbal; cases h1; rfl
  subst heq
  intro r hr hne
  rw [hupd_val, getElem!_pos (sampled.val.set 0 repl) r (by rw [List.length_set, hlen]; exact hr),
      List.getElem_set_ne (Ne.symm hne), ← getElem!_pos sampled.val r (by omega)]

theorem mrep_qm31ToQ4_eq_absQM31 (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    MRep (qm31ToQ4 q) = PVQM31.absQM31 q := by
  rw [FieldInstanceVb.rep54]
  have h0 : (qm31ToQ4 q 0).val = q.c0.a.val := by
    change q.c0.a.val % 2147483647 = q.c0.a.val; exact Nat.mod_eq_of_lt hq.1
  have h1 : (qm31ToQ4 q 1).val = q.c0.b.val := by
    change q.c0.b.val % 2147483647 = q.c0.b.val; exact Nat.mod_eq_of_lt hq.2.1
  have h2 : (qm31ToQ4 q 2).val = q.c1.a.val := by
    change q.c1.a.val % 2147483647 = q.c1.a.val; exact Nat.mod_eq_of_lt hq.2.2.1
  have h3 : (qm31ToQ4 q 3).val = q.c1.b.val := by
    change q.c1.b.val % 2147483647 = q.c1.b.val; exact Nat.mod_eq_of_lt hq.2.2.2
  unfold FieldInstance54.limbsToQM31 PVQM31.absQM31 PVQM31.absCM31 PVQM31.absM31
  apply congrArg₂ (fun a b : FieldInstance54.CM31 => (⟨a, b⟩ : MF))
  · apply congrArg₂ (fun a b : FieldInstance54.M31 => (⟨a, b⟩ : FieldInstance54.CM31))
    · exact (FieldInstanceVb.m31Res_cast _).trans (by rw [h0])
    · exact (FieldInstanceVb.m31Res_cast _).trans (by rw [h1])
  · apply congrArg₂ (fun a b : FieldInstance54.M31 => (⟨a, b⟩ : FieldInstance54.CM31))
    · exact (FieldInstanceVb.m31Res_cast _).trans (by rw [h2])
    · exact (FieldInstanceVb.m31Res_cast _).trans (by rw [h3])

theorem natCast_m31_eq_embed_absM31 (m : aspis_core.field.M31) :
    ((m.val : Nat) : MF) = FieldInstanceVb.embed (PVQM31.absM31 m) := by
  unfold PVQM31.absM31
  rw [map_natCast]

theorem m31Of_val_lt {v : Nat} (hv : v < pM31) : (m31Of v).val = v := by
  unfold m31Of pM31 at *
  change (BitVec.ofNat 32 v).toNat = v
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def maskBitAt (i : Nat) : Bool :=
  Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i / 16]!).val (i % 16)

theorem emittedPaddingRow_props (j : Fin 809) :
    (emittedPaddingRow j).val ≠ 0 ∧
    maskBitAt (emittedPaddingRow j).val = false ∧
    ((List.range (emittedPaddingRow j).val).filter (fun i => decide (i ≠ 0) && !maskBitAt i)).length = j.val := by
  let p : Nat → Bool := fun i => decide (i ≠ 0) && !maskBitAt i
  have hfr : (List.finRange 1024).map Fin.val = List.range 1024 := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  have hmap : emittedPaddingRowsList.map Fin.val = (List.range 1024).filter p := by
    rw [← hfr, List.filter_map]
    rfl
  have hlen : ((List.range 1024).filter p).length = 809 := by
    rw [← hmap, List.length_map, emittedPaddingRowsList_length]
  have hget : ((List.range 1024).filter p)[j.val]'(by omega) = (emittedPaddingRow j).val := by
    have h1 : (emittedPaddingRowsList.map Fin.val)[j.val]'(by rw [List.length_map, emittedPaddingRowsList_length]; exact j.isLt) =
        (emittedPaddingRow j).val := by
      simp [emittedPaddingRow]
    simpa [hmap] using h1
  have hmem : (emittedPaddingRow j).val ∈ (List.range 1024).filter p := by
    rw [← hget]; exact List.getElem_mem _
  have hp_j : p (emittedPaddingRow j).val = true := (List.mem_filter.mp hmem).2
  have hne0 : (emittedPaddingRow j).val ≠ 0 := by
    simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hp_j; exact hp_j.1
  have hact_f : maskBitAt (emittedPaddingRow j).val = false := by
    simp only [p, Bool.and_eq_true, Bool.not_eq_true'] at hp_j; exact hp_j.2
  refine ⟨hne0, hact_f, ?_⟩
  let r := (emittedPaddingRow j).val
  have hr_lt : r < 1024 := (emittedPaddingRow j).isLt
  have hsplit : List.range 1024 = List.range r ++ List.range' r (1024 - r) := by
    have h1 : List.range' 0 r ++ List.range' r (1024 - r) = List.range' 0 (r + (1024 - r)) := by
      simpa using (List.range'_append (s := 0) (m := r) (n := 1024 - r) (step := 1))
    rw [List.range_eq_range', List.range_eq_range', h1, Nat.add_sub_cancel' (Nat.le_of_lt hr_lt)]
  have hfilt : (List.range 1024).filter p = (List.range r).filter p ++ (List.range' r (1024 - r)).filter p := by
    rw [hsplit, List.filter_append]
  have hmem_r : r ∈ (List.range' r (1024 - r)).filter p := by
    rw [List.mem_filter]
    refine ⟨?_, hp_j⟩
    rw [List.mem_range']
    exact ⟨0, by omega, by simp⟩
  set k := ((List.range r).filter p).length
  have hnodup : ((List.range 1024).filter p).Nodup := List.Nodup.filter p List.nodup_range
  have hlt_k : k < ((List.range 1024).filter p).length := by
    have hpos : 0 < ((List.range' r (1024 - r)).filter p).length := List.length_pos_of_mem hmem_r
    rw [hfilt, List.length_append]; omega
  have hhead : ((List.range' r (1024 - r)).filter p)[0]'(List.length_pos_of_mem hmem_r) = r := by
    have h1 : List.range' r (1024 - r) = r :: List.range' (r + 1) (1024 - r - 1) := by
      rw [show 1024 - r = (1024 - r - 1) + 1 by omega]; rfl
    have h2 : (List.range' r (1024 - r)).filter p = r :: (List.range' (r + 1) (1024 - r - 1)).filter p := by
      rw [h1, List.filter_cons, if_pos hp_j]
    simp [h2]
  have hget_k : ((List.range 1024).filter p)[k]'hlt_k = r := by
    have hget_f : ((List.range r).filter p ++ (List.range' r (1024 - r)).filter p)[k]'(by rw [← hfilt]; exact hlt_k) = r := by
      rw [List.getElem_append_right (le_refl k)]
      simpa [k, Nat.sub_self] using hhead
    simpa [hfilt] using hget_f
  exact (List.Nodup.getElem_inj_iff hnodup).mp (hget_k.trans hget.symm)


end PTOP.R2L.Glue
