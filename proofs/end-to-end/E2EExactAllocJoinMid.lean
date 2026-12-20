import E2EExactAllocStage8
import E2EExactAllocStage57
import R2LRepairJoinSuffix

/-!
# E2EExactAllocJoinMid — Exact-Size Join Prelude (`JoinRowsExact`, Stage 5 Entry, Model, Columns, Suffix)

Split out from `E2EExactAllocJoin` to preserve the exact `local irreducible` attributes
(`PTOP.R2L.Repair.helperAllSlots23`, `Compile.unissuedPublic`, `CompileB.sourceTerminal`) and
keep peak RSS well below the 6 GiB cgroup soft cap.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

noncomputable section
namespace AspisE2E.ExactAlloc

open scoped BigOperators Classical
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PVSim.Causal PVSim.ConsumerBridge
open PTOP PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.R2L.Repair PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations PTOP.R2L.Asm3 PTOP.R2L.Asm2
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PTOP.AspisPrivacyCertificate50P V1Close

structure JoinRowsExact where
  platform : I1.PlatformWord64
  -- Rust std rows (`I1`/`I2`/`I3`)
  contents_exact : PTOP.R2L.StdTryReserveExactContents
  reserve72 : I2.StdVecTryReserveExactRows72Success
  hco : I3.StdU16CountOnesAdopted16Nov
  htz : I3.StdU16TrailingZerosAdopted16Nov
  hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver
  -- named monomorphic std contracts
  sortTotal : GlueSortUnstableU16Total
  sortAdopted : I3.StdSortUnstableU16Adopted16Nov
  dedupTotal : GlueVecDedupU16Total
  dedupAdopted : I3.StdVecDedupU16Adopted16Nov
  intoIter : StdVecIntoIterU16
  zRow : ZeroizingArray32Row
  hrev : StdU32ReverseBitsRow
  htry_arr : StdTryFromSliceArrayRow
  guard2 : GuardLibraryRows2
  -- Stage 8 rows
  hRevSpec : PTOP.QuickPin3.StdU32ReverseBits
  hRevTotal : ReverseBitsTotal
  hres : StdTryReserveExactContents
  -- finite allocation facts
  hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements
  halloc : Stage4AllocSuccess
  havail8 : NativeAllocationSuccess Stage8ExactAllocRequirements
  hactive_masks : ActiveRowMasksReturned

/-- The permutation / membership contracts are derived from the adopted std rows. -/
theorem JoinRowsExact.sortPerm (L : JoinRowsExact) : GlueSortUnstableU16Perm := sortPerm_of_adopted L.sortAdopted
theorem JoinRowsExact.dedupMem (L : JoinRowsExact) : GlueVecDedupU16Mem := dedupMem_of_adopted L.dedupAdopted

section JoinStage5AndModel
set_option backward.isDefEq.respectTransparency false
attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

theorem stage5_entry_for_row_exact (L : JoinRowsExact) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (st : StateOnlyMaskNonceStore Store)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (k : Nat) (H : Hash) (attempt : StateOnlyAttemptSecrets) (store ns : Store)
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
        (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (true, ns))
    (hm :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      (stream H true (answer H df) 4096 initial).value = some ds) :
    ∃ w14 : Stage1To4SuccessWitness st c.payment c.compiled H attempt sec.nonce store,
      w14.store1 = ns ∧
      Stage5EntryRelation c.payment c.compiled w14.noised_c1' w14.val1.mask_only_c1
        w14.d_arr w14.g_arr w14.h1_pad_arr w14.c1_salts w14.c2_salts
        w14.domain w14.messages0 (readyOfRow c g4 k store H sec ms ds)
        ((rowOf c g4).padding (restrictReady21 (readyOfRow c g4 k store H sec ms ds))) ∧
      (∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.g_arr.val[i.val]!) =
          columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
            (WR c).pre (WR c).index (WR c).variant
            (restrictReady21 (readyOfRow c g4 k store H sec ms ds)) lambda chi 27
            (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.d_arr.val[i.val]!) =
          columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
            (WR c).pre (WR c).index (WR c).variant
            (restrictReady21 (readyOfRow c g4 k store H sec ms ds)) lambda chi 28
            (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (l : Fin 16) (i : Fin 1024),
        (((w14.noised_c1'.c1[l.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
            (WR c).pre (WR c).index (WR c).variant
            (restrictReady21 (readyOfRow c g4 k store H sec ms ds)) lambda chi
            ⟨l.val, by omega⟩ (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (cc : Fin 10) (i : Fin 1024),
        (((w14.val1.mask_only_c1[cc.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
            (WR c).pre (WR c).index (WR c).variant
            (restrictReady21 (readyOfRow c g4 k store H sec ms ds)) lambda chi
            ⟨16 + cc.val, by omega⟩ (TracePhysP.physEquiv i)) ∧
      w14.reserved.precommit_binding = sourceState (answer H (ExtraFrame.precommit
        (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes 2
        (answer H (ExtraFrame.statement
          (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)) sec.nonce)) ∧
      w14.reserved.mask_nonce = sourceState sec.nonce ∧
      w14.reserved.reserved_context = timedSourceContext
        (sourceState (answer H (ExtraFrame.statement
          (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)))
        (sourceState sec.nonce) ∧
      w14.reserved.leaf_salt_seed = wrap32 (sourceState sec.saltSeed) := by
  have hg : (PR c).g.inactive = modelInactiveCode.erase modelPivot := rfl
  have hord : (PR c).g.order = TracePhysP.coefficientChart := rfl
  have hphys : (protocolLayout (PR c)).phys = TracePhysP.physEquiv := rfl
  have h := stage5_entry_relation_of_payment_exact st c.payment c.compiled L.platform
    L.contents_exact L.reserve72 L.hrange L.sortTotal L.sortPerm L.dedupTotal L.dedupMem
    L.intoIter L.zRow L.hrev L.htry_arr L.guard2 L.hAlloc57
    L.halloc returned (PR c).g hg hord (PR c).terminalShape.toSelectedShape.toPublicShape
    (protocolLayout (PR c)) hphys (WR c).pre
    (fun l i => by rw [WR_pre]; exact hpre_of_preOf39 c.compiled l i)
    (WR c).index (WR c).variant ((rowOf c g4).data k).witness H attempt store ns sec hroot ms ds
    wrap32 hattempt_nonce hsalt_seed hderef hasref hsalt_asref hres_rust hm hd
  rw [rowOf_padding_eq, readyOfRow_eq]
  exact h

theorem helper_row_eq_exact (L : JoinRowsExact) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (returned : I3.CompileReturn32 c.payment c.compiled) :
    (rowOf c g4).helper = s57HelperExact c.payment c.compiled := by
  rw [rowOf_helper_eq]
  exact (s57HelperExact_eq_helperAllSlots23 L.platform L.guard2.toTryReserveContents L.reserve72
    c.payment c.compiled returned
    (hst_of_return32 c.payment c.compiled returned) (PR c).g (protocolLayout (PR c)) rfl).symm


theorem encodeC2_row_eq_exact (L : JoinRowsExact) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (hs : List Q4) (u : Nat) (hu : u < 2 ^ 18) :
    s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
      (rowOf c g4).encodeC2 (restrictReady21 ready) hs u := by
  rw [rowOf_encodeC2_eq]
  exact s57EncodeC2_eq_encodeC223_exact L.guard2 L.contents_exact L.hAlloc57 (PR c).g rfl
    (protocolLayout (PR c)) rfl (WR c).pre (WR c).index (WR c).variant ready domain
    A.domain_vals A.domain_lv A.domain_vals.xy_len messages0 A.msg_len g_arr A.g_can
    (fun r => A.g_model 0 0 r) hs u hu

private theorem canon_getElem_irrel_ex (l : List aspis_core.field.M31) (r : Nat) (hr : r < l.length)
    (I J : Inhabited aspis_core.field.M31)
    (h : PVQM31.CanonM31 (@getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31
      (fun xs i => i < xs.length) List.instGetElem?NatLtLength I l r)) :
    PVQM31.CanonM31 (@getElem! (List aspis_core.field.M31) Nat aspis_core.field.M31
      (fun xs i => i < xs.length) List.instGetElem?NatLtLength J l r) := by
  simpa [getElem!_def, List.getElem?_eq_getElem hr] using h

theorem maskSum_row_eq_exact (L : JoinRowsExact) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (hs : List Q4) :
    s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) hs =
      (rowOf c g4).maskSum (restrictReady21 ready) hs := by
  rw [rowOf_maskSum_eq]
  have hlt_nc : ∀ (l : Fin 16) (r : Fin 1024), r.val < ((noised_c1.c1[l.val]!).val).length :=
    fun l r => by rw [A.nc_len l.val l.isLt]; exact r.isLt
  have hlt_mo : ∀ (cc : Fin 10) (r : Fin 1024), r.val < ((mask_only[cc.val]!).val).length :=
    fun cc r => by rw [A.mo_len cc.val cc.isLt]; exact r.isLt
  exact s57MaskSum_eq_maskSum23 L.platform Compile.unissuedPublic (protocolLayout (PR c))
    (WR c).pre (WR c).index (WR c).variant ready noised_c1 mask_only d_arr g_arr
    A.nc_len
    (fun l hl r hr => by
      have h := A.nc_can l hl r hr
      have hlt : r < ((noised_c1.c1[l]!).val).length := by rw [A.nc_len l hl]; exact hr
      exact canon_getElem_irrel_ex _ r hlt _ _ h)
    A.mo_len
    (fun cc hc r hr => by
      have h := A.mo_can cc hc r hr
      have hlt : r < ((mask_only[cc]!).val).length := by rw [A.mo_len cc hc]; exact hr
      exact canon_getElem_irrel_ex _ r hlt _ _ h)
    A.g_can A.d_can
    (fun l r => by
      have h := A.nc_model 0 0 l r
      simp only [getElem!_def, List.getElem?_eq_getElem (hlt_nc l r)] at h ⊢
      exact h)
    (fun cc r => by
      have h := A.mo_model 0 0 cc r
      simp only [getElem!_def, List.getElem?_eq_getElem (hlt_mo cc r)] at h ⊢
      exact h)
    (fun r => A.g_model 0 0 r) (fun r => A.d_model 0 0 r) hs

/-- **Semantic-phase run transport.** -/
theorem semanticCode_row_eq_exact (L : JoinRowsExact) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (H : Hash) (x : Public) (a : Nat) (c0 : Coins) (store0 : Store) (semStart : State)
    (prior : List EEvent) (pad : Semantic.Pad) :
    eval H (semanticCode x a c0 store0 ready semStart prior (rowOf c g4).helper pad
      (backbone21 (rowOf c g4)).encodeC2 (backbone21 (rowOf c g4)).maskSum) =
    eval H (semanticCode x a c0 store0 ready semStart prior (s57HelperExact c.payment c.compiled) pad
      (s57EncodeC2 domain messages0 g_arr) (s57MaskSum noised_c1 mask_only d_arr g_arr)) :=
  semanticCode_congr H x a c0 store0 ready semStart prior _ _ pad _ _ _ _
    (helper_row_eq_exact L c g4 returned)
    (fun hs _ u hu => (encodeC2_row_eq_exact L c g4 ready noised_c1 mask_only d_arr g_arr domain messages0
      A hs u hu).symm)
    (fun hs _ => (maskSum_row_eq_exact L c g4 ready noised_c1 mask_only d_arr g_arr domain messages0 A hs).symm)

end JoinStage5AndModel

section JoinColumnsExact
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] PTOP.R2L.Repair.helperAllSlots23

private theorem toGlueCanonQM31 {q : aspis_core.field.QM31} (hq : CanonQM31 q) :
    PTOP.R2L.Glue.CanonQM31 q := ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩

/-- Read back lane 26 from the actual emitted padded helper array. -/

theorem semantic_success_columns_row_exact
    (L : JoinRowsExact) (c : CompiledPayment) (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain) (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (x : Public) (H : Hash) (a : Nat) (coins : Coins) (store : Store)
    (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (h : (eval H (semanticCode x a coins store ready s prior
      (helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) MRep
        (WR c).pre (WR c).index (WR c).variant)
      (Semantic.applyPadding (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c))
        MWords MTower MRep (restrictReady21 ready))) enc mask)).2.outcome = .success sem)
    (h1 : Array aspis_core.field.QM31 1024#usize)
    (hcan : ∀ r < 1024, CanonQM31 h1.val[r]!)
    (hhelper : qm31ListToQ4 h1.val = sem.helper) :
    ∃ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
      (cols : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize),
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
          oracleDigest realBackendCommitments) (noised_c1, mask_only) = ok c1 ∧
      host_semantic.semantic_columns c1 h1 g_arr d_arr = ok cols ∧
      I3.ColumnShape cols ∧
      (∀ l < 29, ∀ q ∈ (cols.val[l]!).val, CanonQM31 q) ∧
      (∀ (l : Fin 29) (r : Fin 1024), absQM31 (cols.val[l.val]!).val[r.val]! =
        columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
          (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready)
          (MRep sem.lambda) (MRep sem.chi) l (TracePhysP.physEquiv r)) := by
  apply semantic_columns_eq_model_cols L.platform noised_c1 mask_only h1 g_arr d_arr
    A.nc_len
    (fun l hl r hr => by
      have hlt : r < (noised_c1.c1[l]!).val.length := by rw [A.nc_len l hl]; exact hr
      exact canon_getElem_irrel _ r hlt _ _ (A.nc_can l hl r hr))
    A.mo_len
    (fun cc hc r hr => by
      have hlt : r < (mask_only[cc]!).val.length := by rw [A.mo_len cc hc]; exact hr
      exact canon_getElem_irrel _ r hlt _ _ (A.mo_can cc hc r hr))
    hcan A.g_can A.d_can
    (columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) (MRep sem.lambda) (MRep sem.chi))
    (fun l r => by
      have hlt : r.val < (noised_c1.c1[l.val]!).val.length := by rw [A.nc_len l.val l.isLt]; exact r.isLt
      have h := A.nc_model (MRep sem.lambda) (MRep sem.chi) l r
      simp only [getElem!_def, List.getElem?_eq_getElem hlt] at h ⊢
      exact h)
    (fun cc r => by
      have hlt : r.val < (mask_only[cc.val]!).val.length := by rw [A.mo_len cc.val cc.isLt]; exact r.isLt
      have h := A.mo_model (MRep sem.lambda) (MRep sem.chi) cc r
      simp only [getElem!_def, List.getElem?_eq_getElem hlt] at h ⊢
      exact h)
  · have hh := semantic_success_helper_array_lane L.platform (PR c).g (protocolLayout (PR c)) rfl
      (PR c).terminalShape (WR c).pre (WR c).index (WR c).variant
      ready x H a coins store s prior enc mask sem h h1 hcan hhelper
    intro r
    exact hh r
  · intro r
    rw [← mrep_qm31ToQ4_eq_absQM31 _ (toGlueCanonQM31 (A.g_can r.val r.isLt))]
    exact A.g_model _ _ r
  · intro r
    rw [← mrep_qm31ToQ4_eq_absQM31 _ (toGlueCanonQM31 (A.d_can r.val r.isLt))]
    exact A.d_model _ _ r


end JoinColumnsExact

section JoinSuffixExact
attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic PTOP.R2L.Repair.helperAllSlots23

private theorem field_exact_eq_54_join :
    (@QuadraticAlgebra.instField _
      (@QuadraticAlgebra.instField _
        (@ZMod.instField _ AspisV8R15.ExactTowerBase.m31PrimeFact)
        _ _ AspisV8R15.ExactTowerBase.cm31Rootless)
      _ _ AspisV8R15.ExactTowerBase.qm31Rootless) =
    (@QuadraticAlgebra.instField _
      (@QuadraticAlgebra.instField _
        (@ZMod.instField _ FieldInstance54.m31PrimeFact)
        _ _ FieldInstance54.cm31Rootless)
      _ _ FieldInstance54.qm31Rootless) := by
  have h1 : AspisV8R15.ExactTowerBase.m31PrimeFact = FieldInstance54.m31PrimeFact := Subsingleton.elim _ _
  have h2 : AspisV8R15.ExactTowerBase.cm31Rootless = FieldInstance54.cm31Rootless := Subsingleton.elim _ _
  have h3 : AspisV8R15.ExactTowerBase.qm31Rootless = FieldInstance54.qm31Rootless := Subsingleton.elim _ _
  cases h1; cases h2; cases h3; rfl

private theorem wireEval_exact_eq_54_join (w : Wire PTOP.Satisfier.F) (x : PTOP.Satisfier.F) :
    @wireEval PTOP.Satisfier.F
      (@QuadraticAlgebra.instField _
        (@QuadraticAlgebra.instField _
          (@ZMod.instField _ AspisV8R15.ExactTowerBase.m31PrimeFact)
          _ _ AspisV8R15.ExactTowerBase.cm31Rootless)
        _ _ AspisV8R15.ExactTowerBase.qm31Rootless) w x =
    @wireEval PTOP.Satisfier.F
      (@QuadraticAlgebra.instField _
        (@QuadraticAlgebra.instField _
          (@ZMod.instField _ FieldInstance54.m31PrimeFact)
          _ _ FieldInstance54.cm31Rootless)
        _ _ FieldInstance54.qm31Rootless) w x := by
  rw [field_exact_eq_54_join]

private theorem q4ListToArray1024_canon (hs : List Q4) (r : Nat) (hr : r < 1024) :
    PVQM31.CanonQM31 (q4ListToArray1024 hs).val[r]! := by
  have hlen : (q4ListToArray1024 hs).val.length = 1024 := by
    simp [q4ListToArray1024]
  have hget : (q4ListToArray1024 hs).val[r]! =
      q4ToQM31 (hs.getD r Semantic.zero) := by
    rw [getElem!_pos (q4ListToArray1024 hs).val r (by omega)]
    simp [q4ListToArray1024, hr]
  rw [hget]
  exact q4ToQM31_canon _

private theorem qm31ListToQ4_q4ListToArray1024 (hs : List Q4) (hlen : hs.length = 1024) :
    qm31ListToQ4 (q4ListToArray1024 hs).val = hs := by
  apply List.ext_getElem
  · simp [qm31ListToQ4, q4ListToArray1024, hlen]
  · intro i h1 h2
    have hi : i < 1024 := by omega
    simp only [qm31ListToQ4, q4ListToArray1024, Array.from_val, List.getElem_map,
      List.getElem_range, qm31ToQ4_q4ToQM31]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem i3ColumnShape_to_pin3Fold (cols : I3.QColumns) (h : I3.ColumnShape cols) :
    Pin3Fold.ColumnShape cols := by
  intro l hl
  have hlen : l < cols.val.length := by rw [cols.property]; exact hl
  have hmem : cols.val[l]! ∈ cols.val := by
    rw [getElem!_pos cols.val l hlen]
    exact List.getElem_mem hlen
  exact (h _ hmem).1

private theorem s57ChallengesOf_zc_canon (sem : Semantic.Success) :
    ∀ q ∈ (s57ChallengesOf sem).zc.val, PVQM31.CanonQM31 q := by
  intro q hq
  simp only [s57ChallengesOf, Array.from_val, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨i, _, rfl⟩
  exact q4ToQM31_canon _

private theorem dc_mem_canon_of_variant_s2 (platform : I1.PlatformWord64)
    (d_arr dc : Array aspis_core.field.QM31 1024#usize)
    (hd_can : ∀ r < 1024, PVQM31.CanonQM31 d_arr.val[r]!)
    (hdc : transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d_arr = ok dc) :
    ∀ q ∈ dc.val, PVQM31.CanonQM31 q := by
  obtain ⟨dc', hdc', hval⟩ := variant_coefficients_s2_qm31 platform d_arr
  have heq : dc' = dc := Result.ok_injective (hdc'.symm.trans hdc)
  subst heq
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have h1024 : (1024#usize).val = 1024 := rfl
  have hj1024 : j < 1024 := by simpa [dc'.property, h1024] using hj
  rw [← getElem!_pos dc'.val j hj, hval j hj1024]
  exact hd_can (ProtocolRecords.s2Row ⟨j, hj1024⟩).val (ProtocolRecords.s2Row ⟨j, hj1024⟩).isLt

private theorem rowOf_sem_to_helperAllSlots
    (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (ready : Ready) (x : Public) (H : Hash) (a : Nat) (coins : Coins) (store : Store)
    (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (hsem : (eval H (semanticCode x a coins store ready s prior
      (rowOf c g4).helper (Semantic.applyPadding ((rowOf c g4).padding (restrictReady21 ready)))
      enc mask)).2.outcome = .success sem) :
    (eval H (semanticCode x a coins store ready s prior
      (helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) MRep
        (WR c).pre (WR c).index (WR c).variant)
      (Semantic.applyPadding (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c))
        MWords MTower MRep (restrictReady21 ready))) enc mask)).2.outcome = .success sem := by
  rw [rowOf_helper_eq, rowOf_padding_eq] at hsem
  exact hsem

/-- **G2 completion**: `(s57Arith4 ...).columns (restrictMaterial4 m4)` equals canonical
`(cols, dc, s57ChallengesOf sem, eta)` aligned with `columnsAt23`, with `extraCoefficients`
readback and `Pin3Redo.ComposeSpecAt` discharged via `Pin3Con.host_compose_spec_at_discharged`. -/
theorem s57Arith4_columns_row_spec_exact
    (L : JoinRowsExact) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain) (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (x : Public) (H : Hash) (a : Nat) (coins : Coins) (store : Store)
    (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (hsem : (eval H (semanticCode x a coins store ready s prior
      (rowOf c g4).helper (Semantic.applyPadding ((rowOf c g4).padding (restrictReady21 ready)))
      enc mask)).2.outcome = .success sem)
    (m4 : Material4) (hm4 : m4.semantic = sem) :
    let C := columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) (MRep sem.lambda) (MRep sem.chi)
    let a4 := s57Arith4 c.payment c.compiled noised_c1 mask_only d_arr g_arr
    ∃ (cols : I3.QColumns) (dc : Array aspis_core.field.QM31 1024#usize),
      a4.columns (restrictMaterial4 m4) =
        (cols, dc, s57ChallengesOf sem, q4ToQM31 (sem.later.getD 12 Semantic.zero)) ∧
      Pin3Fold.ColumnShape cols ∧
      (∀ l < 29, ∀ q ∈ (cols.val[l]!).val, PVQM31.CanonQM31 q) ∧
      (∀ (l : Fin 29) (r : Fin 1024), absQM31 (cols.val[l.val]!).val[r.val]! =
        C l (TracePhysP.physEquiv r)) ∧
      (∀ k : Fin 56, absQM31 dc.val[k.val]! =
        extraCoefficients Native.g.order Native.g.first (C 28) k) ∧
      Pin3Redo.ComposeSpecAt realComposeInst
        (I3.publicOf32 c.payment c.compiled, s57ChallengesOf sem,
          q4ToQM31 (sem.later.getD 12 Semantic.zero), dc)
        (Pin3Redo.hostEvalCompose (Compile.semanticView (I3.publicOf32 c.payment c.compiled))
          (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc) := by
  dsimp only
  have hsem' := rowOf_sem_to_helperAllSlots c g4 ready x H a coins store s prior enc mask sem hsem
  obtain ⟨_, _, _, hlen_helper, _⟩ := semanticCode_success_inv x H a coins store ready s prior _ _ enc mask sem hsem'
  let h1 := q4ListToArray1024 sem.helper
  have hh1_can : ∀ r < 1024, PVQM31.CanonQM31 h1.val[r]! := q4ListToArray1024_canon sem.helper
  have hh1_eq : qm31ListToQ4 h1.val = sem.helper := qm31ListToQ4_q4ListToArray1024 sem.helper hlen_helper
  obtain ⟨c1, cols, hfrom, hscols, hI3, hcols_can, hcols_val⟩ :=
    semantic_success_columns_row_exact L c ready noised_c1 mask_only d_arr g_arr domain messages0 A
      x H a coins store s prior enc mask sem hsem' h1 hh1_can hh1_eq
  obtain ⟨dc, hdc, _⟩ := variant_coefficients_s2_qm31 L.platform d_arr
  have hdc_val := s2_coefficients_row_readback L.platform d_arr dc
    (columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) (MRep sem.lambda) (MRep sem.chi))
    hdc (fun r => by
      rw [← mrep_qm31ToQ4_eq_absQM31 _ (⟨(A.d_can r.val r.isLt).1.1, (A.d_can r.val r.isLt).1.2,
        (A.d_can r.val r.isLt).2.1, (A.d_can r.val r.isLt).2.2⟩)]
      exact A.d_model _ _ r)
  have hdc_can : ∀ q ∈ dc.val, PVQM31.CanonQM31 q :=
    dc_mem_canon_of_variant_s2 L.platform d_arr dc A.d_can hdc
  obtain ⟨cpub, ca_sp, cw_sp⟩ :=
    digest_public_canonical_s7_of_compile_return32 L.platform
      c.payment c.compiled returned
  have hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (I3.publicOf32 c.payment c.compiled) = ok (Compile.semanticView (I3.publicOf32 c.payment c.compiled)) :=
    Compile.semantic_payment c.payment c.compiled
  have hvalid : Pin3Con.ValidSemanticPublic (Compile.semanticView (I3.publicOf32 c.payment c.compiled)) :=
    valid_semantic_public_of_compile_return32 L.platform c.payment c.compiled returned
  have hcomp : Pin3Redo.ComposeSpecAt realComposeInst
      (I3.publicOf32 c.payment c.compiled, s57ChallengesOf sem,
        q4ToQM31 (sem.later.getD 12 Semantic.zero), dc)
      (Pin3Redo.hostEvalCompose (Compile.semanticView (I3.publicOf32 c.payment c.compiled))
        (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc) :=
    Pin3Con.host_compose_spec_at_discharged oracleDigest realHelperFnOnceInst realBackendCommitments
      (I3.publicOf32 c.payment c.compiled) (s57ChallengesOf sem)
      (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc
      L.platform L.hco L.htz
      (Compile.semanticView (I3.publicOf32 c.payment c.compiled))
      cpub hsp hvalid
      (q4ToQM31_canon _) (q4ToQM31_canon _) (q4ToQM31_canon _) (q4ToQM31_canon _)
      (s57ChallengesOf_zc_canon sem) (q4ToQM31_canon _) hdc_can ca_sp cw_sp
  have ha4_cols : (s57Arith4 c.payment c.compiled noised_c1 mask_only d_arr g_arr).columns
      (restrictMaterial4 m4) =
      (cols, dc, s57ChallengesOf sem, q4ToQM31 (sem.later.getD 12 Semantic.zero)) := by
    have hms : (restrictMaterial4 m4).semantic = sem := hm4
    unfold s57Arith4
    dsimp only
    rw [hms]
    have hrCols : (do
        let c1' ← core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest realBackendCommitments) (noised_c1, mask_only)
        host_semantic.semantic_columns c1' (q4ListToArray1024 sem.helper) g_arr d_arr) = ok cols := by
      simp only [hfrom, bind_ok]
      exact hscols
    have hexCols : ∃ v, (do
        let c1' ← core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest realBackendCommitments) (noised_c1, mask_only)
        host_semantic.semantic_columns c1' (q4ListToArray1024 sem.helper) g_arr d_arr) = ok v :=
      ⟨cols, hrCols⟩
    have hchCols : Classical.choose hexCols = cols :=
      Result.ok_injective ((Classical.choose_spec hexCols).symm.trans hrCols)
    have hexDc : ∃ v, transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy
        .S2 d_arr = ok v := ⟨dc, hdc⟩
    have hchDc : Classical.choose hexDc = dc :=
      Result.ok_injective ((Classical.choose_spec hexDc).symm.trans hdc)
    rw [dite_eq_left hexCols, hchCols, dite_eq_left hexDc, hchDc]
    rfl
  exact ⟨cols, dc, ha4_cols, i3ColumnShape_to_pin3Fold cols hI3, hcols_can, hcols_val, hdc_val, hcomp⟩

private theorem mrepF_eq_mrep : MRepF = MRep := rfl

private theorem rowOf_arith4_cols_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (ready : Ready) (sem : Semantic.Success) (m4 : Material4)
    (hm4_r : m4.ready = ready) (hm4_s : m4.semantic = sem) :
    let C := columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) (MRep sem.lambda) (MRep sem.chi)
    (backbone21 (rowOf c g4)).arith4.columns (restrictMaterial4 m4) =
      (C, restrictSemantic21 sem) := by
  dsimp only [backbone21]
  rw [rowOf_arith4_eq]
  dsimp only [liftArith421, arithmetic423, restrictMaterial4]
  rw [hm4_r, hm4_s]
  rfl

private theorem s57_sumcheck_and_circle_eq_model_allSlots (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (raw : PTOP.SpecAttempt.Public PTOP.Satisfier.F PTOP.Satisfier.E
      (SemanticChallenges22 PTOP.Satisfier.F) 10 64 22)
    (layout : TraceLayoutObligation23 modelPivot (Compile.publicTemplate raw)
      (TraceModelP.elig modelPivot (Compile.publicTemplate raw)) (TraceModelP.depR modelPivot (Compile.publicTemplate raw)))
    (pre : Columns PTOP.Satisfier.F 10) (index : Nat) (variant : R0P.Variant)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : I3.QColumns) (dc : Array aspis_core.field.QM31 1024#usize)
    (C : Columns PTOP.Satisfier.F 10) (sem : Semantic.Success)
    (hnc_len : ∀ l < 16, (noised_c1.c1[l]!).val.length = 1024)
    (hnc_can : ∀ l < 16, ∀ r < 1024, PVQM31.CanonM31 (noised_c1.c1[l]!).val[r]!)
    (hmo_len : ∀ c < 10, (mask_only[c]!).val.length = 1024)
    (hmo_can : ∀ c < 10, ∀ r < 1024, PVQM31.CanonM31 (mask_only[c]!).val[r]!)
    (hg_can : ∀ r < 1024, PVQM31.CanonQM31 g_arr.val[r]!)
    (hd_can : ∀ r < 1024, PVQM31.CanonQM31 d_arr.val[r]!)
    (hnc_m : ∀ (l : Fin 16) (r : Fin 1024),
      (((noised_c1.c1[l.val]!).val[r.val]!.val : Nat) : PTOP.Satisfier.F) =
        C ⟨l.val, by omega⟩ (TracePhysP.physEquiv r))
    (hmo_m : ∀ (c : Fin 10) (r : Fin 1024),
      (((mask_only[c.val]!).val[r.val]!.val : Nat) : PTOP.Satisfier.F) =
        C ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv r))
    (hg_m : ∀ r : Fin 1024, absQM31 g_arr.val[r.val]! = C 27 (TracePhysP.physEquiv r))
    (hd_m : ∀ r : Fin 1024, absQM31 d_arr.val[r.val]! = C 28 (TracePhysP.physEquiv r))
    (hcols_shape : Pin3Fold.ColumnShape columns)
    (hcols_can : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, PVQM31.CanonQM31 x)
    (hcols_val : ∀ (l : Fin 29) (r : Fin 1024),
      absQM31 (columns.val[l.val]!).val[r.val]! = C l (TracePhysP.physEquiv r))
    (hdc_val : ∀ k : Fin 56,
      absQM31 dc.val[k.val]! = extraCoefficients Native.g.order Native.g.first (C 28) k)
    (hcomp : Pin3Redo.ComposeSpecAt realComposeInst
      (I3.publicOf32 payment compiled, s57ChallengesOf sem, q4ToQM31 (sem.later.getD 12 Semantic.zero), dc)
      (Pin3Redo.hostEvalCompose (Compile.semanticView (I3.publicOf32 payment compiled))
        (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) dc))
    (hinterp : interpolate23 (Compile.publicTemplate raw) MRepF = interpolate23 Native.g MRepF)
    (x : Public) (H : Hash) :
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    let term := I3.terminal40 (I3.terminalTransport42 PTOP.Satisfier.base (I3.canonicalEmbedding42 PTOP.Satisfier.base)) sp
    let a1 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
    let c1 := (columns, dc, s57ChallengesOf sem, q4ToQM31 (sem.later.getD 12 Semantic.zero))
    let a2 := liftArith421 (arithmetic423 modelPivot (Compile.publicTemplate raw) PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower MRepF pre index variant term realModelEarlyGuard)
    let c2 := (C, restrictSemantic21 sem)
    eval H (sumcheckCode a1 c1 sem x 10 0 (initialCursor4 a1 c1 sem)) =
      eval H (sumcheckCode a2 c2 sem x 10 0 (initialCursor4 a2 c2 sem)) ∧
    (∀ cur : Cursor4, cur.alpha.length = 10 →
      eval H (circleCode a1 c1 x cur) = eval H (circleCode a2 c2 x cur)) := by
  intro sp term a1 c1 a2 c2
  have hinit : a1.initial c1 sem = a2.initial c2 sem := by
    change s57MaskSumOfHs noised_c1 mask_only d_arr g_arr sem.helper =
      MRepF.symm (row14 Native.g.w (extraCoefficients Native.g.order Native.g.first) C)
    exact s57MaskSumOfHs_eq_row14 platform noised_c1 mask_only d_arr g_arr
      hnc_len
      (fun l hl r hr => by
        have hlt : r < (noised_c1.c1[l]!).val.length := by rw [hnc_len l hl]; exact hr
        exact canon_getElem_irrel _ r hlt _ _ (hnc_can l hl r hr))
      hmo_len
      (fun cc hc r hr => by
        have hlt : r < (mask_only[cc]!).val.length := by rw [hmo_len cc hc]; exact hr
        exact canon_getElem_irrel _ r hlt _ _ (hmo_can cc hc r hr))
      hg_can hd_can C
      (fun l r => by
        have hlt : r.val < (noised_c1.c1[l.val]!).val.length := by rw [hnc_len l.val l.isLt]; exact r.isLt
        have h := hnc_m l r
        simp only [getElem!_def, List.getElem?_eq_getElem hlt] at h ⊢
        exact h)
      (fun cc r => by
        have hlt : r.val < (mask_only[cc.val]!).val.length := by rw [hmo_len cc.val cc.isLt]; exact r.isLt
        have h := hmo_m cc r
        simp only [getElem!_def, List.getElem?_eq_getElem hlt] at h ⊢
        exact h)
      hg_m hd_m sem.helper
  have hcur0 : initialCursor4 a1 c1 sem = initialCursor4 a2 c2 sem := by
    unfold initialCursor4; rw [hinit]
  constructor
  · rw [hcur0]
    exact sumcheckCode_congr a1 a2 c1 c2 sem x H
      (fun alpha r hr hlen =>
        s57Arith4_roundValues_eq payment compiled noised_c1 mask_only d_arr g_arr
          columns dc C sem hcols_shape hcols_val hdc_val alpha r hr hlen)
      (fun v =>
        (s57Arith4_interpolate_eq platform payment compiled noised_c1 mask_only d_arr g_arr v).trans
          (congrFun hinterp v).symm)
      (fun v running => by
        change a1.boundaryOk v running = a2.boundaryOk v running
        rw [s57Arith4_boundaryOk_eq]
        dsimp only [a2, liftArith421, arithmetic423]
        apply decide_eq_decide.mpr
        rw [wireEval_exact_eq_54_join, wireEval_exact_eq_54_join])
      (fun v z => by
        change a1.evalPolynomial v z = a2.evalPolynomial v z
        rw [s57Arith4_evalPolynomial_eq platform payment compiled noised_c1 mask_only d_arr g_arr v z,
          wireEval_exact_eq_54_join]
        rfl)
      (fun alpha running hlen => by
        change a1.terminalOk c1 sem alpha running = a2.terminalOk c2 sem alpha running
        rw [s57Arith4_terminalOk_eq platform payment compiled noised_c1 mask_only d_arr g_arr
          columns dc C sem hcols_shape hcols_can hcols_val hdc_val hcomp alpha hlen running]
        exact decide_eq_decide.mpr Iff.rfl)
      (fun _ _ _ _ => rfl)
      (fun v => s57Arith4_encodeRound_eq platform payment compiled noised_c1 mask_only d_arr g_arr v)
      10 0 (initialCursor4 a2 c2 sem) rfl rfl
  · intro cur hlen
    exact circleCode_congr a1 a2 c1 c2 x H cur
      (s57Arith4_claimsRecord_eq platform payment compiled noised_c1 mask_only
        d_arr g_arr columns dc (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) C
        hcols_shape hcols_can hcols_val cur.alpha hlen)
      (fun z0 =>
        s57Arith4_endpointRecord_eq platform payment compiled noised_c1 mask_only
          d_arr g_arr columns dc (s57ChallengesOf sem) (q4ToQM31 (sem.later.getD 12 Semantic.zero)) C
          hcols_shape hcols_can hcols_val z0)
      (fun v => s57Arith4_encodeClaims_eq platform payment compiled noised_c1 mask_only d_arr g_arr v)
      (fun v => s57Arith4_encodeEndpoint_eq platform payment compiled noised_c1 mask_only d_arr g_arr v)

/-- **G3 completion (`sumcheckCode` + `circleCode` + `suffixCode4`)**:
for the SAME payment `c` and SAME successful semantic run `sem`, the emitted-surrogate
`s57Arith4` runs of `sumcheckCode`, `circleCode`, and `suffixCode4` equal the row model
`(backbone21 (rowOf c g4)).arith4` runs across EVERY branch. -/
theorem s57_stage7_eq_row_exact
    (L : JoinRowsExact) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (ready : Ready)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (domain : host_commitment.EncodingDomain) (messages0 : alloc.vec.Vec WideLane)
    (A : RowAligned c ready noised_c1 mask_only d_arr g_arr domain messages0)
    (x : Public) (H : Hash) (a : Nat) (coins : Coins) (store : Store)
    (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (hsem : (eval H (semanticCode x a coins store ready s prior
      (rowOf c g4).helper (Semantic.applyPadding ((rowOf c g4).padding (restrictReady21 ready)))
      enc mask)).2.outcome = .success sem)
    (m4 : Material4) (hm4_r : m4.ready = ready) (hm4_s : m4.semantic = sem)
    (x' : Public) (H' : Hash) :
    let a4_em := s57Arith4 c.payment c.compiled noised_c1 mask_only d_arr g_arr
    let cols_em := a4_em.columns (restrictMaterial4 m4)
    let a4_mod := (backbone21 (rowOf c g4)).arith4
    let cols_mod := a4_mod.columns (restrictMaterial4 m4)
    eval H' (sumcheckCode a4_em cols_em sem x' 10 0 (initialCursor4 a4_em cols_em sem)) =
      eval H' (sumcheckCode a4_mod cols_mod sem x' 10 0 (initialCursor4 a4_mod cols_mod sem)) ∧
    (∀ cur : Cursor4, cur.alpha.length = 10 →
      eval H' (circleCode a4_em cols_em x' cur) = eval H' (circleCode a4_mod cols_mod x' cur)) ∧
    (∀ p : JointCall SRun,
      eval H' (suffixCode4 a4_em cols_em sem x' p) = eval H' (suffixCode4 a4_mod cols_mod sem x' p)) := by
  dsimp only
  set C := columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
    (WR c).pre (WR c).index (WR c).variant (restrictReady21 ready) (MRep sem.lambda) (MRep sem.chi)
  obtain ⟨cols, dc, hcols_em, hcols_shape, hcols_can, hcols_val, hdc_val, hcomp⟩ :=
    s57Arith4_columns_row_spec_exact L c g4 returned ready noised_c1 mask_only d_arr g_arr domain messages0 A
      x H a coins store s prior enc mask sem hsem m4 hm4_s
  have hcols_mod := rowOf_arith4_cols_eq c g4 ready sem m4 hm4_r hm4_s
  have ha4_mod : (backbone21 (rowOf c g4)).arith4 =
      liftArith421 (arithmetic423 modelPivot (Compile.publicTemplate Compile.unissuedPublic)
        PTOP.Satisfier.base (protocolLayout (PR c)) PTOP.Satisfier.words PTOP.Satisfier.tower MRepF
        (WR c).pre (WR c).index (WR c).variant
        (I3.terminal40 (I3.terminalTransport42 PTOP.Satisfier.base
          (I3.canonicalEmbedding42 PTOP.Satisfier.base))
          (Compile.semanticView (I3.publicOf32 c.payment c.compiled)))
        realModelEarlyGuard) := by
    dsimp only [backbone21]
    rw [rowOf_arith4_eq]
    rfl
  have hinterp : interpolate23 (Compile.publicTemplate Compile.unissuedPublic) MRepF =
      interpolate23 Native.g MRepF := interpolate23_template_a Compile.unissuedPublic MRepF
  have hg_m : ∀ r : Fin 1024, absQM31 g_arr.val[r.val]! = C 27 (TracePhysP.physEquiv r) := by
    intro r
    rw [← mrep_qm31ToQ4_eq_absQM31 _ ⟨(A.g_can r.val r.isLt).1.1, (A.g_can r.val r.isLt).1.2,
      (A.g_can r.val r.isLt).2.1, (A.g_can r.val r.isLt).2.2⟩]
    exact A.g_model _ _ r
  have hd_m : ∀ r : Fin 1024, absQM31 d_arr.val[r.val]! = C 28 (TracePhysP.physEquiv r) := by
    intro r
    rw [← mrep_qm31ToQ4_eq_absQM31 _ ⟨(A.d_can r.val r.isLt).1.1, (A.d_can r.val r.isLt).1.2,
      (A.d_can r.val r.isLt).2.1, (A.d_can r.val r.isLt).2.2⟩]
    exact A.d_model _ _ r
  have hnc_m : ∀ (l : Fin 16) (r : Fin 1024),
      (((noised_c1.c1[l.val]!).val[r.val]!.val : Nat) : PTOP.Satisfier.F) =
        C ⟨l.val, by omega⟩ (TracePhysP.physEquiv r) := A.nc_model _ _
  have hmo_m : ∀ (cc : Fin 10) (r : Fin 1024),
      (((mask_only[cc.val]!).val[r.val]!.val : Nat) : PTOP.Satisfier.F) =
        C ⟨16 + cc.val, by omega⟩ (TracePhysP.physEquiv r) := A.mo_model _ _
  rw [hcols_em, hcols_mod, ha4_mod]
  obtain ⟨hsc, hcirc⟩ := s57_sumcheck_and_circle_eq_model_allSlots L.platform
    c.payment c.compiled Compile.unissuedPublic (protocolLayout (PR c))
    (WR c).pre (WR c).index (WR c).variant noised_c1 mask_only d_arr g_arr cols dc C sem
    A.nc_len A.nc_can A.mo_len A.mo_can A.g_can A.d_can hnc_m hmo_m hg_m hd_m
    hcols_shape hcols_can hcols_val hdc_val hcomp hinterp x' H'
  refine ⟨hsc, hcirc, fun p => ?_⟩
  exact s57_suffixCode4_eq_model_allSlots L.platform c.payment c.compiled
    Compile.unissuedPublic (protocolLayout (PR c)) (WR c).pre (WR c).index (WR c).variant
    noised_c1 mask_only d_arr g_arr cols dc C sem
    A.nc_len A.nc_can A.mo_len A.mo_can A.g_can A.d_can hnc_m hmo_m hg_m hd_m
    hcols_shape hcols_can hcols_val hdc_val hcomp hinterp x' H' p

end JoinSuffixExact

#print axioms stage5_entry_for_row_exact
#print axioms semanticCode_row_eq_exact
#print axioms semantic_success_columns_row_exact
#print axioms s57_stage7_eq_row_exact

end AspisE2E.ExactAlloc
end
