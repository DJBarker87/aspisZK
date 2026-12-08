import R2LS8Interface
import R2LEffectsNonce

/-!
# Stage 8 Prefix Setup from `Stage7To8Values` (`R2LS8PrefixSetup`)

Derives directly from `Stage7To8Values` (with zero extra read/outcome/success hypotheses):
1. `validate_pool_v1_context_of_interface`: `validate_pool_v1_context reserved context = ok (.Ok ())`
2. `leaf_salt_seed_as_ref_of_interface`: `Zeroizing::as_ref` on `reserved.leaf_salt_seed`
3. `package3_canonical_of_interface`: `Package3SemanticInputsCanonical built`
4. `stage8_prefix_witness_of_interface`: `Nonempty (Stage8PrefixWitness H backend built reserved context)`
   via `stage8_exits_settled` (all 24 Stage 8 prefix helpers settled) + `buildStage8PrefixWitness`
5. `prove_from_semantics_reduces_to_suffix`: reduces the REAL `ProverAspis.prover.prove_from_semantics`
   to `(eval H (proveSemanticsSuffixProgram ...)).2`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩

/-- Library row for `zeroize::Zeroizing<[u8; 32]>::as_ref` (same family as `ZeroizingArrayRow 32`). -/
def ZeroizingAsRef32Row (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)) :
    Prop :=
  ∀ a : Array U8 32#usize,
    zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (wrap32 a) = ok (Array.to_slice a)

private theorem array32_eq_refl (a : Array U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a = ok true :=
  PTOP.R2L.byte_array_eq_self a

private theorem array32_ne_refl (a : Array U8 32#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = ok false := by
  unfold core.array.equality.PartialEqArray.ne
  rw [array32_eq_refl]
  simp

/-- Purely from `Stage7To8Values`: `validate_pool_v1_context reserved context = ok (.Ok ())`. -/
theorem validate_pool_v1_context_of_interface
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :
    ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved context = ok (.Ok ()) := by
  have hrc : reserved.reserved_context = context := hI.reserved_context_eq
  have hmn : reserved.mask_nonce = context.mask_nonce := by
    rw [hI.mask_nonce_eq, hI.context_eq]; rfl
  have hctx_ne :
      core.cmp.PartialEq.ne.trait_default
        StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext
        context reserved.reserved_context = ok false := by
    rw [hrc]
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext
      StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq
    simp [array32_eq_refl]
  have hmn_ne :
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        context.mask_nonce reserved.mask_nonce = ok false := by
    rw [hmn]; exact array32_ne_refl _
  unfold ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
  rw [hctx_ne, hmn_ne, hI.context_eq]
  unfold timedSourceContext
  simp [PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1,
    PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1,
    PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT]

/-- Purely from `Stage7To8Values` + `ZeroizingAsRef32Row`: `Zeroizing::as_ref` returns
`Array.to_slice (sourceState saltSeed)`. -/
theorem leaf_salt_seed_as_ref_of_interface
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :
    zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState saltSeed)) := by
  rw [hI.salt_seed_eq]
  exact hasref (sourceState saltSeed)

/-- Purely from `Stage7To8Values`: `Package3SemanticInputsCanonical built` holds
(`ValuePointCanonical built.alpha ∧ EndpointCanonical built.z`). -/
theorem package3_canonical_of_interface
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :
    Package3SemanticInputsCanonical built := by
  have hvc : ∀ {q : aspis_core.field.QM31} {m : Q4}, qm31EqQ4 q m →
      PVSim.SourceGuard.ValueCanonical q := by
    intro q m hm
    obtain ⟨h0, h1, h2, h3⟩ := qm31_canonical_of_eqQ4 hm
    exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    exact hvc (hI.alpha_eq ⟨i, hi⟩)
  · intro i hi
    have hlen : built.z.val.length = 2 := built.z.property
    have hget : built.z.val[i]'(by simpa [hlen] using hi) = built.z.val[i]! := by
      rw [getElem!_pos built.z.val i (by omega)]
    rw [hget]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨hvc hI.z0_eq.1, hvc hI.z0_eq.2⟩
    · exact ⟨hvc hI.z1_eq.1, hvc hI.z1_eq.2⟩

/-- From `Stage7To8Values` + library rows + Stage 8 allocation success:
`Stage8PrefixWitness H backend built reserved context` is inhabited (via `stage8_exits_settled`). -/
theorem stage8_prefix_witness_of_interface
    (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (havail : NativeAllocationSuccess Stage8AllocationRequirements)
    (hres : StdTryReserveExactContents)
    (H : Hash)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :
    Nonempty (Stage8PrefixWitness H backend built reserved context) := by
  obtain ⟨hp8⟩ := stage8_exits_settled platform hmap H backend built reserved context
    hI.messages_len hI.domain_ok
    (validate_pool_v1_context_of_interface hI)
    ⟨Array.to_slice (sourceState saltSeed), leaf_salt_seed_as_ref_of_interface hasref hI⟩
    havail hres
  exact ⟨buildStage8PrefixWitness H backend built reserved context hp8⟩

/-- Exact reduction of the REAL `ProverAspis.prover.prove_from_semantics` into
`proveSemanticsSuffixProgram` using any `w8 : Stage8PrefixWitness`. -/
theorem prove_from_semantics_reduces_to_suffix {C : Type}
    (platform : I1.PlatformWord64)
    (AttemptCheckInst : prover.AttemptCheck C)
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (backend : prover.Backend Hash)
    (built : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (chk : C)
    (w8 : Stage8PrefixWitness H backend built reserved context) :
    prover.prove_from_semantics oracleDigest AttemptCheckInst pub .S2 H backend built
      (reserved, context) chk =
      (eval H (proveSemanticsSuffixProgram AttemptCheckInst .S2 backend built chk
        w8.scp w8.y1 w8.w w8.inactive w8.val1 w8.gamma w8.kappa w8.alpha0 w8.alpha1
        w8.c0bytes w8.c1bytes w8.fbytes w8.root w8.val2 w8.val3 w8.val4 w8.qres w8.t5
        (fun out => .done (ok out)))).2 := by
  have h1 := prove_from_semantics_source_program platform AttemptCheckInst H pub .S2 backend built
    (reserved, context) chk (fun out => .done (ok out))
  have hbind_id :
      Aeneas.Std.bind
        (prover.prove_from_semantics oracleDigest AttemptCheckInst pub .S2 H backend built
          (reserved, context) chk)
        (fun out => (eval H (.done (ok out))).2) =
      prover.prove_from_semantics oracleDigest AttemptCheckInst pub .S2 H backend built
        (reserved, context) chk := by
    simp [eval]
  rw [← hbind_id, h1]
  exact (prove_from_semantics_to_suffix AttemptCheckInst H backend built reserved context chk w8
    (fun out => .done (ok out))).2

#print axioms validate_pool_v1_context_of_interface
#print axioms package3_canonical_of_interface
#print axioms stage8_prefix_witness_of_interface
#print axioms prove_from_semantics_reduces_to_suffix

end PTOP.R2L.S8
end
