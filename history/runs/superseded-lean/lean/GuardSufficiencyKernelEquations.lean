import GuardSufficiencyKernelSection

/-! Forward equations on the actual VPT kernel, using the literal physical
encoding. Unlike an all-record residual dictionary, this needs no recovery
of erased early coordinates. Native fields/base read/embedding remain named. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencyKernelEquations
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyOwnEquations PTOP.GuardSufficiencyFullSlots
open PTOP.GuardSufficiencyPhysicalEquations PTOP.GuardSufficiencyTypedDecoder
open PTOP.GuardSufficiencyLiteralEquations PTOP.GuardSufficiencySectionDecoder
open PTOP.GuardSufficiencyKernelSection PTOP.GuardSufficiencyFoldEntries
variable {f K E Ch : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]

def physicalEncoding (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) :
    Full K E 10 64 22 →ₗ[f] Physical f :=
  (typedCoordinates k e).symm.toLinearMap.comp (decodeRecord baseRead graph)

theorem encoding_coordinates (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (x : Full K E 10 64 22) :
    typedCoordinates k e (physicalEncoding k e baseRead graph x)=decodeRecord baseRead graph x :=
  (typedCoordinates k e).apply_symm_apply _

theorem encoding_kernel_injective
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z) :
    Set.InjOn (physicalEncoding k e baseRead graph) {x | VPT pivot base c (0,x)=0} := by
  intro x hx y hy hxy
  have hd := congrArg (typedCoordinates k e) hxy
  rw [encoding_coordinates,encoding_coordinates] at hd
  rw [← typed_kernel_reconstruct baseRead graph pivot base c AddedBaseRead x hx,
    ← typed_kernel_reconstruct baseRead graph pivot base c AddedBaseRead y hy]
  exact congrArg fullSection hd

theorem kernel_padding_zero (baseRead : K →ₗ[f] f)
    (x : Full K E 10 64 22) (AddedZeroU : extractU x=0) :
    (terminalPadding (0 : (Fin 3 → Fin 10 → K) →ₗ[f] K) (decodeOwn baseRead x)).2=0 := by
  have hc (p : Fin 3) : x.1.2.2.1 p 26=0 := by
    have h := congrFun (congrFun (congrArg (fun u : URecord K 22 => u.1.1) AddedZeroU) p) 16
    simpa [extractU,traceClaims,uLane] using h
  have hd : x.1.2.2.2 26=0 := by
    have h := congrFun (congrArg (fun u : URecord K 22 => u.1.2) AddedZeroU) 16
    simpa [extractU,traceClaims,uLane] using h
  have he (p : Fin 2) : x.2.1 p 26=0 := by
    have h := congrFun (congrFun (congrArg (fun u : URecord K 22 => u.2.1) AddedZeroU) p) 16
    simpa [extractU,uLane] using h
  have ho (q : Fin 22) (s : Fin 4) : x.2.2.2.1 q s 26=0 := by
    have h := congrFun (congrFun (congrFun
      (congrArg (fun u : URecord K 22 => u.2.2) AddedZeroU) q) s) 16
    simpa [extractU,uLane] using h
  apply Prod.ext
  · funext p
    fin_cases p <;> simp [terminalPadding,decodeOwn,keptIndex,hc,hd,he]
  · funext q s
    simp [terminalPadding,decodeOwn,auxIndex,ho]

def instanceVd (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) :=
  literalVd k e c.w c.alpha c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa
    c.queries (fun i => c.embedding (c.cx i)) (fun i => c.embedding (c.cy i)) c.lx c.ly graph

/-- Forward physical equations on the typed kernel. The field/base dictionaries
are named; no equation-entry, section, numeric rank or coverage is assumed. -/
theorem typed_kernel_forward
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedEmbedding : c.embedding=algebraMap K E)
    (x : Full K E 10 64 22) (hx : VPT pivot base c (0,x)=0) :
    instanceVd k e graph pivot c (physicalEncoding k e baseRead graph x)=0 ∧
    physicalH1 (physicalEncoding k e baseRead graph x)=0 := by
  have hr := typed_kernel_reconstruct baseRead graph pivot base c AddedBaseRead x hx
  have hu := PTOP.EndDesignPivot.kernel_u pivot c base x hx
  constructor
  · apply Prod.ext
    · unfold instanceVd
      rw [literal_terminal,encoding_coordinates,hr]
      exact congrArg (fun r => r.1.2.1.1.2) hx
    · apply Prod.ext
      · unfold instanceVd
        rw [literal_fold,encoding_coordinates,hr]
        have hf : foldV (weights pivot c) c.alpha0 c.alpha1 c.kappa c.queries
            (fun i => c.embedding (c.cx i)) (fun i => c.embedding (c.cy i)) c.lx c.ly
            (slotsMap c.embedding c.gamma x)=0 :=
          congrArg (fun r => r.1.2.2) hx
        have hi : x.2.2.1=0 := congrArg (fun r => r.1.2.1.2.2.1) hx
        rw [AddedEmbedding] at hf ⊢
        rw [hf,map_zero]
        change (0,x.2.2.1)=0
        rw [hi]
        rfl
      · change (typedCoordinates k e (physicalEncoding k e baseRead graph x)).2 -
          graph (typedCoordinates k e (physicalEncoding k e baseRead graph x)).1.2.2.2.2.1=0
        rw [encoding_coordinates]
        change graph x.2.2.2.2.2.2.1-graph x.2.2.2.2.2.2.1=0
        exact sub_self _
  · rw [← typed_h1 k e 0 (physicalEncoding k e baseRead graph x),encoding_coordinates]
    change paddingEncode k (terminalPadding 0 (decodeOwn baseRead x)).2=0
    rw [kernel_padding_zero baseRead x hu]
    funext j
    unfold paddingEncode
    split_ifs <;> simp

#print axioms encoding_coordinates
#print axioms encoding_kernel_injective
#print axioms kernel_padding_zero
#print axioms typed_kernel_forward
end PTOP.GuardSufficiencyKernelEquations
