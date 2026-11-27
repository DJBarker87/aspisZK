import GuardSufficiencySectionDecoder

/-! Exact reconstruction of the actual typed specification kernel in the
literal physical section. Only the baseRead identity on base values is an
added field dictionary; the section conditions come from VPT itself. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencyKernelSection
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.TypedSpecPivot
open PTOP.GuardSufficiencyOwnEquations PTOP.GuardSufficiencyFullSlots
open PTOP.GuardSufficiencyPhysicalEquations PTOP.GuardSufficiencyLiteralEquations
open PTOP.GuardSufficiencySectionDecoder PTOP.GuardSufficiencyTerminalSection
variable {f K E Ch : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]

theorem decode_claims (baseRead : K →ₗ[f] f)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) (x : Full K E 10 64 22) :
    (fullSection (decodeRecord baseRead graph x)).1.2.2.1 =
      fun p => kept (fun j => x.1.2.2.1 p (keptIndex j)) := by
  funext p l
  fin_cases p <;> simp [fullSection,decodeRecord,decodeOwn,ownFull,sharedFull,kept]

theorem decode_extra (baseRead : K →ₗ[f] f)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) (x : Full K E 10 64 22) :
    (fullSection (decodeRecord baseRead graph x)).1.2.2.2 =
      kept (fun j => x.1.2.2.2 (keptIndex j)) := by
  funext l
  simp [fullSection,decodeRecord,decodeOwn,ownFull,sharedFull,kept]

theorem decode_endpoints (baseRead : K →ₗ[f] f)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) (x : Full K E 10 64 22) :
    (fullSection (decodeRecord baseRead graph x)).2.1 =
      fun p => kept (fun j => x.2.1 p (keptIndex j)) := by
  funext p l
  fin_cases p <;> simp [fullSection,decodeRecord,decodeOwn,ownFull,sharedFull,kept]

theorem decode_originals (baseRead : K →ₗ[f] f)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) (x : Full K E 10 64 22) :
    (fullSection (decodeRecord baseRead graph x)).2.2.2.1 =
      fun q s => original ((fun j => baseRead (x.2.2.2.1 q s (mIndex j))),
        fun j => x.2.2.2.1 q s (auxIndex j)) := by
  funext q s l
  simp [fullSection,decodeRecord,decodeOwn,ownFull,sharedFull,original]

/-- Pure structural reconstruction, before binding its conditions to VPT. -/
theorem section_reconstruct (baseRead : K →ₗ[f] f)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) (x : Full K E 10 64 22)
    (AddedZeroHead : (x.1.1,x.1.2.1)=(0,0)) (AddedZeroU : extractU x=0)
    (AddedBaseRecover : ∀ q s (l : Fin 29), 16 ≤ l.val ∧ l.val < 26 →
      algebraMap f K (baseRead (x.2.2.2.1 q s l))=x.2.2.2.1 q s l) :
    fullSection (decodeRecord baseRead graph x)=x := by
  rcases trace_zero_of_extract x AddedZeroU with ⟨hc,hd,he,ho⟩
  have hh := (section_head_zero (decodeRecord baseRead graph x)).trans AddedZeroHead.symm
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg (fun p : K × Rounds K 10 => p.1) hh
    · apply Prod.ext
      · exact congrArg (fun p : K × Rounds K 10 => p.2) hh
      · apply Prod.ext
        · rw [decode_claims]
          funext p
          exact kept_roundtrip _ (hc p)
        · rw [decode_extra]
          exact kept_roundtrip _ hd
  · apply Prod.ext
    · rw [decode_endpoints]
      funext p
      exact kept_roundtrip _ (he p)
    · apply Prod.ext
      · simp [fullSection,decodeRecord,ownFull,sharedFull]
      · apply Prod.ext
        · rw [decode_originals]
          funext q s
          exact original_roundtrip baseRead _ (ho q s) (AddedBaseRecover q s)
        · simp [fullSection,decodeRecord,ownFull,sharedFull]

/-- The actual typed-kernel conditions discharge zero head, zero trace, and
the use of baseRead only on ten-M base values. No extra section premise. -/
theorem typed_kernel_reconstruct (baseRead : K →ₗ[f] f)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (x : Full K E 10 64 22) (hx : VPT pivot base c (0,x)=0) :
    fullSection (decodeRecord baseRead graph x)=x := by
  have hh := early_head_zero c.alpha c.w x
    (PTOP.EndDesignPivot.kernel_chart pivot c base x hx)
    (PTOP.EndDesignPivot.kernel_boundary pivot c base x hx)
  apply section_reconstruct baseRead graph x hh
    (PTOP.EndDesignPivot.kernel_u pivot c base x hx)
  intro q s l hl
  apply AddedBaseRead
  have ht : typingA (E:=E) (n:=10) (m:=64) (nq:=22) base x=0 := congrArg Prod.snd hx
  have hv := congrFun (congrFun (congrFun ht q) s) (⟨l.val-16,by omega⟩:Fin 10)
  have hi : mLane (⟨l.val-16,by omega⟩:Fin 10)=l := by
    apply Fin.ext
    simp only [mLane]
    omega
  change (QuotientAddGroup.mk' base.toAddSubgroup)
    (x.2.2.2.1 q s (mLane ⟨l.val-16,by omega⟩))=0 at hv
  rw [hi] at hv
  exact (QuotientAddGroup.eq_zero_iff _).mp hv

#print axioms decode_claims
#print axioms decode_extra
#print axioms decode_endpoints
#print axioms decode_originals
#print axioms section_reconstruct
#print axioms typed_kernel_reconstruct
end PTOP.GuardSufficiencyKernelSection
