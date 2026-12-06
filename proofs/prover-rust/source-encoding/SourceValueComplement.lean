import SourcePortExtension
import SourceRawFactorEvaluation

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
abbrev ValueCanonical := PVSourcePort.Extension.canonicalQ

/-- Recover the source complement without introducing a refinement hypothesis. -/
noncomputable def nativeComplement (q : K) : K := by
  classical
  exact if h : ∃ c, aspis_core.field.QM31.sub aspis_core.field.QM31.ONE q = ok c then
    Classical.choose h else aspis_core.field.QM31.ZERO

theorem value_one_canonical : ValueCanonical aspis_core.field.QM31.ONE := by
  simp [ValueCanonical,PVSourcePort.Extension.canonicalQ,PVSourcePort.Extension.canonicalC,
    PVSourcePort.M31.Canonical,PVSourcePort.M31.P,aspis_core.field.QM31.ONE]

theorem native_complement_canonical (word64 : PlatformWord64) (q : K)
    (hq : ValueCanonical q) :
    aspis_core.field.QM31.sub aspis_core.field.QM31.ONE q = ok (nativeComplement q) ∧
      ValueCanonical (nativeComplement q) := by
  have hs : ∀ (r : Result K) (P : K → Prop), (r ⦃ P ⦄) ↔ ∃ v, r = ok v ∧ P v := by
    intro r P; cases r <;> simp
  obtain ⟨c,he,hc,_⟩ := (hs _ _).mp
    (PVSourcePort.Extension.qsub_spec word64 _ q value_one_canonical hq)
  have hex : ∃ c, aspis_core.field.QM31.sub aspis_core.field.QM31.ONE q = ok c := ⟨c,he⟩
  have hout := Classical.choose_spec hex
  have heq : Classical.choose hex = c := (Result.ok.injEq.mp (he.symm.trans hout)).symm
  simp only [nativeComplement,dif_pos hex,heq]
  exact ⟨he,hc⟩

theorem source_m31_sub_zero (word64 : PlatformWord64) (a : F)
    (ha : PVSourcePort.M31.Canonical a) : aspis_core.field.M31.sub a 0#u32 = ok a := by
  obtain ⟨c,he,hval,_⟩ := PVSourcePort.M31.sub_canonical word64 a 0#u32 ha (by unfold PVSourcePort.M31.Canonical PVSourcePort.M31.P; decide)
  have hc : c = a := by
    apply UScalar.eq_of_val_eq
    rw [hval]
    have hz : (0#u32).val = 0 := rfl
    rw [hz,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  simpa only [hc] using he

theorem source_m31_sub_self (word64 : PlatformWord64) (a : F)
    (ha : PVSourcePort.M31.Canonical a) : aspis_core.field.M31.sub a a = ok 0#u32 := by
  obtain ⟨c,he,hval,_⟩ := PVSourcePort.M31.sub_canonical word64 a a ha ha
  have hc : c = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [hval,show a.val+PVSourcePort.M31.P-a.val = PVSourcePort.M31.P by omega,Nat.mod_self]
    rfl
  simpa only [hc] using he

theorem source_one_sub_zero (word64 : PlatformWord64) :
    aspis_core.field.QM31.sub aspis_core.field.QM31.ONE aspis_core.field.QM31.ZERO =
      ok aspis_core.field.QM31.ONE := by
  have h00 := source_m31_sub_zero word64 0#u32 (by unfold PVSourcePort.M31.Canonical PVSourcePort.M31.P; decide)
  have h10 := source_m31_sub_zero word64 1#u32 (by unfold PVSourcePort.M31.Canonical PVSourcePort.M31.P; decide)
  simp only [aspis_core.field.QM31.sub,aspis_core.field.CM31.sub,
    aspis_core.field.QM31.ONE,aspis_core.field.QM31.ZERO,h00,h10,bind_tc_ok,bind_ok]

theorem source_one_sub_one (word64 : PlatformWord64) :
    aspis_core.field.QM31.sub aspis_core.field.QM31.ONE aspis_core.field.QM31.ONE =
      ok aspis_core.field.QM31.ZERO := by
  have h00 := source_m31_sub_self word64 0#u32 (by unfold PVSourcePort.M31.Canonical PVSourcePort.M31.P; decide)
  have h11 := source_m31_sub_self word64 1#u32 (by unfold PVSourcePort.M31.Canonical PVSourcePort.M31.P; decide)
  simp only [aspis_core.field.QM31.sub,aspis_core.field.CM31.sub,
    aspis_core.field.QM31.ONE,aspis_core.field.QM31.ZERO,h00,h11,bind_tc_ok,bind_ok]

@[simp] theorem native_complement_zero (word64 : PlatformWord64) :
    nativeComplement aspis_core.field.QM31.ZERO = aspis_core.field.QM31.ONE := by
  have hex : ∃ c, aspis_core.field.QM31.sub aspis_core.field.QM31.ONE aspis_core.field.QM31.ZERO = ok c :=
    ⟨_,source_one_sub_zero word64⟩
  have h := Classical.choose_spec hex
  have he := (Result.ok.injEq.mp ((source_one_sub_zero word64).symm.trans h)).symm
  simpa only [nativeComplement,dif_pos hex] using he

@[simp] theorem native_complement_one (word64 : PlatformWord64) :
    nativeComplement aspis_core.field.QM31.ONE = aspis_core.field.QM31.ZERO := by
  have hex : ∃ c, aspis_core.field.QM31.sub aspis_core.field.QM31.ONE aspis_core.field.QM31.ONE = ok c :=
    ⟨_,source_one_sub_one word64⟩
  have h := Classical.choose_spec hex
  have he := (Result.ok.injEq.mp ((source_one_sub_one word64).symm.trans h)).symm
  simpa only [nativeComplement,dif_pos hex] using he

#print axioms value_one_canonical
#print axioms native_complement_canonical
#print axioms source_m31_sub_zero
#print axioms source_m31_sub_self
#print axioms source_one_sub_zero
#print axioms source_one_sub_one
#print axioms native_complement_zero
#print axioms native_complement_one
end PVSim.SourceGuard
