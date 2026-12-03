import ProgrammedInstallClean
import ProgrammedSharedDiagnostics

/-! Installation provenance, without successful-installation assumptions. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Q A : Type} [DecidableEq Q]

theorem reader_none (rs : List (Q × Origin)) (q : Q) :
    findReader rs q = none ↔ ∀ z ∈ rs, z.1 ≠ q := by
  induction rs with
  | nil => simp [findReader]
  | cons z zs ih =>
    by_cases h : z.1 = q <;> simp [findReader,h,ih]

theorem patch_none (ps : List (Q × A × Nat)) (q : Q) :
    findPatch ps q = none ↔ ∀ z ∈ ps, z.1 ≠ q := by
  induction ps with
  | nil => simp [findPatch]
  | cons z zs ih =>
    by_cases h : z.1 = q <;> simp [findPatch,h,ih]

theorem install_reads (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    (install owner p s).1.reads = s.reads := by
  induction p generalizing s with
  | nil => rfl
  | cons z zs ih =>
    rw [install_cons_state,ih]
    unfold step
    cases classify s z.1 <;> rfl

/-- An installed point is either old or came from this programming list.
Dropped entries need not have been installed. -/
theorem install_patch_source (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    ∀ z ∈ (install owner p s).1.patches,
      z ∈ s.patches ∨ ∃ e ∈ p, z = (e.1,e.2,owner) := by
  induction p generalizing s with
  | nil => intro z hz; exact Or.inl hz
  | cons e es ih =>
    intro z hz
    rw [install_cons_state] at hz
    rcases ih _ z hz with hz | ⟨w,hw,eq⟩
    · unfold step at hz
      cases hc : classify s e.1 with
      | installed =>
        simp only [hc] at hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr ⟨e,List.mem_cons_self,rfl⟩
        · exact Or.inl hz
      | readBefore o => exact Or.inl (by simpa only [hc] using hz)
      | patchedBefore k => exact Or.inl (by simpa only [hc] using hz)
    · exact Or.inr ⟨w,List.mem_cons_of_mem _ hw,eq⟩

/-- A second internally unique installation after public-only reads can be
bad only at an address occurring in the first installation's actual list. -/
theorem second_install_overlap (shared : Q → Prop) (first second selected : Nat)
    (p t : Patch Q A) (s : OracleState Q A) (rs : List (Q × Origin))
    (empty : s.patches = []) (reads : ∀ z ∈ rs, shared z.1)
    (safe : ∀ e ∈ t, ¬ shared e.1) (unique : (t.map Prod.fst).Nodup)
    (bad : ProgrammingBad selected (install second t
      {(install first p s).1 with reads := rs}).2) :
    ∃ e ∈ t, ∃ f ∈ p, e.1 = f.1 := by
  classical
  obtain ⟨e,he,prior⟩ := install_bad_prior second selected t _ unique bad
  have rn : findReader rs e.1 = none := (reader_none rs e.1).mpr (by
    intro z hz eq
    exact safe e he (eq ▸ reads z hz))
  rcases prior with hr | hp
  · exact False.elim (hr rn)
  · have ex : ∃ z ∈ (install first p s).1.patches, z.1 = e.1 := by
      by_contra h
      apply hp
      apply (patch_none _ _).mpr
      simpa only [not_exists,not_and] using h
    obtain ⟨z,hz,eq⟩ := ex
    rcases install_patch_source first p s z hz with old | ⟨f,hf,eqf⟩
    · rw [empty] at old
      exact False.elim (List.not_mem_nil old)
    · exact ⟨e,he,f,hf,eq.symm.trans (congrArg Prod.fst eqf)⟩

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.reader_none
#print axioms HonestCall.RevPublic.patch_none
#print axioms HonestCall.RevPublic.install_reads
#print axioms HonestCall.RevPublic.install_patch_source
#print axioms HonestCall.RevPublic.second_install_overlap
