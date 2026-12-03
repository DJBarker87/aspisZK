import ProgBadLocalize

/-! Two generic facts for the ProgrammingBad charge.
* A non-installed record of one canonical installation means: some address of
  the list was already read or patched in the incoming state, or the list holds
  one address with two different answers.
* The seek to ordinal `k` is unchanged when only ordinal `k`'s coins change. -/
set_option autoImplicit false
namespace ManySpend.ProgBad
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.CampaignSplice

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

/-- Addresses read or patched in an oracle state. -/
def footprint (s : OracleState Q A) : List Q := s.reads.map Prod.fst ++ s.patches.map Prod.fst

/-- One address carrying two different answers inside one list. -/
def Incons (l : List (Q × A)) : Prop := ∃ e ∈ l, ∃ f ∈ l, e.1 = f.1 ∧ e.2 ≠ f.2

theorem eraseDups_nodup' (xs : List (Q × A)) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons a rest =>
    rw [List.eraseDups_cons]
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      have hf := List.mem_filter.mp (List.mem_eraseDups.mp hm)
      simpa using hf.2
    · exact eraseDups_nodup' (rest.filter (fun b => !b == a))
termination_by xs.length
decreasing_by
  have h := List.length_filter_le (fun b => !b == a) rest
  simp only [List.length_cons]
  omega

theorem nodup_fst (xs : List (Q × A)) (unique : xs.Nodup)
    (consistent : ∀ e ∈ xs, ∀ f ∈ xs, e.1 = f.1 → e = f) :
    (xs.map Prod.fst).Nodup := by
  induction xs with
  | nil => simp only [List.map_nil, List.nodup_nil]
  | cons e es ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨f, hf, eq⟩ := List.mem_map.mp hm
      have same := consistent e (List.mem_cons_self) f (List.mem_cons_of_mem _ hf) eq.symm
      rw [same] at absent
      exact absent hf
    · apply ih tail
      intro a ha b hb eq
      exact consistent a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) eq

theorem findReader_mem (rs : List (Q × Origin)) (q : Q) (h : findReader rs q ≠ none) :
    q ∈ rs.map Prod.fst := by
  induction rs with
  | nil => exact (h rfl).elim
  | cons p rest ih =>
    by_cases hp : p.1 = q
    · exact List.mem_map.mpr ⟨p, List.mem_cons_self, hp⟩
    · simp only [findReader, if_neg hp] at h
      obtain ⟨x, hx, e⟩ := List.mem_map.mp (ih h)
      exact List.mem_map.mpr ⟨x, List.mem_cons_of_mem _ hx, e⟩

theorem findPatch_mem (ps : List (Q × A × Nat)) (q : Q) (h : findPatch ps q ≠ none) :
    q ∈ ps.map Prod.fst := by
  induction ps with
  | nil => exact (h rfl).elim
  | cons p rest ih =>
    by_cases hp : p.1 = q
    · exact List.mem_map.mpr ⟨p, List.mem_cons_self, hp⟩
    · simp only [findPatch, if_neg hp] at h
      obtain ⟨x, hx, e⟩ := List.mem_map.mp (ih h)
      exact List.mem_map.mpr ⟨x, List.mem_cons_of_mem _ hx, e⟩

theorem install_drop_cases (owner : Nat) (l : Patch Q A) (s : OracleState Q A)
    (q : Q) (a : A) (out : PatchOutcome)
    (hm : Aux.patch owner q a out ∈ (install owner l.eraseDups s).2) (hne : out ≠ .installed) :
    (∃ z ∈ l, z.1 ∈ footprint s) ∨ Incons l := by
  by_cases hI : Incons l
  · exact Or.inr hI
  · left
    have uniq : (l.eraseDups.map Prod.fst).Nodup := by
      apply nodup_fst _ (eraseDups_nodup' l)
      intro x hx y hy hxy
      by_contra hxy'
      exact hI ⟨x, List.mem_eraseDups.mp hx, y, List.mem_eraseDups.mp hy, hxy,
        fun h2 => hxy' (Prod.ext hxy h2)⟩
    by_contra hno
    have fresh : ∀ z ∈ l.eraseDups, findReader s.reads z.1 = none ∧ findPatch s.patches z.1 = none := by
      intro z hz
      have zl := List.mem_eraseDups.mp hz
      constructor
      · by_contra hr
        exact hno ⟨z, zl, List.mem_append_left _ (findReader_mem _ _ hr)⟩
      · by_contra hp
        exact hno ⟨z, zl, List.mem_append_right _ (findPatch_mem _ _ hp)⟩
    rw [install_clean_journal owner l.eraseDups s uniq fresh] at hm
    obtain ⟨z, _, eq⟩ := List.mem_map.mp hm
    cases eq
    exact hne rfl

variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

omit [DecidableEq Q] [DecidableEq A] in
/-- Ordinal `k`'s coins are never inspected by the seek to `k`, in any mode. -/
theorem seek_draw_congr (mode : Nat → World) (k : Nat) (d d' : Draw Secrets Q A Seed)
    (hf : d.family = d'.family) (ho : d.ownCoins = d'.ownCoins)
    (hc : ∀ i, i ≠ k → d.samplerCoins i = d'.samplerCoins i ∧ d.codeCoins i = d'.codeCoins i ∧
      d.simSamplerCoins i = d'.simSamplerCoins i ∧ d.simCodeCoins i = d'.simCodeCoins i)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, seek RP E mode k d C c st ss i j o = seek RP E mode k d' C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intros; simp only [seek, ih]
  | call r deliver next ih =>
    intro c st ss i j o
    by_cases h : i = k
    · simp only [seek, if_pos h]
    · obtain ⟨h1, h2, h3, h4⟩ := hc i h
      have hcall : ∀ w, pcheckedCall RP w d i c r st ss = pcheckedCall RP w d' i c r st ss := by
        intro w
        cases w <;> simp only [pcheckedCall, checkedCall, hf, h1, h2, h3, h4]
      simp only [seek, if_neg h, hcall, ih]
  | prove x w next ih => intros; simp only [seek, ho, ih]
  | submit code next ih => intros; simp only [seek, ih]
  | advance proposed next ih => intros; simp only [seek, ih]

end ManySpend.ProgBad
#print axioms ManySpend.ProgBad.install_drop_cases
#print axioms ManySpend.ProgBad.seek_draw_congr
