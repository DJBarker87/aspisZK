import AspisRR220Bytes
import AllAddressCollision

/-! Round 221, item 1: the mass of `DomainPrefixAnswer` on the lazy oracle.

A state whose leading 27 bytes are the shared domain prefix has density `256^5 / 256^32 =
1 / 256^27` among the `256^32` states.  Every first read of the lazy oracle returns a fresh
uniform state, so by the first-hit union bound over at most `Q` first reads the event "some
first read answer is a domain state" has mass at most `Q / 256^27`.  A log that is consistent
with one function (every repeated address answered alike) has a domain answer only if some
FIRST read has one, so `DomainPrefixAnswer` of a consistent log is inside that event.  The
statement constrains only the answers; it restricts nothing the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round221
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.UniformStateFirstHit
open AspisRR.Round220

/-- The hit event: some first read of the log answers with a domain state. -/
def DomBad : Bytes → Table Bytes State → State → Prop := fun _ _ f => DomainState f

/-- Two domain states agree on the first 27 coordinates. -/
theorem domain_agree (f g : State) (hf : DomainState f) (hg : DomainState g) (j : Fin 32)
    (hj : j.val < 27) : f j = g j := by
  have a := congrArg (fun l : Bytes => l[j.val]?) hf
  have b := congrArg (fun l : Bytes => l[j.val]?) hg
  simp only [bytes, List.getElem?_take, hj, ite_true, List.getElem?_ofFn, dif_pos j.isLt] at a b
  exact Option.some.inj ((a.trans b.symm) : _)

/-- Counting through an injection into an abstract finite type (no unfolding of the target). -/
theorem card_le_of_injOn {α β : Type} [Fintype β] (s : Finset α) (ψ : α → β)
    (h : ∀ a b, a ∈ s → b ∈ s → ψ a = ψ b → a = b) : s.card ≤ Fintype.card β := by
  classical
  calc s.card ≤ (Finset.univ : Finset β).card :=
        Finset.card_le_card_of_injOn ψ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
          (fun a ha b hb e => h a b (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) e)
    _ = Fintype.card β := Finset.card_univ

/-- At most `256^5` states in any finite set of domain states. -/
theorem domain_card_of (s : Finset State) (hs : ∀ f ∈ s, DomainState f) : s.card ≤ 256 ^ 5 := by
  have h := card_le_of_injOn s
    (fun (f : State) (k : Fin 5) => f ⟨27 + k.val, by omega⟩)
    (by
      intro f g hf hg e
      funext j
      by_cases hj : j.val < 27
      · exact domain_agree f g (hs f hf) (hs g hg) j hj
      · have := congrFun e ⟨j.val - 27, by omega⟩
        have hjj : (⟨27 + (j.val - 27), by omega⟩ : Fin 32) = j := Fin.ext (by simp; omega)
        simpa only [hjj] using this)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact h

open Classical in
-- The linter (not the kernel or elaborator) hits the default recursion depth on the concrete
-- `Fin 32 → Byte` instance term here; it is switched off for this one declaration only.
set_option linter.constructorNameAsVariable false in
theorem domain_card :
    (Finset.univ.filter (fun f : State => DomainState f)).card ≤ 256 ^ 5 := by
  apply domain_card_of
  intro f hf
  rw [Finset.mem_filter] at hf
  exact hf.2

open Classical in
theorem domain_density (i : Bytes) (T : Table Bytes State) :
    mean (fun f : State => indicator (DomBad i T f)) ≤ 1 / (256 : ℚ) ^ 27 := by
  have m := mean_indicator_card (S := State) (fun f => DomainState f)
  have hc : ((Finset.univ.filter (fun f : State => DomainState f)).card : ℚ) ≤ 256 ^ 5 := by
    exact_mod_cast domain_card
  have e32 : ((256 ^ 32 : ℕ) : ℚ) = (256 : ℚ) ^ 5 * 256 ^ 27 := by norm_num
  have hpos : (0 : ℚ) < 256 ^ 27 := by positivity
  unfold DomBad
  rw [m, state_card, e32, div_le_div_iff₀ (by positivity) hpos]
  have := mul_le_mul_of_nonneg_right hc (le_of_lt hpos)
  linarith

theorem dpa_mem (log : List (Bytes × State)) :
    DomainPrefixAnswer log ↔ ∃ q ∈ log, DomainState q.2 := by
  constructor
  · rintro ⟨i, a, u, h, d⟩
    exact ⟨(a, u), List.mem_of_getElem? h, d⟩
  · rintro ⟨q, hq, d⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    exact ⟨i, q.1, q.2, by simpa using hi, d⟩

/-- A consistent log with a domain answer has a first read with a domain answer. -/
theorem dpa_hits (H : Bytes → State) :
    ∀ (log : List (Bytes × State)) (t : Table Bytes State),
      (∀ q ∈ log, q.2 = H q.1) →
      (∀ j b, t j = some b → H j = b ∧ ¬ DomainState b) →
      (∃ q ∈ log, DomainState q.2) → hitsBad DomBad t log := by
  intro log
  induction log with
  | nil => intro t _ _ ⟨q, hq, _⟩; simp at hq
  | cons head rest ih =>
    obtain ⟨i, a⟩ := head
    intro t cons inv ⟨q, hq, hd⟩
    have ha : a = H i := cons (i, a) (List.mem_cons_self ..)
    by_cases hdom : DomainState a
    · by_cases ti : t i = none
      · exact Or.inl ⟨ti, hdom⟩
      · obtain ⟨b, tb⟩ := Option.ne_none_iff_exists'.mp ti
        obtain ⟨hb, nb⟩ := inv i b tb
        exact absurd (by rw [ha, hb] at hdom; exact hdom) nb
    · right
      have hr : q ∈ rest := by
        rcases List.mem_cons.mp hq with rfl | h
        · exact absurd hd hdom
        · exact h
      apply ih (put t i a) (fun r hr' => cons r (List.mem_cons_of_mem _ hr'))
      · intro j b hjb
        unfold put at hjb
        by_cases hji : j = i
        · subst hji
          simp only [ite_true, Option.some.injEq] at hjb
          subst hjb
          exact ⟨ha.symm, hdom⟩
        · simp only [hji, ite_false] at hjb
          exact inv j b hjb
      · exact ⟨q, hr, hd⟩

/-- Mass of a domain-state answer among the first reads of the lazy oracle: at most the
first-read budget times `1 / 256^27`. -/
theorem domain_first_read_mass {O : Type} (Q : Nat) (p : Program Bytes State O)
    (hQ : ∀ H : Bytes → State, firstReads emptyTable (eval H p).1 ≤ Q) :
    lazyMean p emptyTable (fun v => indicator (hitsBad DomBad emptyTable v.1)) ≤
      (Q : ℚ) / (256 : ℚ) ^ 27 := by
  have hN : FirstReadsBound p (emptyTable : Table Bytes State) Q := by
    apply firstReadsBound_of_traces
    intro H
    exact hQ H
  have h := FS.lemmaA p emptyTable Q DomBad (1 / (256 : ℚ) ^ 27) (by positivity)
    (fun i t => domain_density i t) hN
  calc
    _ ≤ (Q : ℚ) * (1 / (256 : ℚ) ^ 27) := h
    _ = _ := by ring

/-- The mass of `DomainPrefixAnswer`: on the lazy oracle, among logs consistent with one
function (the only logs an oracle produces), at most `Q / 256^27`, `Q` the first-read budget. -/
theorem domainPrefixAnswer_mass {O : Type} (Q : Nat) (p : Program Bytes State O)
    (hQ : ∀ H : Bytes → State, firstReads emptyTable (eval H p).1 ≤ Q) :
    lazyMean p emptyTable (fun v => indicator
      ((∃ H : Bytes → State, ∀ q ∈ v.1, q.2 = H q.1) ∧ DomainPrefixAnswer v.1)) ≤
      (Q : ℚ) / (256 : ℚ) ^ 27 := by
  refine le_trans ?_ (domain_first_read_mass Q p hQ)
  apply lazyMean_mono
  intro v
  apply indicator_mono
  rintro ⟨⟨H, hH⟩, d⟩
  refine dpa_hits H v.1 emptyTable hH ?_ ((dpa_mem v.1).mp d)
  intro j b hb
  simp [emptyTable] at hb

#print axioms domain_agree
#print axioms domain_card
#print axioms domain_density
#print axioms dpa_hits
#print axioms domain_first_read_mass
#print axioms domainPrefixAnswer_mass
end AspisRR.Round221
end
