import AspisRR216Node
import AllAddressCollisionTrace

/-! Round 216, item 2 (the probabilistic part): the shift-coincidence event.

`Ev tr`: two entries of the trace have answers `w` and `v` with `w = shiftS v`, that is, the
answer `w` is the byte `0x12` followed by the first 31 bytes of the answer `v` (the two entries may
be the same).  An honest tree-node address `0x12 ++ left ++ right` can be decoded at a table only
if the table holds a cell whose answer is `shiftS left` (`node_decodes_anchor`), and `left` is
the answer of an entry of the same tree log, so a decoded honest node read forces `Ev` on the
trace.

* `shift_density`: at a fresh read with a table covered by fewer than `Q` addresses, the answer
  lies in the shift-coincidence set with probability at most `257 * Q / 256^32`.
* `shift_mass`: for every program that makes at most `Q` first reads along every oracle, the
  mass of `hitsBad (shiftBad Q)` is at most `Q * (257 * Q / 256^32)` (round 22's lemma A).
* `ev_hitsBad`: along a consistent trace with at most `Q` first reads, `Ev` implies `hitsBad`.
* `Ev_mass`: the mass of `Ev` on the trace of such a program.

Nothing here constrains what the adversary submits or queries; the premise is the first-read
count, as in the existing collision bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round216
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.UniformStateFirstHit
open AspisR1 AspisR1.AllAddressCollision AspisR1.AllAddressCollisionTrace

/-- The state whose bytes are all `0x12`. -/
def c0 : State := fun _ => (0x12 : AspisV8R19.DuplexFrames.Byte)

theorem shiftS_succ (f : State) (k : Nat) (hk : k + 1 < 32) :
    shiftS f ⟨k + 1, hk⟩ = f ⟨k, by omega⟩ := by
  simp [shiftS]

theorem shiftS_zero (f : State) (hk : 0 < 32) : shiftS f ⟨0, hk⟩ = 0x12 := by
  simp [shiftS]

/-- The only state equal to its own shift is `c0`. -/
theorem fixed_shift (f : State) (h : f = shiftS f) : f = c0 := by
  have key : ∀ k (hk : k < 32), f ⟨k, hk⟩ = 0x12 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have := congrFun h ⟨0, hk⟩
      rw [shiftS_zero] at this
      exact this
    | succ k ih =>
      intro hk
      have := congrFun h ⟨k + 1, hk⟩
      rw [shiftS_succ] at this
      rw [this]
      exact ih _
  funext j
  exact key j.val j.isLt

/-- The state and the last byte determine a state, given its shift. -/
theorem shift_inj : Function.Injective (fun f : State => (shiftS f, f ⟨31, by norm_num⟩)) := by
  intro f f' h
  have h1 : shiftS f = shiftS f' := congrArg Prod.fst h
  have h2 : f ⟨31, by norm_num⟩ = f' ⟨31, by norm_num⟩ := congrArg Prod.snd h
  funext j
  by_cases hj : j.val < 31
  · obtain ⟨k, hk⟩ : ∃ k, j.val = k := ⟨_, rfl⟩
    have := congrFun h1 ⟨k + 1, by omega⟩
    rw [shiftS_succ, shiftS_succ] at this
    have e : j = ⟨k, by omega⟩ := Fin.ext hk
    rw [e]
    exact this
  · have e : j = ⟨31, by norm_num⟩ := Fin.ext (by show j.val = 31; have := j.isLt; omega)
    rw [e]
    exact h2

/-- The bad set of a fresh read: a table covered by fewer than `Q` addresses, and the answer is
its own shift, or the shift of the answer is an earlier answer, or the answer is the shift of an
earlier answer. -/
def shiftBad {I : Type} (Q : Nat) (_a : I) (T : Table I State) (f : State) : Prop :=
  Small T Q ∧ (f = shiftS f ∨ (∃ b, T b = some (shiftS f)) ∨ ∃ b w, T b = some w ∧ f = shiftS w)

/-- Mass of the values whose image meets the range of a map from a finite type. -/
theorem mass_image {S B J : Type} [Fintype S] [DecidableEq S] [Nonempty S] [DecidableEq B]
    [Fintype J] (e : S → B) (he : Function.Injective e) (g : J → B) :
    mean (fun f : S => indicator (∃ x : J, g x = e f)) ≤
      (Fintype.card J : ℚ) / (Fintype.card S : ℚ) := by
  classical
  have h := mean_exists_prefix_le e he (fun _ : J => True) g
  have hc : (Finset.univ.filter (fun _ : J => True)).card = Fintype.card J := by
    simp
  rw [hc] at h
  refine le_trans (le_of_eq ?_) h
  apply mean_congr
  intro f
  apply indicator_iff
  simp

theorem mass_shift_pre {I : Type} (T : Table I State) (s : Finset I)
    (hcover : ∀ b, T b ≠ none → b ∈ s) :
    mean (fun f : State => indicator (∃ b, T b = some (shiftS f))) ≤
      (256 * (s.card : ℚ)) / (Fintype.card State : ℚ) := by
  classical
  let g2 : ({b // b ∈ s} × Fin 256) → State × AspisV8R19.DuplexFrames.Byte :=
    fun x => ((T x.1.val).getD default, x.2)
  have h := mass_image (fun f : State => (shiftS f, f ⟨31, by norm_num⟩)) shift_inj g2
  have hc : Fintype.card ({b // b ∈ s} × Fin 256) = s.card * 256 := by simp
  rw [hc] at h
  refine le_trans ?_ (le_trans h (le_of_eq ?_))
  · apply mean_mono
    intro f
    apply indicator_mono
    rintro ⟨b, hb⟩
    have hbs : b ∈ s := hcover b (by rw [hb]; exact Option.some_ne_none _)
    exact ⟨(⟨b, hbs⟩, f ⟨31, by norm_num⟩), by simp [g2, hb]⟩
  · push_cast; ring

theorem mass_shift_post {I : Type} (T : Table I State) (s : Finset I)
    (hcover : ∀ b, T b ≠ none → b ∈ s) :
    mean (fun f : State => indicator (∃ b w, T b = some w ∧ f = shiftS w)) ≤
      (s.card : ℚ) / (Fintype.card State : ℚ) := by
  classical
  let g3 : {b // b ∈ s} → State := fun x => shiftS ((T x.val).getD default)
  have h := mass_image (fun f : State => f) (fun _ _ h => h) g3
  have hc : Fintype.card {b // b ∈ s} = s.card := by simp
  rw [hc] at h
  refine le_trans ?_ h
  apply mean_mono
  intro f
  apply indicator_mono
  rintro ⟨b, w, hb, hf⟩
  have hbs : b ∈ s := hcover b (by rw [hb]; exact Option.some_ne_none _)
  exact ⟨⟨b, hbs⟩, by simp [g3, hb, hf]⟩

theorem mass_fixed : mean (fun f : State => indicator (f = shiftS f)) ≤
    1 / (Fintype.card State : ℚ) := by
  classical
  have m1 : mean (fun f : State => indicator (f = c0)) = 1 / (Fintype.card State : ℚ) :=
    mean_indicator_eq c0
  rw [← m1]
  apply mean_mono
  intro f
  exact indicator_mono (fun h => fixed_shift f h)

theorem indicator_shiftBad_le {I : Type} (Q : Nat) (a : I) (T : Table I State) (f : State) :
    indicator (shiftBad Q a T f) ≤
      indicator (f = shiftS f) + indicator (∃ b, T b = some (shiftS f)) +
        indicator (∃ b w, T b = some w ∧ f = shiftS w) := by
  have h0 : indicator (shiftBad Q a T f) ≤ indicator (f = shiftS f ∨
      (∃ b, T b = some (shiftS f)) ∨ ∃ b w, T b = some w ∧ f = shiftS w) :=
    indicator_mono (fun h => h.2)
  have h1 := indicator_or_le (f = shiftS f)
    ((∃ b, T b = some (shiftS f)) ∨ ∃ b w, T b = some w ∧ f = shiftS w)
  have h2 := indicator_or_le (∃ b, T b = some (shiftS f)) (∃ b w, T b = some w ∧ f = shiftS w)
  linarith

theorem shift_arith (n Q : Nat) (c : ℚ) (hc : 0 < c) (hn : n < Q) :
    1 / c + 256 * (n : ℚ) / c + (n : ℚ) / c ≤ 257 * (Q : ℚ) / c := by
  have hq : (n : ℚ) + 1 ≤ Q := by exact_mod_cast Nat.succ_le_of_lt hn
  have e : 1 / c + 256 * (n : ℚ) / c + (n : ℚ) / c = (1 + 257 * (n : ℚ)) / c := by ring
  rw [e]
  apply div_le_div_of_nonneg_right _ hc.le
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  nlinarith

theorem shift_density {I : Type} [DecidableEq I] (Q : Nat) (a : I) (T : Table I State) :
    mean (fun f : State => indicator (shiftBad Q a T f)) ≤
      257 * (Q : ℚ) / (Fintype.card State : ℚ) := by
  classical
  have hden : (0 : ℚ) < (Fintype.card State : ℚ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty State from ⟨default⟩))
  by_cases hsmall : Small T Q
  · obtain ⟨s, hs, hcover⟩ := hsmall
    have m1 := mass_fixed
    have m2 := mass_shift_pre T s hcover
    have m3 := mass_shift_post T s hcover
    have hpt := fun f : State => indicator_shiftBad_le Q a T f
    have h1 := mean_mono hpt
    rw [mean_add, mean_add] at h1
    exact h1.trans ((add_le_add (add_le_add m1 m2) m3).trans
      (shift_arith s.card Q _ hden hs))
  · have he : ∀ f : State, indicator (shiftBad Q a T f) = 0 := by
      intro f
      simp only [shiftBad, hsmall, false_and, indicator_false]
    rw [mean_congr he, mean_const]
    exact div_nonneg (by positivity) hden.le

theorem shift_mass {O : Type} (Q : Nat) (p : Program Bytes State O)
    (hQ : ∀ H : Bytes → State, firstReads emptyTable (eval H p).1 ≤ Q) :
    lazyMean p emptyTable (fun v => indicator (hitsBad (shiftBad Q) emptyTable v.1)) ≤
      (Q : ℚ) * (257 * (Q : ℚ) / (Fintype.card State : ℚ)) := by
  have hN : FirstReadsBound p (emptyTable : Table Bytes State) Q := by
    apply firstReadsBound_of_traces
    intro H
    exact hQ H
  have hden : (0 : ℚ) < (Fintype.card State : ℚ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty State from ⟨default⟩))
  exact FS.lemmaA p emptyTable Q (shiftBad Q) (257 * (Q : ℚ) / (Fintype.card State : ℚ))
    (div_nonneg (by positivity) hden.le) (shift_density Q) hN

/-- Two entries of the trace whose answers are related by the shift. -/
def Ev (tr : List (Bytes × State)) : Prop :=
  ∃ q1 ∈ tr, ∃ q2 ∈ tr, q1.2 = shiftS q2.2

theorem Ev_mono {tr tr' : List (Bytes × State)} (h : ∀ q ∈ tr, q ∈ tr') (hev : Ev tr) : Ev tr' := by
  obtain ⟨q1, h1, q2, h2, e⟩ := hev
  exact ⟨q1, h q1 h1, q2, h q2 h2, e⟩

theorem ev_hitsBad (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (hcons : ∀ q ∈ tr, q.2 = H q.1) (hQ : firstReads emptyTable tr ≤ Q) (hev : Ev tr) :
    hitsBad (shiftBad Q) emptyTable tr := by
  classical
  obtain ⟨q1, h1, q2, h2, e⟩ := hev
  have ha1 : Read tr q1.1 := List.mem_map.mpr ⟨q1, h1, rfl⟩
  have ha2 : Read tr q2.1 := List.mem_map.mpr ⟨q2, h2, rfl⟩
  have hv1 : q1.2 = H q1.1 := hcons q1 h1
  have hv2 : q2.2 = H q2.1 := hcons q2 h2
  have e' : H q1.1 = shiftS (H q2.1) := by rw [← hv1, ← hv2]; exact e
  by_cases hne : q1.1 = q2.1
  · have hself : H q1.1 = shiftS (H q1.1) := by
      have h3 := e'
      rw [← hne] at h3
      exact h3
    apply FS.hitsBad_of_first (shiftBad Q) H q1.1 tr emptyTable hcons ha1 rfl
    exact ⟨small_before_read H tr q1.1 hcons ha1 Q hQ, Or.inl hself⟩
  · rcases before_total tr q1.1 q2.1 ha1 ha2 hne with hb | hb
    · -- q1 first: at the read of q2 the table holds q1's cell
      apply FS.hitsBad_of_first (shiftBad Q) H q2.1 tr emptyTable hcons ha2 rfl
      refine ⟨small_before_read H tr q2.1 hcons ha2 Q hQ, Or.inr (Or.inl ⟨q1.1, ?_⟩)⟩
      rw [tableBefore_eq H tr emptyTable q2.1 q1.1 hcons, if_pos hb, e']
    · -- q2 first: at the read of q1 the table holds q2's cell
      apply FS.hitsBad_of_first (shiftBad Q) H q1.1 tr emptyTable hcons ha1 rfl
      refine ⟨small_before_read H tr q1.1 hcons ha1 Q hQ, Or.inr (Or.inr ⟨q2.1, H q2.1, ?_, e'⟩)⟩
      rw [tableBefore_eq H tr emptyTable q1.1 q2.1 hcons, if_pos hb]

/-- The mass of the shift-coincidence event on the trace of a program with at most `Q` first
reads. -/
theorem Ev_mass {O : Type} (Q : Nat) (p : Program Bytes State O)
    (hQ : ∀ H : Bytes → State, firstReads emptyTable (eval H p).1 ≤ Q) :
    lazyMean p emptyTable (fun v => indicator (Ev v.1)) ≤
      (Q : ℚ) * (257 * (Q : ℚ) / (Fintype.card State : ℚ)) := by
  refine le_trans ?_ (shift_mass Q p hQ)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  exact indicator_mono (fun hev => ev_hitsBad H _ Q (FS.eval_consistent H p) (hQ H) hev)

#print axioms shiftS_succ
#print axioms fixed_shift
#print axioms shift_inj
#print axioms mass_image
#print axioms mass_shift_pre
#print axioms mass_shift_post
#print axioms mass_fixed
#print axioms indicator_shiftBad_le
#print axioms shift_arith
#print axioms shift_density
#print axioms shift_mass
#print axioms ev_hitsBad
#print axioms Ev_mass
end AspisRR.Round216
end
