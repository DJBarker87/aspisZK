import ComposeCheckZeroCore

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PrivacyGame PrivacyGame.Chain
open ComposeFactor33P ComposeFactor38P ComposeCollision30P ComposeArithmetic25P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Excluded reads have a fixed answer; classified cached answers are
injective. The finite forbidden set counts only already chosen values. -/
structure SafeCheckCache {Addr : Type} [Fintype Addr]
    (S : Finset Addr) (sigma : ↥S → State) (key : Addr → Option WholeKind30)
    (z : State) (used : Finset State) (c : Cache Addr State) : Prop where
  shared : SharedCache25 S sigma c
  forced : ∀ a v, key a = none → c a = some v → v = z
  known : ∀ a v, (key a).isSome = true → c a = some v → v ∈ used
  unique : ∀ a b v, (key a).isSome = true → (key b).isSome = true →
    c a = some v → c b = some v → a = b

theorem exists_unused_state (used : Finset State) (room : used.card < Fintype.card State) :
    ∃ w : State, w ∉ used := by
  by_contra h
  push_neg at h
  have all : (Finset.univ : Finset State) ⊆ used := by intro w _; exact h w
  have hc := Finset.card_le_card all
  simp only [Finset.card_univ] at hc
  omega

/-- One cache-consistent fresh choice preserving the exact collision invariant.
Shared reads and excluded classes keep their prescribed value. -/
theorem safeCheckCache_step {Addr : Type} [Fintype Addr]
    (S : Finset Addr) (sigma : ↥S → State) (key : Addr → Option WholeKind30)
    (z : State) (used : Finset State) (c : Cache Addr State)
    (hs : ∀ a (ha : a ∈ S), key a = none ∧ sigma ⟨a,ha⟩ = z)
    (hc : SafeCheckCache S sigma key z used c)
    (room : used.card < Fintype.card State) (a : Addr) :
    ∃ b : State, read33 S c sigma a b = b ∧
      SafeCheckCache S sigma key z (insert b used) (Function.update c a (some b)) := by
  obtain ⟨w,hw⟩ := exists_unused_state used room
  let b := if key a = none then z else (c a).getD w
  have bnone : key a = none → b = z := by intro hk; simp only [b,hk,ite_true]
  have bold : ∀ v, c a = some v → b = v := by
    intro v hv
    by_cases hk : key a = none
    · exact (bnone hk).trans (hc.forced a v hk hv).symm
    · simp only [b,hk,ite_false,hv,Option.getD_some]
  have bshared : ∀ ha : a ∈ S, b = sigma ⟨a,ha⟩ := by
    intro ha
    exact (bnone (hs a ha).1).trans (hs a ha).2.symm
  have bread : read33 S c sigma a b = b := by
    unfold read33
    split
    · rename_i ha; exact (bshared ha).symm
    · cases hv : c a with
      | none => rfl
      | some v => exact (bold v hv).symm
  have new_unique : ∀ d v, (key a).isSome = true → (key d).isSome = true →
      c d = some v → b = v → a = d := by
    intro d v hka hkd hd hb
    have hkn : key a ≠ none := by intro he; rw [he] at hka; cases hka
    cases ha : c a with
    | some va =>
      have hva : va = v := (bold va ha).symm.trans hb
      exact hc.unique a d v hka hkd (by simpa only [hva] using ha) hd
    | none =>
      have bw : b = w := by simp only [b,hkn,ite_false,ha,Option.getD_none]
      have hv := hc.known d v hkd hd
      exact (hw (by simpa only [← hb,bw] using hv)).elim
  refine ⟨b,bread,?_⟩
  constructor
  · exact shared_cache_update25 S sigma c hc.shared a b (fun ha => bshared ha)
  · intro d v hk hv
    by_cases hd : d = a
    · subst d
      have he : b = v := Option.some.inj (by simpa only [Function.update_self] using hv)
      exact he.symm.trans (bnone hk)
    · exact hc.forced d v hk (by simpa only [Function.update_of_ne hd] using hv)
  · intro d v hk hv
    by_cases hd : d = a
    · subst d
      have he : b = v := Option.some.inj (by simpa only [Function.update_self] using hv)
      exact he ▸ Finset.mem_insert_self b used
    · exact Finset.mem_insert_of_mem (hc.known d v hk (by simpa only [Function.update_of_ne hd] using hv))
  · intro d e v hkd hke hd he
    by_cases hda : d = a
    · subst d
      by_cases hea : e = a
      · exact hea.symm
      · exact new_unique e v hkd hke
          (by simpa only [Function.update_of_ne hea] using he)
          (Option.some.inj (by simpa only [Function.update_self] using hd))
    · by_cases hea : e = a
      · subst e
        exact (new_unique d v hke hkd
          (by simpa only [Function.update_of_ne hda] using hd)
          (Option.some.inj (by simpa only [Function.update_self] using he))).symm
      · exact hc.unique d e v hkd hke
          (by simpa only [Function.update_of_ne hda] using hd)
          (by simpa only [Function.update_of_ne hea] using he)

/-- Equal classified event answers would contradict the final cache invariant.
The exact CollEv38 predicate, including first-touch tests, is retained. -/
theorem no_collision_of_safe_cache {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (sigma : ↥S → State) (key : Addr → Option WholeKind30)
    (z : State) (used : Finset State) (r : Res38 Addr O)
    (hc : SafeCheckCache S sigma key z used r.cache)
    (he : ∀ e ∈ r.evs, r.cache e.addr = some e.val) : ¬ CollEv38 key r.evs := by
  rintro ⟨i,j,ei,ej,_,hi,hj,_,_,hd,hki,hkj,hv⟩
  have hci := he ei (List.mem_of_getElem? hi)
  have hcj := he ej (List.mem_of_getElem? hj)
  exact hd (hc.unique ei.addr ej.addr ei.val hki hkj hci (by simpa only [hv] using hcj))

#print axioms exists_unused_state
#print axioms safeCheckCache_step
#print axioms no_collision_of_safe_cache
end PTOP.ComposeCheckZero
end
