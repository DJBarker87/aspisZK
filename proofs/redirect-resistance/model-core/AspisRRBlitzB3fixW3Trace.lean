import AspisRRBlitzB3fixScrubbed

set_option autoImplicit false
namespace AspisRR.BlitzB3fix.W3Trace
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSimSplit AspisRR.RealSwap
open AspisRR.BlitzB3fix.View
variable {Public Request Publication Q A Ctx : Type} [DecidableEq Q]
attribute [local instance] Classical.propDecidable

/-- Reads through the first X-read, and attempted patches strictly before it.
Outcomes are deliberately omitted: an attempted point is retained even if dropped. -/
noncomputable def cut (X : Q → Prop) :
    List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) → List Q × List (Nat × Q × A)
  | [] => ([], [])
  | .inl (.read _ q _) :: J => if X q then ([q], []) else
      (q :: (cut X J).1, (cut X J).2)
  | .inr (.patch i q a _) :: J => ((cut X J).1, (i,q,a) :: (cut X J).2)
  | _ :: J => cut X J

theorem cut_hitList (X : Q → Prop) (ps : List (Q × A × Nat)) (o : Origin) (q : Q)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    cut X (hitList ps o q ++ J) = cut X J := by
  cases h : findPatch ps q <;> simp [hitList, h, cut]

theorem cut_install (X : Q → Prop) (i : Nat) (p : Patch Q A) :
    ∀ (s : OracleState Q A) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)),
    cut X ((install i p s).2.map Sum.inr ++ J) =
      ((cut X J).1, p.map (fun qa => (i,qa.1,qa.2)) ++ (cut X J).2) := by
  induction p with
  | nil => intro s J; rfl
  | cons qa p ih =>
    intro s J
    obtain ⟨q,a⟩ := qa
    cases hc : classify s q <;> simp only [install, hc, List.map_cons, List.cons_append, cut]
    all_goals rw [ih]

theorem cut_read {R : Type} (X : Q → Prop) (H : Q → A) (o : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    cut X ((PTrace.read o q next).runFrom H s).journal =
      if X q then ([q], []) else
        let z := cut X ((next (effective s.patches H q)).runFrom H
          {s with reads := (q,o)::s.reads}).journal
        (q :: z.1, z.2) := by
  rw [runFrom_read_eq]
  simp only [cut]
  split
  · rfl
  · rw [cut_hitList]

theorem cut_program {R : Type} (X : Q → Prop) (H : Q → A) (i : Nat) (p : Patch Q A)
    (next : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    cut X ((PTrace.program i p next).runFrom H s).journal =
      let z := cut X (next.runFrom H (install i p s).1).journal
      (z.1, p.map (fun qa => (i,qa.1,qa.2)) ++ z.2) := by
  exact cut_install X i p s _

/-- Full and shown-only executions have the SAME prefix up to the first hidden
address, including the attempted patch points and their ordinals. -/
theorem cut_agree {R : Type} (X : Q → Prop) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s1 s2, Agree X s1 s2 → cut X (T.runFrom H s1).journal = cut X (T.runFrom H s2).journal := by
  induction T with
  | done r => intro s1 s2 h; rfl
  | mark e next ih => intro s1 s2 h; exact ih s1 s2 h
  | program i p next ih =>
    intro s1 s2 h
    rw [cut_program, cut_program, ih _ _ (install_agree X i p s1 s2 h)]
  | read o q next ih =>
    intro s1 s2 h
    rw [cut_read, cut_read]
    by_cases hx : X q
    · simp only [if_pos hx]
    · simp only [if_neg hx]
      have hp := h.2.1 q hx
      have ha : effective s1.patches H q = effective s2.patches H q := by
        unfold effective; rw [hp]
      have hr : Agree X {s1 with reads := (q,o)::s1.reads} {s2 with reads := (q,o)::s2.reads} := by
        refine ⟨by simp only [h.1], h.2.1, ?_⟩
        intro q' hx'
        have hn : q ≠ q' := fun e => hx (e ▸ hx')
        simpa only [findReader, if_neg hn] using h.2.2 q' hx'
      have he := ih (effective s1.patches H q) _ _ hr
      simpa only [← ha] using congrArg (fun z => (q :: z.1, z.2)) he

/-- If a hidden address occurs in the first B reads, the stopped prefix also
contains a hidden address and has length at most B. -/
theorem cut_bounded (X : Q → Prop)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    ∀ B, (∃ q, X q ∧ q ∈ (rAddrs (entries J)).take B) →
      (cut X J).1.length ≤ B ∧ ∃ q, X q ∧ q ∈ (cut X J).1 := by
  induction J with
  | nil => intro B h; simpa [entries, rAddrs] using h
  | cons e J ih =>
    intro B h
    cases e with
    | inr a =>
      cases a <;> simpa only [cut, entries_inr] using ih B h
    | inl e =>
      cases e with
      | event e => exact ih B h
      | read o q a =>
        cases B with
        | zero => simp [entries, rAddrs] at h
        | succ B =>
          simp only [entries_inl, rAddrs, List.take_succ_cons, List.mem_cons] at h
          by_cases hx : X q
          · simp only [cut, if_pos hx, List.length_singleton]
            exact ⟨Nat.succ_le_succ (Nat.zero_le _), q, hx, List.mem_cons_self ..⟩
          · have ht : ∃ q', X q' ∧ q' ∈ (rAddrs (entries J)).take B := by
              obtain ⟨q', hq', he | hm⟩ := h
              · exact False.elim (hx (he ▸ hq'))
              · exact ⟨q', hq', hm⟩
            obtain ⟨hl,q',hx',hm⟩ := ih B ht
            simp only [cut, if_neg hx, List.length_cons]
            exact ⟨Nat.succ_le_succ hl,q',hx',List.mem_cons_of_mem _ hm⟩

theorem cut_patch_mem (X : Q → Prop)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (i : Nat) (q : Q) (a : A) :
    (i,q,a) ∈ (cut X J).2 → ∃ out, Aux.patch i q a out ∈ auxOf J := by
  induction J with
  | nil => simp [cut]
  | cons e J ih =>
    cases e with
    | inl e =>
      cases e with
      | event e => exact ih
      | read o q' a' =>
        by_cases hx : X q'
        · simp [cut, hx]
        · simpa only [cut, if_neg hx, auxOf] using ih
    | inr x =>
      cases x with
      | patchedRead o q' k =>
        intro h
        obtain ⟨out,hm⟩ := ih h
        exact ⟨out,List.mem_cons_of_mem _ hm⟩
      | patch k q' a' out =>
        intro h
        simp only [cut, List.mem_cons] at h
        rcases h with he | hm
        · cases he
          exact ⟨out,List.mem_cons_self ..⟩
        · obtain ⟨out',hm'⟩ := ih hm
          exact ⟨out',List.mem_cons_of_mem _ hm'⟩

/-- First-divergence lemma for read erasure. The state relation ViewExcept
requires equal effective answers everywhere, and equal patch availability
outside D. Each read preserves it; each patch avoiding D preserves it.
The only other exit is an ACTUAL source-prefix patch attempt in D. -/
theorem erasure_first_divergence {R : Type} (X D : Q → Prop) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s1 s2, ViewExcept D H s1 s2 →
      (∃ q, X q ∧ q ∈ (cut X (T.runFrom H s1).journal).1) →
      (∃ i q a, (i,q,a) ∈ (cut X (T.runFrom H s1).journal).2 ∧ D q) ∨
      (∃ q, X q ∧ q ∈ (rAddrs (entries (T.runFrom H s2).journal)).take
        (cut X (T.runFrom H s1).journal).1.length) := by
  induction T with
  | done r => intro s1 s2 hv hh; simpa [PTrace.runFrom,cut] using hh
  | mark e next ih => intro s1 s2 hv hh; exact ih s1 s2 hv hh
  | read o q next ih =>
    intro s1 s2 hv hh
    rw [cut_read] at hh ⊢
    by_cases hx : X q
    · apply Or.inr
      refine ⟨q,hx,?_⟩
      rw [if_pos hx, runFrom_read_eq]
      simp [entries_append, entries_hitList, rAddrs]
    · simp only [if_neg hx] at hh ⊢
      have ha := (hv q).1
      have ht : ∃ q', X q' ∧ q' ∈ (cut X ((next (effective s1.patches H q)).runFrom H
          {s1 with reads := (q,o)::s1.reads}).journal).1 := by
        simp only [List.mem_cons] at hh
        obtain ⟨q',hx',he | hm⟩ := hh
        · exact False.elim (hx (he ▸ hx'))
        · exact ⟨q',hx',hm⟩
      rcases ih (effective s1.patches H q) _ _ (AspisRR.BlitzB3fix.View.view_read D H s1 s2 q o hv) ht with hp | hr
      · exact Or.inl hp
      · apply Or.inr
        obtain ⟨q',hx',hm⟩ := hr
        refine ⟨q',hx',?_⟩
        rw [runFrom_read_eq]
        simp only [entries_inl, entries_append, entries_hitList, List.nil_append, rAddrs,
          List.length_cons, List.take_succ_cons]
        rw [← ha]
        exact List.mem_cons_of_mem _ hm
  | program i p next ih =>
    intro s1 s2 hv hh
    rw [cut_program] at hh ⊢
    by_cases hp : ∃ qa ∈ p, D qa.1
    · obtain ⟨⟨q,a⟩,hm,hd⟩ := hp
      exact Or.inl ⟨i,q,a,List.mem_append_left _ (List.mem_map.mpr ⟨(q,a),hm,rfl⟩),hd⟩
    · have hn : ∀ qa ∈ p, ¬ D qa.1 := by
        intro qa hm hd; exact hp ⟨qa,hm,hd⟩
      rcases ih _ _ (AspisRR.BlitzB3fix.View.view_install D i p H s1 s2 hv hn) hh with hc | hr
      · obtain ⟨j,q,a,hm,hd⟩ := hc
        exact Or.inl ⟨j,q,a,List.mem_append_right _ hm,hd⟩
      · apply Or.inr
        simpa only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append] using hr

/-- Deterministic post-call bridge, with no freshness or probability premise.
The full and shown-only runs align through their first hidden read. Equality
of the raw/scrubbed full journals transfers that prefix. Read erasure either
preserves its bounded hidden hit or supplies an attempted patch in the ACTUAL
full suffix at an erased address. The store premise is consumed only as equality
of journals for this draw, never as a hidden-read implication. -/
theorem postcall_first_divergence {R : Type} (k B : Nat) (P : Patch Q A)
    (sC : OracleState Q A) (g : Q → Bool) (H : Q → A)
    (T U : PTrace Public Request Publication Q A Ctx R)
    (hn : NoProg k T) (ho : OwnInv k (fun _ => False) sC)
    (hj : (T.runFrom H (install k (P.filter (fun qa => g qa.1)) sC).1).journal =
      (U.runFrom H (install k (P.filter (fun qa => g qa.1)) sC).1).journal)
    (hb : nReads (entries (T.runFrom H (install k P sC).1).journal) ≤ B)
    (o : Origin) (q : Q)
    (hh : Aux.patchedRead o q k ∈ auxOf (T.runFrom H (install k P sC).1).journal)
    (hg : g q = false) :
    (∃ j q' a out, Aux.patch j q' a out ∈ auxOf (T.runFrom H (install k P sC).1).journal ∧
      removed k (install k (P.filter (fun qa => g qa.1)) sC).1 q') ∨
    (∃ qa ∈ P, g qa.1 = false ∧ qa.1 ∈
      (rAddrs (entries (U.runFrom H
        (eraseCallReads k (install k (P.filter (fun qa => g qa.1)) sC).1)).journal)).take B) := by
  let X : Q → Prop := fun q' => (∃ a, (q',a) ∈ P) ∧ g q' = false ∧ findReader sC.reads q' = none
  let s1 := (install k P sC).1
  let s2 := (install k (P.filter (fun qa => g qa.1)) sC).1
  have ha : Agree X s1 s2 := agree_hyb k P sC g
  have hi : OwnInv k (fun q' => g q' = true) s2 := ownInv_hyb k P sC g ho
  have hx := claim2 k X (fun q' => g q' = true) H T hn s1 s2 ha hi o q hh (by simp [hg])
  have hbound := cut_bounded X (T.runFrom H s2).journal B (by
    obtain ⟨q',hx',hm⟩ := hx
    exact ⟨q',hx',mem_take_mono q' _ _ _ hb hm⟩)
  have hcut : cut X (T.runFrom H s1).journal = cut X (U.runFrom H s2).journal :=
    (cut_agree X H T s1 s2 ha).trans (congrArg (cut X) hj)
  have hsource : (cut X (U.runFrom H s2).journal).1.length ≤ B ∧
      ∃ q', X q' ∧ q' ∈ (cut X (U.runFrom H s2).journal).1 := by
    change (T.runFrom H s2).journal = (U.runFrom H s2).journal at hj
    rw [← hj]
    exact hbound
  rcases erasure_first_divergence X (removed k s2) H U s2 (eraseCallReads k s2)
      (erase_view k H s2) hsource.2 with hc | hr
  · obtain ⟨j,q',a,hm,hd⟩ := hc
    rw [← hcut] at hm
    obtain ⟨out,hm'⟩ := cut_patch_mem X (T.runFrom H s1).journal j q' a hm
    exact Or.inl ⟨j,q',a,out,hm',hd⟩
  · obtain ⟨q',⟨⟨a,ha'⟩,hg',_⟩,hm⟩ := hr
    exact Or.inr ⟨(q',a),ha',hg',mem_take_mono q' _ _ _ hsource.1 hm⟩

#check @postcall_first_divergence
#print axioms postcall_first_divergence
#check @cut_agree
#check @cut_bounded
#check @cut_patch_mem
#check @erasure_first_divergence
#print axioms cut_agree
#print axioms cut_bounded
#print axioms cut_patch_mem
#print axioms erasure_first_divergence
end AspisRR.BlitzB3fix.W3Trace
