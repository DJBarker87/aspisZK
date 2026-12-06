import AspisRRRealAssemble

/-! Branch B3 (hidden programmed points) by a forward hybrid, generic over an
arbitrary `ProgProvider` (RR-REAL-HIDDEN-RECORD.md).

The event bounded is LARGER than `HiddenPatchFailureC`: a read of ANY origin
answered from a point of call `k`'s patch that `k` never showed
(`hiddenC_sub` drops the extraction clause and the verifier restriction).

The argument, per call ordinal `k`, with every coin except call `k`'s simulator
coins held fixed:
* the hybrid installs only the SHOWN part of call `k`'s patch (`shownB`: the
  reply is delivered, successful, and `exposed` lists the address);
* `claim2`: the true run and the hybrid read the same addresses, with the same
  answers, until the true run's first read of a hidden installed point of `k`
  (install rule with drops: `install_agree`, `agree_hyb`);
* the hybrid's reads after call `k` are a FIXED function of call `k`'s visible
  output (delivered reply, simulator store, oracle state), because the rest of
  the run never uses call `k`'s coins again (`psched_setCoins`);
* the provider premise `PatchFresh` bounds, over call `k`'s own coins, the mass
  that a hidden point of the patch lies in such a fixed function's list.
Summed over the calls: `n * (T * eps)` with `T` the total read count.

No existing file is edited. Not a security result. -/
set_option autoImplicit false
namespace AspisRR.RealHidden
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}

/-! ## 0. Generic facts -/
section Basics

theorem bind_assoc' {R S U : Type} (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (g : S → PTrace Public Request Publication Q A Ctx U) :
    (T.bind f).bind g = T.bind (fun r => (f r).bind g) := by
  induction T with
  | done r => rfl
  | read o q next ih => simp only [PTrace.bind, ih]
  | mark e next ih => simp only [PTrace.bind, ih]
  | program i p next ih => simp only [PTrace.bind, ih]

/-- Number of read entries of a log. -/
def nReads : List (Entry Public Request Publication Q A Ctx) → Nat
  | [] => 0
  | .read _ _ _ :: l => nReads l + 1
  | .event _ :: l => nReads l

/-- Addresses of the read entries of a log, in order. -/
def rAddrs : List (Entry Public Request Publication Q A Ctx) → List Q
  | [] => []
  | .read _ q _ :: l => q :: rAddrs l
  | .event _ :: l => rAddrs l

theorem nReads_append (l1 l2 : List (Entry Public Request Publication Q A Ctx)) :
    nReads (l1 ++ l2) = nReads l1 + nReads l2 := by
  induction l1 with
  | nil => simp [nReads]
  | cons e l ih => cases e <;> simp only [nReads, List.cons_append, ih] <;> omega

theorem mem_take_mono {α : Type} (x : α) : ∀ (l : List α) (m n : Nat), m ≤ n → x ∈ l.take m → x ∈ l.take n
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, h => by simp at h
  | _ :: _, _+1, 0, hmn, _ => by omega
  | y :: l, m+1, n+1, hmn, h => by
    simp only [List.take_succ_cons, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (mem_take_mono x l m n (by omega) h)

/-- Every read has a caller, simulator-side or verifier origin. -/
theorem nReads_eq (l : List (Entry Public Request Publication Q A Ctx)) :
    nReads l = readsFrom l callerOrigin + readsFrom l simSide + readsFrom l verOrigin := by
  induction l with
  | nil => simp [nReads, readsFrom]
  | cons e l ih =>
    cases e with
    | read o q a =>
      rw [readsFrom_cons_read, readsFrom_cons_read, readsFrom_cons_read]
      cases o <;> simp [nReads, callerOrigin, simSide, verOrigin, ih] <;> omega
    | event ev =>
      rw [readsFrom_cons_event, readsFrom_cons_event, readsFrom_cons_event]
      simp only [nReads, ih]

theorem mass_nonneg {T : Type} (law : Law T) (ev : T → Prop) : 0 ≤ law.mass ev := by
  unfold Law.mass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  split
  · exact law.nonnegative z hz
  · exact le_refl 0

theorem mass_zero {T : Type} (law : Law T) (ev : T → Prop) (h : ∀ t, ¬ ev t) : law.mass ev = 0 := by
  unfold Law.mass
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
  exact if_neg (h z.1)

theorem mass_le_of_false {T : Type} (law : Law T) (ev : T → Prop) (B : ℚ) (hB : 0 ≤ B) (h : ∀ t, ¬ ev t) :
    law.mass ev ≤ B := by
  rw [mass_zero law ev h]; exact hB

/-- Union over `n` indices, each of mass at most `B`. -/
theorem mass_exists_lt {T : Type} (law : Law T) (P : Nat → T → Prop) (B : ℚ) (h : ∀ k, law.mass (P k) ≤ B) :
    ∀ n : Nat, law.mass (fun t => ∃ k, k < n ∧ P k t) ≤ n * B
  | 0 => by
    rw [mass_zero law (fun t => ∃ k, k < 0 ∧ P k t) (fun t ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k))]
    simp
  | n+1 => by
    have h1 := mass_mono law (fun t => ∃ k, k < n+1 ∧ P k t) (fun t => (∃ k, k < n ∧ P k t) ∨ P n t)
      (fun t ⟨k, hk, hp⟩ => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact Or.inl ⟨k, hk, hp⟩
        · exact Or.inr (hk ▸ hp))
    have h2 := mass_or_le law (fun t => ∃ k, k < n ∧ P k t) (P n)
    have h3 := mass_exists_lt law P B h n
    have h4 := h n
    push_cast
    linarith

end Basics

/-! ## 1. Programming nodes and owner invariants -/
section Owners
variable [DecidableEq Q]

/-- The trace has no programming node of owner `k`. -/
def NoProg {R : Type} (k : Nat) : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read _ _ next => ∀ a, NoProg k (next a)
  | .mark _ next => NoProg k next
  | .program o _ next => o ≠ k ∧ NoProg k next

theorem noProg_bind {R S : Type} (k : Nat) (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (hf : ∀ r, NoProg k (f r)) :
    NoProg k T → NoProg k (T.bind f) := by
  induction T with
  | done r => intro _; exact hf r
  | read o q next ih =>
    intro h
    simp only [PTrace.bind, NoProg] at h ⊢
    intro a
    exact ih a (h a)
  | mark e next ih =>
    intro h
    simp only [PTrace.bind, NoProg] at h ⊢
    exact ih h
  | program i p next ih =>
    intro h
    simp only [PTrace.bind, NoProg] at h ⊢
    exact ⟨h.1, ih h.2⟩

theorem noProg_embed {R : Type} (k : Nat) (T : Trace Public Request Publication Q A Ctx R) :
    NoProg k (embed T) := by
  induction T with
  | done r => simp [embed, NoProg]
  | read o q next ih =>
    simp only [embed, NoProg]
    exact ih
  | mark e next ih =>
    simp only [embed, NoProg]
    exact ih

/-- Owner-`k` patches of a state sit only at addresses satisfying `good`. -/
def OwnInv (k : Nat) (good : Q → Prop) (s : OracleState Q A) : Prop :=
  ∀ q a, findPatch s.patches q = some (a, k) → good q

theorem install_reads (o : Nat) (p : Patch Q A) : ∀ s : OracleState Q A, (install o p s).1.reads = s.reads := by
  induction p with
  | nil => intro s; rfl
  | cons qa rest ih =>
    intro s
    obtain ⟨q0, a0⟩ := qa
    simp only [install]
    split
    · exact ih _
    · exact ih _

theorem install_owner (o : Nat) (p : Patch Q A) : ∀ (s : OracleState Q A) (q : Q) (a : A) (k' : Nat),
    findPatch (install o p s).1.patches q = some (a, k') →
      (k' = o ∧ ∃ b, (q, b) ∈ p) ∨ findPatch s.patches q = some (a, k') := by
  induction p with
  | nil => intro s q a k' h; exact Or.inr h
  | cons qa rest ih =>
    intro s q a k' h
    obtain ⟨q0, a0⟩ := qa
    simp only [install] at h
    split at h
    · rcases ih _ q a k' h with ⟨h1, b, hb⟩ | h2
      · exact Or.inl ⟨h1, b, List.mem_cons_of_mem _ hb⟩
      · by_cases e : q0 = q
        · subst e
          have h3 : (a0, o) = (a, k') := by simpa [findPatch] using h2
          injection h3 with _ h5
          exact Or.inl ⟨h5.symm, a0, List.mem_cons_self ..⟩
        · have h3 : findPatch s.patches q = some (a, k') := by simpa [findPatch, e] using h2
          exact Or.inr h3
    · rcases ih _ q a k' h with ⟨h1, b, hb⟩ | h2
      · exact Or.inl ⟨h1, b, List.mem_cons_of_mem _ hb⟩
      · exact Or.inr h2

theorem ownInv_install (k o : Nat) (good : Q → Prop) (hne : o ≠ k) (p : Patch Q A) (s : OracleState Q A)
    (h : OwnInv k good s) : OwnInv k good (install o p s).1 := by
  intro q a hq
  rcases install_owner o p s q a k hq with ⟨h1, _⟩ | h2
  · exact absurd h1.symm hne
  · exact h q a h2

theorem install_noRead (o : Nat) (p : Patch Q A) : ∀ (s : OracleState Q A) (o' : Origin) (q : Q) (k : Nat),
    Aux.patchedRead o' q k ∉ (install o p s).2 := by
  induction p with
  | nil => intro s o' q k h; simp [install] at h
  | cons qa rest ih =>
    intro s o' q k h
    obtain ⟨q0, a0⟩ := qa
    simp only [install] at h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact ih _ o' q k h

theorem hitList_owner (ps : List (Q × A × Nat)) (o : Origin) (q0 : Q) (o' : Origin) (q : Q) (k : Nat)
    (h : Aux.patchedRead o' q k ∈ auxOf (hitList (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) ps o q0)) :
    q = q0 ∧ ∃ a, findPatch ps q0 = some (a, k) := by
  cases hp : findPatch ps q0 with
  | none => simp [hitList, hp, auxOf] at h
  | some p =>
    obtain ⟨pa, pk⟩ := p
    simp only [hitList, hp, auxOf, List.mem_singleton, Aux.patchedRead.injEq] at h
    exact ⟨h.2.1, pa, by rw [h.2.2]⟩

/-- A trace with no owner-`k` programming node, run from a state whose owner-`k`
patches are `good`, keeps that invariant and answers owner-`k` reads only at
`good` addresses. -/
theorem run_noProg {R : Type} (k : Nat) (good : Q → Prop) (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    NoProg k T → ∀ s, OwnInv k good s →
      OwnInv k good (T.runFrom H s).final ∧
      ∀ o q, Aux.patchedRead o q k ∈ auxOf (T.runFrom H s).journal → good q := by
  induction T with
  | done r =>
    intro _ s hs
    exact ⟨hs, fun o q h => by simp [PTrace.runFrom, auxOf] at h⟩
  | read o' q' next ih =>
    intro hT s hs
    simp only [NoProg] at hT
    obtain ⟨h1, h2⟩ := ih (effective s.patches H q') (hT _) { s with reads := (q', o') :: s.reads } hs
    simp only [runFrom_read_eq, auxOf, auxOf_append]
    refine ⟨h1, fun o q hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨hq, a, ha⟩ := hitList_owner s.patches o' q' o q k hm
      rw [hq]
      exact hs q' a ha
    · exact h2 o q hm
  | mark e next ih =>
    intro hT s hs
    simp only [NoProg] at hT
    simp only [PTrace.runFrom, auxOf]
    exact ih hT s hs
  | program o p next ih =>
    intro hT s hs
    simp only [NoProg] at hT
    obtain ⟨h1, h2⟩ := ih hT.2 _ (ownInv_install k o good hT.1 p s hs)
    simp only [PTrace.runFrom, auxOf_append, auxOf_map_inr]
    refine ⟨h1, fun o' q hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (install_noRead o p s o' q k)
    · exact h2 o' q hm

end Owners

/-! ## 2. Claim 2: the true run and the hybrid agree up to the first hidden hit -/
section Agree
variable [DecidableEq Q]

/-- True state `s1`, hybrid state `s2`: same reads; same patch lookup off `X`;
the addresses of `X` unread. -/
def Agree (X : Q → Prop) (s1 s2 : OracleState Q A) : Prop :=
  s1.reads = s2.reads ∧ (∀ q, ¬ X q → findPatch s1.patches q = findPatch s2.patches q) ∧
    ∀ q, X q → findReader s1.reads q = none

theorem agree_cons12 (X : Q → Prop) (o : Nat) (q0 : Q) (a0 : A) (s1 s2 : OracleState Q A) (h : Agree X s1 s2) :
    Agree X { s1 with patches := (q0, a0, o) :: s1.patches } { s2 with patches := (q0, a0, o) :: s2.patches } := by
  refine ⟨h.1, fun q hq => ?_, h.2.2⟩
  show findPatch ((q0, a0, o) :: s1.patches) q = findPatch ((q0, a0, o) :: s2.patches) q
  by_cases e : q0 = q
  · subst e; simp [findPatch]
  · simp [findPatch, e, h.2.1 q hq]

theorem agree_cons1 (X : Q → Prop) (o : Nat) (q0 : Q) (a0 : A) (s1 s2 : OracleState Q A) (h : Agree X s1 s2)
    (hx : X q0) : Agree X { s1 with patches := (q0, a0, o) :: s1.patches } s2 := by
  refine ⟨h.1, fun q hq => ?_, h.2.2⟩
  have e : q0 ≠ q := fun e => by subst e; exact hq hx
  show findPatch ((q0, a0, o) :: s1.patches) q = findPatch s2.patches q
  simp [findPatch, e, h.2.1 q hq]

theorem agree_cons2 (X : Q → Prop) (o : Nat) (q0 : Q) (a0 : A) (s1 s2 : OracleState Q A) (h : Agree X s1 s2)
    (hx : X q0) : Agree X s1 { s2 with patches := (q0, a0, o) :: s2.patches } := by
  refine ⟨h.1, fun q hq => ?_, h.2.2⟩
  have e : q0 ≠ q := fun e => by subst e; exact hq hx
  show findPatch s1.patches q = findPatch ((q0, a0, o) :: s2.patches) q
  simp [findPatch, e, h.2.1 q hq]

/-- The install rule preserves agreement, drops included: off `X` both states
classify every point alike; at `X` anything may happen on either side. -/
theorem install_agree (X : Q → Prop) (o : Nat) (p : Patch Q A) :
    ∀ s1 s2 : OracleState Q A, Agree X s1 s2 → Agree X (install o p s1).1 (install o p s2).1 := by
  induction p with
  | nil => intro s1 s2 h; exact h
  | cons qa rest ih =>
    intro s1 s2 h
    obtain ⟨q0, a0⟩ := qa
    have hc : ¬ X q0 → classify s1 q0 = classify s2 q0 := fun hq => by
      unfold classify; rw [h.1, h.2.1 q0 hq]
    have c11 := agree_cons12 X o q0 a0 s1 s2 h
    have c10 := agree_cons1 X o q0 a0 s1 s2 h
    have c01 := agree_cons2 X o q0 a0 s1 s2 h
    cases h1 : classify s1 q0 <;> cases h2 : classify s2 q0 <;> simp only [install, h1, h2] <;> apply ih
    all_goals first
      | exact h
      | exact c11
      | exact c10 (by by_contra hq; have := hc hq; rw [h1, h2] at this; cases this)
      | exact c01 (by by_contra hq; have := hc hq; rw [h1, h2] at this; cases this)

/-- CLAIM 2. Let the true run start from `s1` and the hybrid from `s2`, agreeing
off `X`, with the hybrid's owner-`k` patches all shown and no owner-`k`
programming node ahead. If the true run answers a read from an owner-`k`
patch at an address that is not shown, then the hybrid reads an address of
`X` among its first (true read count) reads. -/
theorem claim2 {R : Type} (k : Nat) (X shown : Q → Prop) (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    NoProg k T → ∀ s1 s2, Agree X s1 s2 → OwnInv k shown s2 →
      ∀ o q, Aux.patchedRead o q k ∈ auxOf (T.runFrom H s1).journal → ¬ shown q →
        ∃ q', X q' ∧ q' ∈ (rAddrs (entries (T.runFrom H s2).journal)).take
          (nReads (entries (T.runFrom H s1).journal)) := by
  induction T with
  | done r =>
    intro _ s1 s2 _ _ o q h
    simp [PTrace.runFrom, auxOf] at h
  | read o' q0 next ih =>
    intro hT s1 s2 hA hI o q hm hns
    simp only [NoProg] at hT
    simp only [runFrom_read_eq, auxOf, auxOf_append, entries_inl, entries_append, entries_hitList,
      List.nil_append, rAddrs, nReads, List.take_succ_cons] at hm ⊢
    by_cases hx : X q0
    · exact ⟨q0, hx, List.mem_cons_self ..⟩
    · have hpe : findPatch s1.patches q0 = findPatch s2.patches q0 := hA.2.1 q0 hx
      have hae : effective s1.patches H q0 = effective s2.patches H q0 := by unfold effective; rw [hpe]
      have hA' : Agree X { s1 with reads := (q0, o') :: s1.reads } { s2 with reads := (q0, o') :: s2.reads } := by
        refine ⟨by show (q0, o') :: s1.reads = (q0, o') :: s2.reads; rw [hA.1], hA.2.1, fun q hq => ?_⟩
        have hne : q0 ≠ q := fun e => by subst e; exact hx hq
        show findReader ((q0, o') :: s1.reads) q = none
        simpa [findReader, hne] using hA.2.2 q hq
      have hI' : OwnInv k shown { s2 with reads := (q0, o') :: s2.reads } := hI
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨hq, a, ha⟩ := hitList_owner s1.patches o' q0 o q k hm
        rw [hq] at hns
        exact absurd (hI q0 a (by rw [← hpe]; exact ha)) hns
      · rw [hae] at hm
        obtain ⟨q', hx', hq'⟩ := ih (effective s2.patches H q0) (hT _) _ _ hA' hI' o q hm hns
        refine ⟨q', hx', ?_⟩
        rw [hae]
        exact List.mem_cons_of_mem _ hq'
  | mark e next ih =>
    intro hT s1 s2 hA hI o q hm hns
    simp only [NoProg] at hT
    simp only [PTrace.runFrom, auxOf, entries_inl, rAddrs, nReads] at hm ⊢
    exact ih hT s1 s2 hA hI o q hm hns
  | program ow p next ih =>
    intro hT s1 s2 hA hI o q hm hns
    simp only [NoProg] at hT
    simp only [PTrace.runFrom, auxOf_append, auxOf_map_inr, entries_append, entries_map_inr,
      List.nil_append] at hm ⊢
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (install_noRead ow p s1 o q k)
    · exact ih hT.2 _ _ (install_agree X ow p s1 s2 hA) (ownInv_install k ow shown hT.1 p s2 hI) o q hm hns

/-- `find?` ignores a filter that keeps every element the predicate selects. -/
theorem find?_filter_eq {α : Type} (p f : α → Bool) :
    ∀ l : List α, (∀ e ∈ l, p e = true → f e = true) → (l.filter f).find? p = l.find? p
  | [], _ => rfl
  | e :: l, h => by
    have ih := find?_filter_eq p f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hp : p e = true
    · have hf := h e (List.mem_cons_self ..) hp
      simp [List.filter_cons, hf, List.find?_cons, hp]
    · have hp' : p e = false := by simpa using hp
      cases hf : f e <;> simp [List.filter_cons, hf, List.find?_cons, hp', ih]

/-- At an address unread and unpatched before, `install` leaves the FIRST
entry of the patch at that address (all later ones are dropped). -/
theorem install_first (o : Nat) (p : Patch Q A) : ∀ (s : OracleState Q A) (q : Q),
    findReader s.reads q = none → findPatch s.patches q = none →
      findPatch (install o p s).1.patches q = (p.find? fun e => decide (e.1 = q)).map fun e => (e.2, o) := by
  induction p with
  | nil => intro s q _ hp; simpa [install] using hp
  | cons qa rest ih =>
    intro s q hr hp
    obtain ⟨q0, a0⟩ := qa
    by_cases e : q0 = q
    · subst e
      have hc : classify s q0 = .installed := by unfold classify; rw [hr, hp]
      simp only [install, hc]
      have hb : Blocked { s with patches := (q0, a0, o) :: s.patches } q0 := Or.inr (by simp [findPatch])
      rw [(install_frozen o rest _ q0 hb).1]
      simp [findPatch]
    · have hfind : ((q0, a0) :: rest).find? (fun e => decide (e.1 = q)) = rest.find? (fun e => decide (e.1 = q)) := by
        simp [List.find?_cons, e]
      rw [hfind]
      cases hc : classify s q0 <;> simp only [install, hc]
      · exact ih { s with patches := (q0, a0, o) :: s.patches } q hr (by
          show findPatch ((q0, a0, o) :: s.patches) q = none
          simp [findPatch, e, hp])
      · exact ih s q hr hp
      · exact ih s q hr hp

/-- The hybrid agrees with the true run off the hidden, unread points of the patch. -/
theorem agree_hyb (k : Nat) (P : Patch Q A) (sC : OracleState Q A) (g : Q → Bool) :
    Agree (fun q => (∃ a, (q, a) ∈ P) ∧ g q = false ∧ findReader sC.reads q = none)
      (install k P sC).1 (install k (P.filter fun qb => g qb.1) sC).1 := by
  refine ⟨by rw [install_reads, install_reads], fun q hq => ?_, fun q hq => ?_⟩
  · by_cases hb : Blocked sC q
    · rw [(install_frozen k P sC q hb).1, (install_frozen k _ sC q hb).1]
    · have hr : findReader sC.reads q = none := by
        by_contra hne; exact hb (Or.inl hne)
      have hp : findPatch sC.patches q = none := by
        by_contra hne; exact hb (Or.inr hne)
      have hfil : ∀ e ∈ P, decide (e.1 = q) = true → (fun qb : Q × A => g qb.1) e = true := by
        intro e he hpe
        have he1 : e.1 = q := by simpa using hpe
        show g e.1 = true
        rw [he1]
        by_contra hfe
        have hfe' : g q = false := by simpa using hfe
        exact hq ⟨⟨e.2, by rw [← he1]; exact he⟩, hfe', hr⟩
      rw [install_first k P sC q hr hp, install_first k _ sC q hr hp, find?_filter_eq _ _ P hfil]
  · rw [install_reads]; exact hq.2.2

/-- The hybrid's owner-`k` patches are all shown. -/
theorem ownInv_hyb (k : Nat) (P : Patch Q A) (sC : OracleState Q A) (g : Q → Bool)
    (h : OwnInv k (fun _ => False) sC) :
    OwnInv k (fun q => g q = true) (install k (P.filter fun qb => g qb.1) sC).1 := by
  intro q a hq
  rcases install_owner k _ sC q a k hq with ⟨_, b, hb⟩ | h2
  · exact (List.mem_filter.mp hb).2
  · exact False.elim (h q a h2)

end Agree

/-! ## 3. The call's pieces, the premise, the hybrid -/
section Call
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- Call `i` before its programming step: sampler and code phases with their marks. -/
def preTrace (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed) :
    PTrace Public Request Publication Q A Ctx ((Reply Publication × Patch Q A) × SimStore) :=
  .mark (.samplerStarts i) ((plift (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).bind fun z =>
    .mark (.codeStarts i) (plift (.simulator i .code) (RP.simulateP.code i c r x z.1 z.2 cc)))

theorem simPhaseCall_eq (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed) :
    simPhaseCall RP i c r x ss sc cc =
      (preTrace RP i c r x ss sc cc).bind fun w => .program i w.1.2 (.done (w.1.1, w.2)) := by
  simp only [simPhaseCall, preTrace, PTrace.bind, bind_assoc']

theorem noProg_pre (k i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed) :
    NoProg k (preTrace RP i c r x ss sc cc) := by
  simp only [preTrace, NoProg]
  exact noProg_bind k _ _ (fun z => by simp only [NoProg]; exact noProg_embed k _) (noProg_embed k _)

theorem noProg_simPhase (k i : Nat) (hik : i ≠ k) (c : Ctx) (r : Request) (x : Public) (ss : SimStore)
    (sc cc : Seed) : NoProg k (simPhaseCall RP i c r x ss sc cc) := by
  rw [simPhaseCall_eq]
  exact noProg_bind k _ _ (fun w => by simp only [NoProg, and_true]; exact hik) (noProg_pre RP k i c r x ss sc cc)

theorem noProg_pchecked (k i : Nat) (hik : i ≠ k) (d : Draw Secrets Q A Seed) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) : NoProg k (pcheckedCall RP .simulated d i c r st ss) := by
  simp only [pcheckedCall]
  split
  · simp only [NoProg]
    exact noProg_bind k _ _ (fun z => by simp [NoProg]) (noProg_simPhase RP k i hik _ _ _ _ _ _)
  · simp [NoProg]

theorem noProg_psched (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed)
    (k : Nat) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, k < i → NoProg k (pscheduled RP E (fun _ => .simulated) d C c st ss i j o) := by
  induction C with
  | stop b => intro c st ss i j o _; simp [pscheduled, NoProg]
  | ask q next ih =>
    intro c st ss i j o h
    simp only [pscheduled, NoProg]
    intro a
    exact ih a _ _ _ _ _ _ h
  | call r deliver next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    exact noProg_bind k _ _ (fun z => by simp only [NoProg]; exact ih _ _ _ _ _ _ _ (by omega))
      (noProg_pchecked RP k i (by omega) d c r st ss)
  | prove x w next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    exact noProg_bind k _ _ (fun z => by simp only [NoProg]; exact ih _ _ _ _ _ _ _ h) (noProg_embed k _)
  | submit code next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    exact noProg_bind k _ _ (fun z => noProg_bind k _ _ (fun v => by simp only [NoProg]; exact ih _ _ _ _ _ _ _ h)
      (noProg_embed k _)) (noProg_embed k _)
  | advance proposed next ih =>
    intro c st ss i j o h
    simp only [pscheduled, NoProg]
    exact ih _ _ _ _ _ _ h

/-- Point `q` of a call is SHOWN: the reply is delivered, successful, and its
publication's `exposed` list contains `q` (the same notion as `ShownBy`). -/
def shownB (deliver : Bool) (reply : Reply Publication) (q : Q) : Bool :=
  deliver && (match reply with
    | some pub => decide (q ∈ RP.exposed pub)
    | none => false)

theorem shownB_shownBy (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (k : Nat) (deliver : Bool)
    (reply : Reply Publication) (q : Q) (hJ : Entry.event (.replyReturned k reply deliver) ∈ entries J)
    (h : shownB RP deliver reply q = true) : ShownBy RP J k q := by
  unfold shownB at h
  cases deliver with
  | false => simp at h
  | true =>
    cases reply with
    | none => simp at h
    | some pub => exact ⟨pub, hJ, by simpa using h⟩

/-- The run of the rest of the execution can depend on call `i` only through its
visible output: the reply if delivered, the simulator store after the call, and
the oracle state (reads so far; installed patches). -/
abbrev Vis (Publication SimStore Q A : Type) := Option (Reply Publication) × SimStore × OracleState Q A

/-- The event of the premise, for one coin value `σ` of call `i`: some point of
the call's patch is NOT shown and its address is in `R` of the call's visible
output in the hybrid (only the shown part of the patch installed). -/
def hidHit (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (H : Q → A) (s : OracleState Q A)
    (deliver : Bool) (R : Vis Publication SimStore Q A → List Q) (σ : Seed × Seed) : Prop :=
  let w := (preTrace RP i c r x ss σ.1 σ.2).runFrom H s
  ∃ qa ∈ w.result.1.2, shownB RP deliver w.result.1.1 qa.1 = false ∧
    qa.1 ∈ R (if deliver then some w.result.1.1 else none, w.result.2,
      (install i (w.result.1.2.filter fun qb => shownB RP deliver w.result.1.1 qb.1) w.final).1)

/-- THE PREMISE ON THE PROVIDER (owner: privacy lane). For every call ordinal `i`,
every start of the call (context, request, statement, simulator store, oracle,
oracle state, delivery flag) and every FIXED function `R` from the call's
visible output to address lists of length at most `m`: over the call's own
simulator coins (`slaw i`), the mass that the call's patch has a point that is
not shown and whose address lies in `R` of the visible output is at most
`m * eps`. With `R` constant this is the fixed-list form. -/
noncomputable def PatchFresh (slaw : Nat → Law (Seed × Seed)) (eps : ℚ) : Prop :=
  ∀ (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (H : Q → A) (s : OracleState Q A)
    (deliver : Bool) (m : Nat) (R : Vis Publication SimStore Q A → List Q),
    (∀ v, (R v).length ≤ m) →
    (slaw i).mass (hidHit RP i c r x ss H s deliver R) ≤ m * eps

/-- `PatchFresh` holds with `eps = 1` for every provider (so it is satisfiable;
it is a constraint only for small `eps`). -/
theorem patchFresh_one (slaw : Nat → Law (Seed × Seed)) : PatchFresh RP slaw 1 := by
  intro i c r x ss H s deliver m R hR
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    apply mass_le_of_false _ _ _ (by simp)
    intro σ h
    simp only [hidHit] at h
    obtain ⟨qa, _, _, hq⟩ := h
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hR _))] at hq
    simp at hq
  · have h1 := mass_le_one (slaw i) (hidHit RP i c r x ss H s deliver R)
    have h2 : (1 : ℚ) ≤ m := by exact_mod_cast hm
    linarith

/-- Call `k`'s simulator coins replaced by `σ`; everything else unchanged. -/
def setCoins (d : Draw Secrets Q A Seed) (k : Nat) (σ : Seed × Seed) : Draw Secrets Q A Seed :=
  { d with simSamplerCoins := fun m => if m = k then σ.1 else d.simSamplerCoins m,
           simCodeCoins := fun m => if m = k then σ.2 else d.simCodeCoins m }

/-- THE PREMISE ON THE LAW (owner: wallet-law owner): call `k`'s simulator coins
are independent of everything else in the draw, with law `slaw k`. -/
noncomputable def CoinResample (law : Law (Draw Secrets Q A Seed)) (slaw : Nat → Law (Seed × Seed)) : Prop :=
  ∀ (k : Nat) (ev : Draw Secrets Q A Seed → Prop),
    law.mass ev = (law.weights.map fun z => z.2 * (slaw k).mass (fun σ => ev (setCoins z.1 k σ))).sum

theorem pchecked_setCoins (d : Draw Secrets Q A Seed) (k i : Nat) (σ : Seed × Seed) (hik : i ≠ k) (c : Ctx)
    (r : Request) (st : Store) (ss : SimStore) :
    pcheckedCall RP .simulated (setCoins d k σ) i c r st ss = pcheckedCall RP .simulated d i c r st ss := by
  simp only [pcheckedCall, setCoins, if_neg hik]

/-- The rest of the execution after call `k` never uses call `k`'s coins. -/
theorem psched_setCoins (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed)
    (k : Nat) (σ : Seed × Seed) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, k < i →
      pscheduled RP E (fun _ => .simulated) (setCoins d k σ) C c st ss i j o =
        pscheduled RP E (fun _ => .simulated) d C c st ss i j o := by
  induction C with
  | stop b => intro c st ss i j o _; rfl
  | ask q next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    congr 1
    funext a
    exact ih a _ _ _ _ _ _ h
  | call r deliver next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    rw [pchecked_setCoins RP d k i σ (by omega)]
    congr 1
    funext z
    rw [ih (if deliver then some z.1 else none) c z.2.1 z.2.2 (i+1) j o (by omega)]
  | prove x w next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    have e : (setCoins d k σ).ownCoins = d.ownCoins := rfl
    rw [e]
    congr 1
    funext z
    rw [ih z.1 c z.2.1 z.2.2 i j (o+1) h]
  | submit code next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    congr 1
    funext z
    congr 1
    funext v
    rw [ih v.1 c v.2.1 v.2.2 i (j+1) o h]
  | advance proposed next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    rw [ih (E.contextStep c proposed) st ss i j o h]

end Call

/-! ## 4. Per call: the hybrid bound -/
section PerCall
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- A read of ANY origin answered from a point of call `k`'s patch that `k`
never showed, in a run with at most `T` reads. -/
def HitK (k T : Nat) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  (∃ o q, Aux.patchedRead o q k ∈ auxOf J ∧ ¬ ShownBy RP J k q) ∧ nReads (entries J) ≤ T

theorem hitK_append (k T : Nat) (J1 J2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (h1 : ∀ o q, Aux.patchedRead o q k ∈ auxOf J1 → False) :
    HitK RP k T (J1 ++ J2) → HitK RP k T J2 := by
  rintro ⟨⟨o, q, hm, hs⟩, hn⟩
  rw [auxOf_append] at hm
  refine ⟨⟨o, q, ?_, ?_⟩, ?_⟩
  · rcases List.mem_append.mp hm with h | h
    · exact (h1 o q h).elim
    · exact h
  · rintro ⟨pub, hp, hq⟩
    exact hs ⟨pub, by rw [entries_append]; exact List.mem_append_right _ hp, hq⟩
  · rw [entries_append, nReads_append] at hn
    omega

theorem hitK_cons (k T : Nat) (e : Entry Public Request Publication Q A Ctx)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    HitK RP k T (.inl e :: J) → HitK RP k T J :=
  hitK_append RP k T [.inl e] J (fun o q h => by simp [auxOf] at h)

/-- One prefix step: a σ-free piece `A` with no owner-`k` node, then `G`. -/
theorem hitK_bind {R : Type} (k T : Nat) (H : Q → A) (A0 : PTrace Public Request Publication Q A Ctx R)
    (G : R → PTrace Public Request Publication Q A Ctx (Bool × Store × SimStore)) (s : OracleState Q A)
    (hA : NoProg k A0) (hs : OwnInv k (fun _ => False) s)
    (h : HitK RP k T ((A0.bind G).runFrom H s).journal) :
    HitK RP k T ((G (A0.runFrom H s).result).runFrom H (A0.runFrom H s).final).journal := by
  rw [runFrom_bind] at h
  exact hitK_append RP k T _ _ (fun o q hm => (run_noProg k (fun _ => False) H A0 hA s hs).2 o q hm) h

theorem mark_journal {R : Type} (H : Q → A) (e : Event Public Request Publication Ctx)
    (X : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    ((PTrace.mark e X).runFrom H s).journal = .inl (.event e) :: (X.runFrom H s).journal := rfl

/-- The call-`k` node with the call allowed, as a trace: marks, the call's
pre-programming part, its programming step, the reply mark, and the rest of the
execution with the ORIGINAL draw (the rest never uses call `k`'s coins). -/
theorem call_trace (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed)
    (k : Nat) (σ : Seed × Seed) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (j o : Nat)
    (hal : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true) :
    pscheduled RP E (fun _ => .simulated) (setCoins d k σ) (.call r deliver next) c st ss k j o =
      .mark (.request k r (RP.base.publicOf d.family c r))
        (.mark (.checked k (RP.base.publicOf d.family c r) true)
          ((preTrace RP k c r (RP.base.publicOf d.family c r) ss σ.1 σ.2).bind fun w =>
            .program k w.1.2 (.mark (.replyReturned k w.1.1 deliver)
              (pscheduled RP E (fun _ => .simulated) d (next (if deliver then some w.1.1 else none))
                c st w.2 (k+1) j o)))) := by
  have hc : ∀ C' c' st' ss' j' o',
      pscheduled RP E (fun _ => .simulated) (setCoins d k σ) C' c' st' ss' (k+1) j' o' =
        pscheduled RP E (fun _ => .simulated) d C' c' st' ss' (k+1) j' o' :=
    fun C' c' st' ss' j' o' => psched_setCoins RP E d k σ C' c' st' ss' (k+1) j' o' (Nat.lt_succ_self k)
  have e1 : (setCoins d k σ).family = d.family := rfl
  have e2 : (setCoins d k σ).simSamplerCoins k = σ.1 := by simp [setCoins]
  have e3 : (setCoins d k σ).simCodeCoins k = σ.2 := by simp [setCoins]
  simp only [pscheduled, pcheckedCall, if_pos hal, e1, e2, e3, simPhaseCall_eq, PTrace.bind, bind_assoc', hc]

/-- THE CORE: call `k` itself. -/
theorem core_le (E : Environment Public Witness Publication Q A Ctx Seed) (slaw : Nat → Law (Seed × Seed))
    (eps : ℚ) (hPF : PatchFresh RP slaw eps) (d : Draw Secrets Q A Seed) (H : Q → A) (k T : Nat)
    (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (j o : Nat) (s : OracleState Q A)
    (hs : OwnInv k (fun _ => False) s) :
    (slaw k).mass (fun σ => HitK RP k T
      ((pscheduled RP E (fun _ => .simulated) (setCoins d k σ) (.call r deliver next) c st ss k j o).runFrom H s).journal)
      ≤ T * eps := by
  have h0 : 0 ≤ (T : ℚ) * eps := by
    have := hPF k c r (RP.base.publicOf d.family c r) ss H s deliver T (fun _ => []) (fun _ => Nat.zero_le _)
    exact le_trans (mass_nonneg _ _) this
  cases hal : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) with
  | false =>
    have hF : ¬ (@decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true) := by
      rw [hal]; exact Bool.false_ne_true
    apply mass_le_of_false _ _ _ h0
    intro σ h
    have hN : NoProg k (pscheduled RP E (fun _ => .simulated) (setCoins d k σ) (.call r deliver next) c st ss k j o) := by
      simp only [pscheduled, pcheckedCall, if_neg hF, PTrace.bind, NoProg]
      exact noProg_psched RP E _ k _ _ _ _ _ _ _ (Nat.lt_succ_self k)
    obtain ⟨⟨o', q, hm, _⟩, _⟩ := h
    exact (run_noProg k (fun _ => False) H _ hN s hs).2 o' q hm
  | true =>
    let x := RP.base.publicOf d.family c r
    let R : Vis Publication SimStore Q A → List Q := fun v =>
      (rAddrs (entries ((pscheduled RP E (fun _ => .simulated) d (next v.1) c st v.2.1 (k+1) j o).runFrom
        H v.2.2).journal)).take T
    refine le_trans (mass_mono _ _ (hidHit RP k c r x ss H s deliver R) (fun σ h => ?_))
      (hPF k c r x ss H s deliver T R (fun v => List.length_take_le _ _))
    rw [call_trace RP E d k σ r deliver next c st ss j o hal] at h
    rw [mark_journal, mark_journal, runFrom_bind] at h
    -- the pieces of call `k`
    let w := (preTrace RP k c r x ss σ.1 σ.2).runFrom H s
    let P := w.result.1.2
    let reply := w.result.1.1
    let sC := w.final
    let f : Q × A → Bool := fun qb => shownB RP deliver reply qb.1
    let s1 := (install k P sC).1
    let s2 := (install k (P.filter f) sC).1
    let Tc := pscheduled RP E (fun _ => .simulated) d (next (if deliver then some reply else none)) c st w.result.2
      (k+1) j o
    have hJ : ((PTrace.program k P (PTrace.mark (.replyReturned k reply deliver) Tc)).runFrom H sC).journal =
        (install k P sC).2.map Sum.inr ++ (.inl (.event (.replyReturned k reply deliver)) :: (Tc.runFrom H s1).journal) := rfl
    change HitK RP k T (.inl _ :: .inl _ :: (w.journal ++
      ((PTrace.program k P (PTrace.mark (.replyReturned k reply deliver) Tc)).runFrom H sC).journal)) at h
    rw [hJ] at h
    obtain ⟨⟨o', q, hm, hns⟩, hn⟩ := h
    have hsC := run_noProg k (fun _ => False) H _ (noProg_pre RP k k c r x ss σ.1 σ.2) s hs
    -- the hit is in the rest of the execution
    have hm' : Aux.patchedRead o' q k ∈ auxOf (Tc.runFrom H s1).journal := by
      simp only [auxOf, auxOf_append, auxOf_map_inr] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact False.elim (hsC.2 o' q hm)
      rcases List.mem_append.mp hm with hm | hm
      · exact absurd hm (install_noRead k P sC o' q k)
      · exact hm
    -- the point is not shown
    have hrep : Entry.event (.replyReturned k reply deliver) ∈ entries (.inl (.event (.request k r x)) ::
        .inl (.event (.checked k x true)) :: (w.journal ++ ((install k P sC).2.map Sum.inr ++
          (.inl (.event (.replyReturned k reply deliver)) :: (Tc.runFrom H s1).journal))) :
          List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) := by
      simp [entries_append]
    have hnsB : ¬ (shownB RP deliver reply q = true) := fun hb =>
      hns (shownB_shownBy RP _ k deliver reply q hrep hb)
    -- the read count of the rest is at most T
    have hn' : nReads (entries (Tc.runFrom H s1).journal) ≤ T := by
      simp only [entries_inl, entries_append, entries_map_inr, List.nil_append, nReads, nReads_append] at hn
      omega
    -- Claim 2 applied to the rest of the execution
    have hAg := agree_hyb k P sC (shownB RP deliver reply)
    have hI := ownInv_hyb k P sC (shownB RP deliver reply) hsC.1
    have hT : NoProg k Tc := noProg_psched RP E d k _ _ _ _ _ _ _ (Nat.lt_succ_self k)
    obtain ⟨q', ⟨⟨a, ha⟩, hfa, _⟩, hq'⟩ := claim2 k
      (fun q' => (∃ a, (q', a) ∈ P) ∧ shownB RP deliver reply q' = false ∧ findReader sC.reads q' = none)
      (fun q' => shownB RP deliver reply q' = true) H Tc hT _ _ hAg hI o' q hm' hnsB
    simp only [hidHit]
    exact ⟨(q', a), ha, hfa, mem_take_mono q' _ _ _ hn' hq'⟩

/-- Per call `k`: every start before call `k`. -/
theorem hit_le (E : Environment Public Witness Publication Q A Ctx Seed) (slaw : Nat → Law (Seed × Seed))
    (eps : ℚ) (heps : 0 ≤ eps) (hPF : PatchFresh RP slaw eps) (d : Draw Secrets Q A Seed) (H : Q → A) (k T : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o s, i ≤ k → OwnInv k (fun _ => False) s →
      (slaw k).mass (fun σ => HitK RP k T
        ((pscheduled RP E (fun _ => .simulated) (setCoins d k σ) C c st ss i j o).runFrom H s).journal)
        ≤ T * eps := by
  have h0 : 0 ≤ (T : ℚ) * eps := mul_nonneg (Nat.cast_nonneg T) heps
  induction C with
  | stop b =>
    intro c st ss i j o s _ _
    apply mass_le_of_false _ _ _ h0
    intro σ h
    obtain ⟨⟨o', q, hm, _⟩, _⟩ := h
    simp [pscheduled, PTrace.runFrom, auxOf] at hm
  | ask q next ih =>
    intro c st ss i j o s hik hs
    have hs' : OwnInv k (fun _ => False) { s with reads := (q, .requester) :: s.reads } := hs
    refine le_trans (mass_mono _ _ _ (fun σ h => ?_))
      (ih (effective s.patches H q) c (RP.base.observeRead q (effective s.patches H q) st)
        (RP.base.simObserveRead q (effective s.patches H q) ss) i j o _ hik hs')
    simp only [pscheduled, runFrom_read_eq] at h
    have h2 := hitK_cons RP k T _ _ h
    exact hitK_append RP k T _ _ (fun o' q' hm => by
      obtain ⟨_, a, ha⟩ := hitList_owner s.patches .requester q o' q' k hm
      exact hs q a ha) h2
  | call r deliver next ih =>
    intro c st ss i j o s hik hs
    rcases Nat.lt_or_ge i k with hlt | hge
    · let a := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
      have hsa : OwnInv k (fun _ => False) a.final :=
        (run_noProg k (fun _ => False) H _ (noProg_pchecked RP k i (by omega) d c r st ss) s hs).1
      refine le_trans (mass_mono _ _ _ (fun σ h => ?_))
        (ih (if deliver then some a.result.1 else none) c a.result.2.1 a.result.2.2 (i+1) j o a.final
          (by omega) hsa)
      simp only [pscheduled] at h
      rw [pchecked_setCoins RP d k i σ (by omega)] at h
      have h2 := hitK_bind RP k T H _ _ s (noProg_pchecked RP k i (by omega) d c r st ss) hs h
      simp only [mark_journal] at h2
      exact hitK_cons RP k T _ _ h2
    · have e : i = k := by omega
      rw [e]
      exact core_le RP E slaw eps hPF d H k T r deliver next c st ss j o s hs
  | prove x w next ih =>
    intro c st ss i j o s hik hs
    let A0 : PTrace Public Request Publication Q A Ctx (Reply Publication × Store × SimStore) :=
      embed (external RP.base (.ownProver o) (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (d.ownCoins o) else .done none) st ss)
    let a := A0.runFrom H s
    have hsa : OwnInv k (fun _ => False) a.final := (run_noProg k (fun _ => False) H _ (noProg_embed k _) s hs).1
    refine le_trans (mass_mono _ _ _ (fun σ h => ?_))
      (ih a.result.1 c a.result.2.1 a.result.2.2 i j (o+1) a.final hik hsa)
    simp only [pscheduled] at h
    have h2 := hitK_bind RP k T H A0 _ s (noProg_embed k _) hs h
    simp only [mark_journal] at h2
    exact hitK_cons RP k T _ _ h2
  | submit code next ih =>
    intro c st ss i j o s hik hs
    let A0 : PTrace Public Request Publication Q A Ctx (Publication × Store × SimStore) :=
      embed (external RP.base .requester code st ss)
    let a := A0.runFrom H s
    let B0 : PTrace Public Request Publication Q A Ctx (Bool × Store × SimStore) :=
      embed (external RP.base (.verifier j) (E.verify a.result.1) a.result.2.1 a.result.2.2)
    let b := B0.runFrom H a.final
    have hsa : OwnInv k (fun _ => False) a.final := (run_noProg k (fun _ => False) H _ (noProg_embed k _) s hs).1
    have hsb : OwnInv k (fun _ => False) b.final :=
      (run_noProg k (fun _ => False) H _ (noProg_embed k _) a.final hsa).1
    refine le_trans (mass_mono _ _ _ (fun σ h => ?_))
      (ih b.result.1 c b.result.2.1 b.result.2.2 i (j+1) o b.final hik hsb)
    simp only [pscheduled] at h
    have h2 := hitK_bind RP k T H A0 _ s (noProg_embed k _) hs h
    have h3 := hitK_bind RP k T H B0 _ a.final (noProg_embed k _) hsa h2
    simp only [mark_journal] at h3
    exact hitK_cons RP k T _ _ h3
  | advance proposed next ih =>
    intro c st ss i j o s hik hs
    refine le_trans (mass_mono _ _ _ (fun σ h => ?_)) (ih (E.contextStep c proposed) st ss i j o s hik hs)
    simp only [pscheduled, mark_journal] at h
    exact hitK_cons RP k T _ _ h

end PerCall

/-! ## 5. Patch owners are call ordinals below the number of requests -/
section OwnersBelow
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- Every programming node of the trace has owner below `m`. -/
def OwnersLt {R : Type} (m : Nat) : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read _ _ next => ∀ a, OwnersLt m (next a)
  | .mark _ next => OwnersLt m next
  | .program o _ next => o < m ∧ OwnersLt m next

theorem ownersLt_bind {R S : Type} (m : Nat) (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (hf : ∀ r, OwnersLt m (f r)) :
    OwnersLt m T → OwnersLt m (T.bind f) := by
  induction T with
  | done r => intro _; exact hf r
  | read o q next ih =>
    intro h
    simp only [PTrace.bind, OwnersLt] at h ⊢
    intro a
    exact ih a (h a)
  | mark e next ih =>
    intro h
    simp only [PTrace.bind, OwnersLt] at h ⊢
    exact ih h
  | program i p next ih =>
    intro h
    simp only [PTrace.bind, OwnersLt] at h ⊢
    exact ⟨h.1, ih h.2⟩

theorem ownersLt_embed {R : Type} (m : Nat) (T : Trace Public Request Publication Q A Ctx R) :
    OwnersLt m (embed T) := by
  induction T with
  | done r => simp [embed, OwnersLt]
  | read o q next ih =>
    simp only [embed, OwnersLt]
    exact ih
  | mark e next ih =>
    simp only [embed, OwnersLt]
    exact ih

theorem ownersLt_pchecked (m i : Nat) (hi : i < m) (d : Draw Secrets Q A Seed) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) : OwnersLt m (pcheckedCall RP .simulated d i c r st ss) := by
  simp only [pcheckedCall]
  split
  · simp only [OwnersLt]
    refine ownersLt_bind m _ _ (fun z => by simp [OwnersLt]) ?_
    rw [simPhaseCall_eq]
    refine ownersLt_bind m _ _ (fun w => by simp only [OwnersLt, and_true]; exact hi) ?_
    simp only [preTrace, OwnersLt]
    exact ownersLt_bind m _ _ (fun z => by simp only [OwnersLt]; exact ownersLt_embed m _) (ownersLt_embed m _)
  · simp [OwnersLt]

/-- All installed patches of the state have owner below `m`. -/
def OB (m : Nat) (s : OracleState Q A) : Prop :=
  ∀ q a k, findPatch s.patches q = some (a, k) → k < m

theorem ob_install (m o : Nat) (ho : o < m) (p : Patch Q A) (s : OracleState Q A) (h : OB m s) :
    OB m (install o p s).1 := by
  intro q a k hq
  rcases install_owner o p s q a k hq with ⟨h1, _⟩ | h2
  · rw [h1]; exact ho
  · exact h q a k h2

theorem run_ownersLt {R : Type} (m : Nat) (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    OwnersLt m T → ∀ s, OB m s →
      OB m (T.runFrom H s).final ∧
      ∀ o q k, Aux.patchedRead o q k ∈ auxOf (T.runFrom H s).journal → k < m := by
  induction T with
  | done r =>
    intro _ s hs
    exact ⟨hs, fun o q k h => by simp [PTrace.runFrom, auxOf] at h⟩
  | read o' q' next ih =>
    intro hT s hs
    simp only [OwnersLt] at hT
    obtain ⟨h1, h2⟩ := ih (effective s.patches H q') (hT _) { s with reads := (q', o') :: s.reads } hs
    simp only [runFrom_read_eq, auxOf, auxOf_append]
    refine ⟨h1, fun o q k hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨_, a, ha⟩ := hitList_owner s.patches o' q' o q k hm
      exact hs q' a k ha
    · exact h2 o q k hm
  | mark e next ih =>
    intro hT s hs
    simp only [OwnersLt] at hT
    simp only [PTrace.runFrom, auxOf]
    exact ih hT s hs
  | program ow p next ih =>
    intro hT s hs
    simp only [OwnersLt] at hT
    obtain ⟨h1, h2⟩ := ih hT.2 _ (ob_install m ow hT.1 p s hs)
    simp only [PTrace.runFrom, auxOf_append, auxOf_map_inr]
    refine ⟨h1, fun o' q k hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (install_noRead ow p s o' q k)
    · exact h2 o' q k hm

theorem pchecked_rc (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore)
    (H : Q → A) (s : OracleState Q A) :
    1 ≤ requestCount (entries ((pcheckedCall RP .simulated d i c r st ss).runFrom H s).journal) := by
  simp only [pcheckedCall, mark_journal, entries_inl, requestCount_event] <;> omega

/-- The owner of every patched read is a call ordinal below the start ordinal
plus the number of request events of the run. -/
theorem owner_lt (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed)
    (H : Q → A) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o s, OB i s → ∀ o' q k,
      Aux.patchedRead o' q k ∈ auxOf ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal →
        k < i + requestCount (entries ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal) := by
  induction C with
  | stop b =>
    intro c st ss i j o s _ o' q k h
    simp [pscheduled, PTrace.runFrom, auxOf] at h
  | ask q0 next ih =>
    intro c st ss i j o s hs o' q k h
    simp only [pscheduled, runFrom_read_eq, auxOf, auxOf_append, entries_inl, entries_append, entries_hitList,
      List.nil_append, requestCount_read] at h ⊢
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_, a, ha⟩ := hitList_owner s.patches .requester q0 o' q k h
      have := hs q0 a k ha
      omega
    · exact ih _ _ _ _ i j o { s with reads := (q0, .requester) :: s.reads } hs o' q k h
  | call r deliver next ih =>
    intro c st ss i j o s hs o' q k h
    simp only [pscheduled, runFrom_bind, mark_journal, auxOf_append, auxOf, entries_append, entries_inl,
      requestCount_append, requestCount_event] at h ⊢
    have hr := run_ownersLt (i+1) H _ (ownersLt_pchecked RP (i+1) i (Nat.lt_succ_self i) d c r st ss) s
      (fun q a k hq => Nat.lt_succ_of_lt (hs q a k hq))
    have h1 := pchecked_rc RP d i c r st ss H s
    rcases List.mem_append.mp h with h | h
    · have := hr.2 o' q k h
      omega
    · have := ih _ _ _ _ (i+1) j o _ hr.1 o' q k h
      omega
  | prove x w next ih =>
    intro c st ss i j o s hs o' q k h
    simp only [pscheduled, runFrom_bind, mark_journal, auxOf_append, auxOf, entries_append, entries_inl,
      requestCount_append, requestCount_event] at h ⊢
    have hr := run_ownersLt i H _ (ownersLt_embed i (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (d.ownCoins o) else .done none) st ss)) s hs
    rcases List.mem_append.mp h with h | h
    · have := hr.2 o' q k h
      omega
    · have := ih _ _ _ _ i j (o+1) _ hr.1 o' q k h
      omega
  | submit code next ih =>
    intro c st ss i j o s hs o' q k h
    simp only [pscheduled, runFrom_bind, mark_journal, auxOf_append, auxOf, entries_append, entries_inl,
      requestCount_append, requestCount_event] at h ⊢
    have hr := run_ownersLt i H _ (ownersLt_embed i (external RP.base .requester code st ss)) s hs
    have hr2 := run_ownersLt i H _ (ownersLt_embed i (external RP.base (.verifier j)
      (E.verify ((embed (external RP.base .requester code st ss)).runFrom H s).result.1)
      ((embed (external RP.base .requester code st ss)).runFrom H s).result.2.1
      ((embed (external RP.base .requester code st ss)).runFrom H s).result.2.2)) _ hr.1
    rcases List.mem_append.mp h with h | h
    · have := hr.2 o' q k h
      omega
    rcases List.mem_append.mp h with h | h
    · have := hr2.2 o' q k h
      omega
    · have := ih _ _ _ _ i (j+1) o _ hr2.1 o' q k h
      omega
  | advance proposed next ih =>
    intro c st ss i j o s hs o' q k h
    simp only [pscheduled, mark_journal, auxOf, entries_inl, requestCount_event] at h ⊢
    have := ih _ _ _ i j o s hs o' q k h
    omega

end OwnersBelow

/-! ## 6. Summed over the calls -/
section Total
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)

/-- The event bounded: a read of ANY origin answered from a point that its call
never showed. -/
def HiddenRead (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ o q k, Aux.patchedRead o q k ∈ auxOf J ∧ ¬ ShownBy RP J k q

/-- `HiddenPatchFailureC` (verifier origin, with the extraction clause) is contained
in `HiddenRead`. -/
theorem hiddenC_sub (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    HiddenPatchFailureC RP V Rel extract J → HiddenRead RP J := by
  rintro ⟨_, j, _, _, q, k, hm, hs⟩
  exact ⟨.verifier j, q, k, hm, hs⟩

/-- THE GENERIC B3 BOUND (larger event). With call `k`'s simulator coins
independent of the rest (`CoinResample`), the provider premise `PatchFresh`,
at most `T` reads in all and at most `n` honest-call requests on the law's support:
the mass of a hidden read is at most `n * (T * eps)`. -/
theorem hidden_read_le (law : Law (Draw Secrets Q A Seed)) (slaw : Nat → Law (Seed × Seed)) (eps : ℚ)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RP slaw eps)
    (C : Campaign Public Witness Request Publication Q A Ctx) (n T : Nat)
    (hb : ∀ d ∈ law.weights.map Prod.fst, nReads (entries (simJournal RP E ctx C d)) ≤ T ∧
      requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    law.mass (fun d => HiddenRead RP (simJournal RP E ctx C d)) ≤ n * (T * eps) := by
  have step : ∀ k, law.mass (fun d => HitK RP k T (simJournal RP E ctx C d)) ≤ T * eps := by
    intro k
    rw [hC k]
    have h1 := wsum_le (T * eps) law.weights
      (fun d => (slaw k).mass (fun σ => HitK RP k T (simJournal RP E ctx C (setCoins d k σ)))) law.nonnegative
      (fun z _ => hit_le RP E slaw eps heps hPF z.1 z.1.oracle k T C ctx _ _ 0 0 0 OracleState.empty
        (Nat.zero_le k) (fun q a h => by simp [OracleState.empty, findPatch] at h))
    rw [law.normalized, one_mul] at h1
    exact h1
  refine le_trans (mass_mono_support law _ (fun d => ∃ k, k < n ∧ HitK RP k T (simJournal RP E ctx C d)) ?_)
    (mass_exists_lt law (fun k d => HitK RP k T (simJournal RP E ctx C d)) _ step n)
  intro d hd h
  obtain ⟨o, q, k, hm, hs⟩ := h
  obtain ⟨hT, hn⟩ := hb d hd
  have hk : k < 0 + requestCount (entries (simJournal RP E ctx C d)) :=
    owner_lt RP E d d.oracle C ctx _ _ 0 0 0 OracleState.empty
      (fun q a k h => by simp [OracleState.empty, findPatch] at h) o q k hm
  exact ⟨k, by omega, ⟨o, q, hm, hs⟩, hT⟩

/-- B3 for `HiddenPatchFailureC`, for any extractor. -/
theorem b3_le (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (law : Law (Draw Secrets Q A Seed)) (slaw : Nat → Law (Seed × Seed)) (eps : ℚ)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RP slaw eps)
    (C : Campaign Public Witness Request Publication Q A Ctx) (n T : Nat)
    (hb : ∀ d ∈ law.weights.map Prod.fst, nReads (entries (simJournal RP E ctx C d)) ≤ T ∧
      requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    law.mass (fun d => HiddenPatchFailureC RP V Rel extract (simJournal RP E ctx C d)) ≤ n * (T * eps) :=
  le_trans (mass_mono law _ _ (fun d h => hiddenC_sub RP V Rel extract _ h))
    (hidden_read_le RP E ctx law slaw eps heps hC hPF C n T hb)

end Total

#check @PatchFresh
#check @CoinResample
#check @claim2
#check @core_le
#check @hit_le
#check @hidden_read_le
#check @b3_le
#check @owner_lt
#print axioms install_agree
#print axioms agree_hyb
#print axioms claim2
#print axioms psched_setCoins
#print axioms call_trace
#print axioms core_le
#print axioms hit_le
#print axioms hidden_read_le
#print axioms b3_le
#print axioms patchFresh_one
#print axioms nReads_eq
#print axioms owner_lt
end AspisRR.RealHidden
