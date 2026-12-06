import AspisRR140FreshTapeObstruction

/-! Fresh experiment only. Programmed first touch supersedes the removed-oracle
blindness proposal, without changing either historical definition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round141
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round139
attribute [local instance] Classical.propDecidable
variable {I A O R : Type}

/-- Missing cache entries count as disagreement too. Coverage will exclude
that case; the first-touch theorem itself does not require coverage. -/
def Mismatch (det : O → I → Option A) (pi : O) (c : Table I A) (i : I) : Prop :=
  ∃ a, det pi i = some a ∧ c i ≠ some a

theorem first_touch [DecidableEq I] (shared : I → Prop)
    (det : O → I → Option A) (r : View I A O) (H : I → A)
    (suffix : Program I A R)
    (off : ¬touched (fun i => Hidden shared det r.2 (freshCache shared r.1) i ∨
      Mismatch det r.2 (freshCache shared r.1) i)
      (programmed det r.2 H) suffix) :
    eval (complete (freshCache shared r.1) H) suffix =
      eval (programmed det r.2 H) suffix := by
  symm
  apply off_run _ _ _ _ _ off
  intro i hn
  cases hd : det r.2 i with
  | some a =>
      have hc : freshCache shared r.1 i = some a := by
        by_contra h
        exact hn (Or.inr ⟨a,hd,h⟩)
      simp [programmed,complete,hd,hc]
  | none =>
      have hc : freshCache shared r.1 i = none := by
        by_cases hs : shared i
        · simp [freshCache,hs]
        · by_contra h
          exact hn (Or.inl ⟨hs,h,hd⟩)
      simp [programmed,complete,hd,hc]

/-- Run-structural coverage: both domain membership and the claimed value
are witnessed by an actual non-shared logged read. No cache or suffix occurs.
The reverse direction says exactly that a designated read is in dom det;
its witness is a read carrying the published value, not every renew answer
at that address (those may collide). -/
def Coverage (shared : I → Prop) (det : O → I → Option A)
    (program : Program I A O) (H : I → A) : Prop :=
  ∀ u, let r := fresh shared H u program 0
    (∀ i a, det r.2 i = some a → ¬shared i ∧ (i,a) ∈ r.1) ∧
    (∀ i, (det r.2 i).isSome ↔ ∃ a, det r.2 i = some a ∧ (i,a) ∈ r.1)

private theorem fold_value [DecidableEq I] (log : List (I × A))
    (t : Table I A) (i : I) (a : A)
    (same : ∀ b, (i,b) ∈ log → b = a) :
    log.foldl (fun c r => put c r.1 r.2) t i =
      if (i,a) ∈ log then some a else t i := by
  induction log generalizing t with
  | nil => simp
  | cons r log ih =>
      rw [List.foldl_cons, ih (put t r.1 r.2) (fun b h => same b (by simp [h]))]
      by_cases h : r.1 = i
      · have hr : r.2 = a := same r.2 (by simpa only [← h, Prod.mk.eta] using (show r ∈ r :: log from List.mem_cons_self))
        have eq : r = (i,a) := Prod.ext h hr
        subst r
        simp [put]
      · have ne : (i,a) ≠ r := fun eq => h (congrArg Prod.fst eq.symm)
        simp [ne,Ne.symm h,put]

/-- On a non-Alias renew log a witnessed value is the last value. -/
theorem cache_of_read [DecidableEq I] (shared : I → Prop)
    (log : List (I × A)) (i : I) (a : A) (ns : ¬shared i)
    (read : (i,a) ∈ log) (noalias : ¬Alias shared log) :
    freshCache shared log i = some a := by
  have nd : ((log.filter (fun r => ¬shared r.1)).map Prod.fst).Nodup := by
    simpa [Alias] using noalias
  have same : ∀ b, (i,b) ∈ log → b = a := by
    intro b hb
    have ha' : (i,a) ∈ log.filter (fun r => ¬shared r.1) := by simp [read,ns]
    have hb' : (i,b) ∈ log.filter (fun r => ¬shared r.1) := by simp [hb,ns]
    have inj := (List.inj_on_of_nodup_map nd) hb' ha' rfl
    exact congrArg Prod.snd inj
  simp [freshCache,ns,cache,fold_value log (fun _ => none) i a same,read]

theorem mismatch_alias [DecidableEq I] (shared : I → Prop)
    (det : O → I → Option A) (p : Program I A O) (H : I → A)
    (coverage : Coverage shared det p H) (u : Nat → A) (i : I)
    (bad : Mismatch det (fresh shared H u p 0).2
      (freshCache shared (fresh shared H u p 0).1) i) :
    Alias shared (fresh shared H u p 0).1 := by
  by_contra ha
  obtain ⟨a,hd,hc⟩ := bad
  obtain ⟨ns,read⟩ := (coverage u).1 i a hd
  exact hc (cache_of_read shared _ i a ns read ha)

/-- First-touch against programmed, retaining the entire adaptive suffix log.
Alias has its own disjunct and is never conditioned out of a sampling law. -/
theorem first_touch_hit_alias [DecidableEq I] (shared : I → Prop)
    (det : O → I → Option A) (p : Program I A O) (H : I → A)
    (coverage : Coverage shared det p H) (u : Nat → A)
    (suffix : Program I A R) :
    eval (complete (freshCache shared (fresh shared H u p 0).1) H) suffix =
      eval (programmed det (fresh shared H u p 0).2 H) suffix ∨
    touched (Hidden shared det (fresh shared H u p 0).2
      (freshCache shared (fresh shared H u p 0).1))
      (programmed det (fresh shared H u p 0).2 H) suffix ∨
    Alias shared (fresh shared H u p 0).1 := by
  by_cases ha : Alias shared (fresh shared H u p 0).1
  · exact Or.inr (Or.inr ha)
  by_cases ht : touched (Hidden shared det (fresh shared H u p 0).2
      (freshCache shared (fresh shared H u p 0).1))
      (programmed det (fresh shared H u p 0).2 H) suffix
  · exact Or.inr (Or.inl ht)
  left
  apply first_touch
  have noMismatch : ∀ i, ¬Mismatch det (fresh shared H u p 0).2
      (freshCache shared (fresh shared H u p 0).1) i :=
    fun i h => ha (mismatch_alias shared det p H coverage u i h)
  intro hb
  have elimBad : ∀ q : Program I A R,
      touched (fun i => Hidden shared det (fresh shared H u p 0).2
        (freshCache shared (fresh shared H u p 0).1) i ∨
        Mismatch det (fresh shared H u p 0).2
          (freshCache shared (fresh shared H u p 0).1) i)
        (programmed det (fresh shared H u p 0).2 H) q →
      touched (Hidden shared det (fresh shared H u p 0).2
        (freshCache shared (fresh shared H u p 0).1))
        (programmed det (fresh shared H u p 0).2 H) q := by
    intro q
    induction q with
    | done _ => exact id
    | ask i k ih =>
      rintro (h | h)
      · exact Or.inl (h.resolve_right (noMismatch i))
      · exact Or.inr (ih _ h)
  exact ht (elimBad suffix hb)

/-- A set of hidden coin coordinates and a set of hidden answer positions.
Coins and answers need not have the same type. Equal-rest includes the SAME
baseline oracle, as required by the pre_any_bound carrier condition. -/
def SameRest {C : Type} (coins : Set C) (slots : Set Nat)
    (c d : C → R) (u v : Nat → A) : Prop :=
  (∀ j, j ∉ coins → c j = d j) ∧ ∀ j, j ∉ slots → u j = v j

/-- Round140.AddressOnly generalised to carrier SETS and prover coins.
Only carriers' own tape answers are masked. Addresses are deliberately free.
This is structural: no suffix, cache, bad event or probability occurs. -/
def AddressOnly {C K : Type} (coins : Set C) (slots : Set Nat)
    (shared : I → Prop) (H : I → A) (p : (C → K) → Program I A O) : Prop :=
  ∀ c d u v, SameRest coins slots c d u v →
    let r := fresh shared H u (p c) 0
    let s := fresh shared H v (p d) 0
    r.2 = s.2 ∧ r.1.length = s.1.length ∧
    r.1.map (fun x => decide (shared x.1)) = s.1.map (fun x => decide (shared x.1)) ∧
    (∀ j, j ∉ slots → r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd)

/-- Exact whole-run blindness. Uses publication equality, the first conjunct
of AddressOnly; the other conjuncts certify the honest execution structure.
The baseline and the suffix's retained state/coins are held in rest. -/
theorem programmed_blind {C K : Type} (coins : Set C) (slots : Set Nat)
    (shared : I → Prop) (H : I → A) (p : (C → K) → Program I A O)
    (det : O → I → Option A) (suffix : O → Program I A R)
    (structureOnly : AddressOnly coins slots shared H p)
    (c d : C → K) (u v : Nat → A) (rest : SameRest coins slots c d u v) :
    eval (programmed det (fresh shared H u (p c) 0).2 H)
      (suffix (fresh shared H u (p c) 0).2) =
    eval (programmed det (fresh shared H v (p d) 0).2 H)
      (suffix (fresh shared H v (p d) 0).2) := by
  rw [(structureOnly c d u v rest).1]

#print axioms first_touch
#print axioms cache_of_read
#print axioms mismatch_alias
#print axioms first_touch_hit_alias
#print axioms programmed_blind
end AspisRR.Round141
