import OracleTape

noncomputable section
namespace V2.MultiRho
open PMF ZK Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open Wire
variable {a n r : ℕ} {V : Type} (R : Finset Bytes)
  (h : CacheAt a) (g : Program Bytes radix internal) (w : AllWords)

def Seen (p : Fin a → Bytes) (k : Bytes) := ∃ j, p j = k

theorem contents (m : ℕ) (hm : m ≤ internal) (k : Bytes) :
    let z := Lazy.run h g w m
    z.2 k ≠ none ↔ Seen h.prior k ∨ ∃ i : Fin internal, i.val < m ∧ g.input i z.1 = some k := by
  induction m with
  | zero =>
    simp only [Lazy.run,initial,Seen,Nat.not_lt_zero,false_and,exists_false,or_false]
    split <;> simp_all
  | succ m ih =>
    let i : Fin internal := ⟨m,hm⟩
    let y := Lazy.run h g w m
    let z := Lazy.run h g w (m+1)
    have stepEq : z = Lazy.step g i w y.1 y.2 := by
      unfold z
      rw [Lazy.run,dite_eq_left (show m < internal from hm)]
    have same (j : Fin internal) (hj : j.val ≤ m) : g.input j z.1 = g.input j y.1 := by
      apply g.causal
      intro l hl
      have ne : l ≠ i := ne_of_lt (lt_of_lt_of_le hl (show j ≤ i from hj))
      rw [stepEq,Lazy.step]
      split <;> exact Function.update_of_ne ne ..
    have next : z.2 k ≠ none ↔ y.2 k ≠ none ∨ g.input i y.1 = some k := by
      rw [stepEq,Lazy.step]
      cases he : g.input i y.1 with
      | none => simp
      | some b =>
        by_cases hb : k = b
        · subst b
          simp only [Function.update_self,ne_eq,reduceCtorEq,not_false_eq_true,or_true]
        · simp only [Option.some.injEq,Ne.symm hb,or_false]
          let _ : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)
          exact iff_of_eq (congrArg (fun z => z ≠ none) (Function.update_of_ne hb ..))
    change z.2 k ≠ none ↔ _
    rw [next,show y.2 k ≠ none ↔ _ from ih (by omega)]
    constructor
    · rintro ((hp|⟨j,hj,he⟩)|he)
      · exact .inl hp
      · exact .inr ⟨j,by omega,(same j hj.le).trans he⟩
      · exact .inr ⟨i,Nat.lt_succ_self _,(same i le_rfl).trans he⟩
    · rintro (hp|⟨j,hj,he⟩)
      · exact .inl (.inl hp)
      have e := (same j (by omega)).symm.trans he
      by_cases lt : j.val < m
      · exact .inl (.inr ⟨j,lt,e⟩)
      · have eq : j = i := Fin.ext (show j.val = m by omega)
        exact .inr (eq ▸ e)

def Exact (p : Fin a → Bytes) (c : Store) := ∀ k, c k ≠ none ↔ Seen p k

theorem addExact (p : Fin a → Bytes) (c : Store) (hc : Exact p c) (k : Bytes) (v : Digest) :
    Exact (Fin.cons k p) (save R c k v) := by
  intro l
  by_cases he : l = k
  · subst l
    exact iff_of_true (by simp [save]) ⟨0,Fin.cons_zero ..⟩
  rw [save,Function.update_of_ne he,hc]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j.succ,Fin.cons_succ ..⟩
  · rintro ⟨j,hj⟩
    cases j using Fin.cases with
    | zero => exact (he (hj.symm.trans (Fin.cons_zero ..))).elim
    | succ j => exact ⟨j,(Fin.cons_succ ..).symm.trans hj⟩

theorem initEq (p : Fin a → Bytes) (c : Store) (hc : Exact p c) (t : Table R) :
    initial (⟨Deferred.oracle R c t,p⟩ : CacheAt a) = c := by
  funext k
  have hh := hc k
  unfold Seen at hh
  simp only [initial,← hh]
  cases he : c k <;> simp [Deferred.oracle,he]

theorem rerun (p : Fin a → Bytes) (c : Store) (hc : Exact p c) (t : Table R) (m : ℕ) :
    Lazy.run (⟨Deferred.oracle R c t,p⟩ : CacheAt a) g w m =
      Lazy.run (⟨Deferred.oracle R c (fun _ => 0),p⟩ : CacheAt a) g w m := by
  induction m with
  | zero => rw [Lazy.run,Lazy.run,initEq R p c hc,initEq R p c hc]
  | succ m ih => rw [Lazy.run,Lazy.run,ih]

def historyKeys (p : Fin a → Bytes) (b : Batch) (y : AllWords) :=
  Fin.append p (fun i => (b.input i y).getD [])

theorem keySupport (b : Batch) (k : Bytes) :
    let z := Secret.answers h b w
    let p := historyKeys h.prior b z.1
    (z.2 k ≠ none → Seen p k) ∧ (Seen p k → z.2 k ≠ none ∨ k = []) := by
  dsimp only [Secret.answers]
  have eq := contents h b.toProgram w _ le_rfl k
  dsimp only at eq
  rw [eq]
  constructor
  · rintro (⟨j,rfl⟩|⟨i,_,he⟩)
    · exact ⟨Fin.castAdd internal j,Fin.append_left ..⟩
    · exact ⟨Fin.natAdd a i,by simp only [historyKeys,Fin.append_right,he,Option.getD_some]⟩
  · rintro ⟨j,hj⟩
    cases j using Fin.addCases with
    | left i => exact .inl (.inl ⟨i,(Fin.append_left ..).symm.trans hj⟩)
    | right i =>
      simp only [historyKeys,Fin.append_right] at hj
      cases he : b.input i (Lazy.run h b.toProgram w internal).1 with
      | none => exact .inr (by simpa [he] using hj.symm)
      | some v =>
        have hv : v = k := by simpa [he] using hj
        exact .inl (.inr ⟨i,i.isLt,he.trans (congrArg some hv)⟩)

/-- The replay history includes a dummy empty key for local slots. Reveal its value
when needed so even an explicit query for the empty string keeps its original law. -/
theorem withPad (p : Fin a → Bytes) (c : Store) (f u : Hash → PMF V)
    (ok : ∀ k, (c k ≠ none → Seen p k) ∧ (Seen p k → c k ≠ none ∨ k = []))
    (ih : ∀ d, Exact p d →
      ((uniformOfFintype (Table R)).bind fun t => f (Deferred.oracle R d t)) =
      ((uniformOfFintype (Table R)).bind fun t => u (Deferred.oracle R d t))) :
    ((uniformOfFintype (Table R)).bind fun t => f (Deferred.oracle R c t)) =
    ((uniformOfFintype (Table R)).bind fun t => u (Deferred.oracle R c t)) := by
  by_cases hp : Seen p []
  · refine (Deferred.read R c [] (fun _ H => f H)).trans (Eq.trans ?_
      (Deferred.read R c [] (fun _ H => u H)).symm)
    apply congrArg (PMF.bind _)
    funext z
    apply ih
    intro k
    by_cases he : k = []
    · subst k
      exact iff_of_true (by simp [save]) hp
    rw [save,Function.update_of_ne he]
    exact ⟨(ok k).1,fun h' => ((ok k).2 h').resolve_right he⟩
  apply ih
  intro k
  exact ⟨(ok k).1,fun h' => ((ok k).2 h').resolve_right (fun he => hp (he ▸ h'))⟩

def fixed (H : Hash) : {n r : ℕ} → Game V n r → PMF V
  | _,_,.done v => v
  | _,_,.ask k t => fixed H (t (H k))
  | _,_,.pay b _ _ t => (uniformOfFintype AllWords).bind fun w =>
      fixed H (t (b.emit (direct b.toProgram H w internal)))

attribute [local irreducible] gather scope

theorem shared (t : Game V n r) (sub : scope t ⊆ R) (p : Fin a → Bytes)
    (c : Store) (hc : Exact p c) :
    ((uniformOfFintype (Table R)).bind fun u => fixed (Deferred.oracle R c u) t) =
    ((uniformOfFintype (Table R)).bind fun u =>
      Secret.real [] t (⟨Deferred.oracle R c u,p⟩ : CacheAt a)) := by
  induction t generalizing a c with
  | done => rfl
  | ask k t ih =>
    rw [scope,Finset.insert_subset_iff] at sub
    simp only [fixed,Secret.real]
    refine (Deferred.read R c k (fun z H => fixed H (t z))).trans (Eq.trans ?_
      (Deferred.read R c k (fun z H =>
        Secret.real [] (t z) (⟨H,Fin.cons k p⟩ : CacheAt (a+1)))).symm)
    apply congrArg (PMF.bind _)
    funext z
    exact ih _ (fun j hj => sub.2 (belongs (fun x => scope (t x)) _ j hj)) _ _ (addExact R p c hc k z)
  | pay b sim law t ih =>
    rw [scope] at sub
    have inc (y : AllWords) : (gather fun i => {(b.input i y).getD []}) ∪
        scope (t (b.emit y)) ⊆ R := fun j hj => sub (belongs _ y j hj)
    have all : Covered R b.toProgram := by
      intro i y k he
      apply inc y
      apply Finset.mem_union_left
      apply belongs _ i
      simp only [he,Option.getD_some,Finset.mem_singleton]
    let h₀ : CacheAt a := ⟨Deferred.oracle R c (fun _ => 0),p⟩
    have init : initial h₀ = c := initEq R p c hc _
    have defer := deferPrivate R h₀ b.toProgram all internal le_rfl
      (fun y H => fixed H (t (b.emit y)))
    rw [init] at defer
    simp only [fixed,Secret.real,experiment]
    rw [bind_comm,bind_comm (uniformOfFintype (Table R))]
    refine defer.trans ?_
    apply congrArg (PMF.bind _)
    funext u
    let z := Lazy.run h₀ b.toProgram u internal
    have ans (v : Table R) : Secret.answers (⟨Deferred.oracle R c v,p⟩ : CacheAt a) b u = z :=
      rerun R b.toProgram u p c hc v _
    let p' := historyKeys p b z.1
    have keep (k : Bytes) (hk : c k ≠ none) : z.2 k ≠ none := by
      exact (contents h₀ b.toProgram u _ le_rfl k).mpr (.inl ((hc k).mp hk))
    have base (v : Table R) : Secret.extended (⟨Deferred.oracle R c v,p⟩ : CacheAt a) b u =
        Deferred.oracle R z.2 v := by
      funext k
      simp only [Secret.extended,ans]
      unfold Deferred.oracle
      cases he : z.2 k with
      | some => rfl
      | none =>
        have miss : c k = none := by_contra fun hn => keep k hn he
        rw [miss]
        rfl
    refine (withPad R p' z.2 (fun H => fixed H (t (b.emit z.1)))
      (fun H => Secret.real [] (t (b.emit z.1)) (⟨H,p'⟩ : CacheAt (a+internal)))
      (keySupport h₀ u b)
      (fun d hd => ih _ (fun j hj => inc z.1 (Finset.mem_union_right _ hj)) _ d hd)).trans ?_
    apply congrArg (PMF.bind _)
    funext v
    simp only [Secret.resume,base,ans]
    rfl

#print axioms shared
end V2.MultiRho
