import AspisRR123SaltInputs

/-! Exact identical-until-bad construction. Stop when two ACTUALLY executed
logical queries first map to the same physical input. No unused planned
coordinate is included in the bad event. Repeated reads of one logical cell
retain cache semantics in both games. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round123
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable
variable {I J A O : Type} [DecidableEq I] [DecidableEq J] [Fintype A] [Nonempty A]

def lower (f : I → J) : Program I A O → Program J A O
  | .done o => .done o
  | .ask i next => .ask (f i) (fun a => lower f (next a))

def lowerView (f : I → J) (r : View I A O) : View J A O :=
  (r.1.map (fun av => (f av.1,av.2)),r.2)

def Alias (f : I → J) (seen : List I) (i : I) : Prop :=
  ∃ j ∈ seen, j ≠ i ∧ f j = f i

def HasAlias (f : I → J) (seen : List I) : Prop :=
  ∃ i ∈ seen, Alias f seen i

def aliasStopped (f : I → J) (seen : List I) : Program I A O → Program I A (Option O)
  | .done o => .done (some o)
  | .ask i next => if Alias f seen i then .done none else
      .ask i (fun a => aliasStopped f (i::seen) (next a))

def aliasView (f : I → J) (seen : List I) : View I A O → View I A (Option O)
  | ([],o) => ([],some o)
  | ((i,a)::tail,o) => if Alias f seen i then ([],none) else
      let r := aliasView f (i::seen) (tail,o)
      ((i,a)::r.1,r.2)

theorem lazyMean_const (p : Program I A O) (t : Table I A) (c : ℚ) :
    lazyMean p t (fun _ => c) = c := by
  induction p generalizing t with
  | done o => rfl
  | ask i next ih => cases hit : t i <;> simp [lazyMean,hit,ih,mean_const]

/-- Exact prefix and bad flag under every test, including aborted outputs. -/
theorem alias_stopping_law (f : I → J) (seen : List I) (p : Program I A O)
    (t : Table I A) (score : View I A (Option O) → ℚ) :
    lazyMean (aliasStopped f seen p) t score =
      lazyMean p t (fun r => score (aliasView f seen r)) := by
  induction p generalizing seen t score with
  | done o => simp [aliasStopped,lazyMean,aliasView]
  | ask i next ih =>
    by_cases h : Alias f seen i
    · simp only [aliasStopped,if_pos h,lazyMean]
      cases hit : t i with
      | some a => simp [hit,aliasView,h,lazyMean_const]
      | none => simp [hit,aliasView,h,lazyMean_const,mean_const]
    · simp only [aliasStopped,if_neg h,lazyMean]
      cases hit : t i with
      | some a =>
        simpa only [hit,aliasView,if_neg h] using
          (ih a (i::seen) t (fun r => score ((i,a)::r.1,r.2)))
      | none =>
        simp only [hit]
        apply mean_congr
        intro a
        simpa only [aliasView,if_neg h] using
          (ih a (i::seen) (put t i a) (fun r => score ((i,a)::r.1,r.2)))

/-- Relation only away from aliases of the executed prefix. On encountering
an alias both games stop BEFORE returning a possibly divergent answer. -/
theorem alias_lowering_law (f : I → J) (seen : List I) (p : Program I A O)
    (t : Table I A) (u : Table J A)
    (related : ∀ i, ¬ Alias f seen i → u (f i) = t i)
    (score : View J A (Option O) → ℚ) :
    lazyMean (lower f (aliasStopped f seen p)) u score =
      lazyMean (aliasStopped f seen p) t (fun r => score (lowerView f r)) := by
  induction p generalizing seen t u score with
  | done o => rfl
  | ask i next ih =>
    by_cases h : Alias f seen i
    · simp [aliasStopped,h,lower,lazyMean,lowerView]
    · have here := related i h
      have old : ∀ j, ¬ Alias f (i::seen) j → ¬ Alias f seen j := by
        intro j good bad
        obtain ⟨k,mem,ne,eq⟩ := bad
        exact good ⟨k,List.mem_cons_of_mem i mem,ne,eq⟩
      have update : ∀ a j, ¬ Alias f (i::seen) j →
          put u (f i) a (f j) = put t i a j := by
        intro a j good
        by_cases eq : j = i
        · subst j; simp [put]
        · have neq : f j ≠ f i := fun same =>
            good ⟨i,by simp,Ne.symm eq,same.symm⟩
          simp [put,eq,neq,related j (old j good)]
      simp only [aliasStopped,if_neg h,lower,lazyMean]
      cases hit : t i with
      | some a =>
        simp only [here,hit]
        exact ih a (i::seen) t u (fun j good => related j (old j good)) _
      | none =>
        simp only [here,hit]
        apply mean_congr
        intro a
        exact ih a (i::seen) _ _ (update a) _

/-- The real interpreter keeps the logical origin ledger while memoizing
by physical BYTES. This is the same byte-oracle execution as `lower`. -/
def mappedMean (f : I → J) : Program I A O → Table J A → (View I A O → ℚ) → ℚ
  | .done o, _, score => score ([],o)
  | .ask i next, t, score => match t (f i) with
    | some a => mappedMean f (next a) t (fun r => score ((i,a)::r.1,r.2))
    | none => mean (fun a => mappedMean f (next a) (put t (f i) a)
        (fun r => score ((i,a)::r.1,r.2)))

theorem mapped_lower_law (f : I → J) (p : Program I A O) (t : Table J A)
    (score : View J A O → ℚ) :
    lazyMean (lower f p) t score = mappedMean f p t (fun r => score (lowerView f r)) := by
  induction p generalizing t score with
  | done o => rfl
  | ask i next ih =>
    simp only [lower,lazyMean,mappedMean]
    cases hit : t (f i) with
    | some a => simp only [hit]; exact ih a t _
    | none => simp only [hit]; exact mean_congr (fun a => ih a (put t (f i) a) _)

theorem mappedMean_const (f : I → J) (p : Program I A O) (t : Table J A) (c : ℚ) :
    mappedMean f p t (fun _ => c) = c := by
  induction p generalizing t with
  | done o => rfl
  | ask i next ih => cases hit : t (f i) <;> simp [mappedMean,hit,ih,mean_const]

theorem mapped_stopping_law (f : I → J) (seen : List I) (p : Program I A O)
    (t : Table J A) (score : View I A (Option O) → ℚ) :
    mappedMean f (aliasStopped f seen p) t score =
      mappedMean f p t (fun r => score (aliasView f seen r)) := by
  induction p generalizing seen t score with
  | done o => simp [aliasStopped,mappedMean,aliasView]
  | ask i next ih =>
    by_cases h : Alias f seen i
    · simp only [aliasStopped,if_pos h,mappedMean]
      cases hit : t (f i) with
      | some a => simp [hit,aliasView,h,mappedMean_const]
      | none => simp [hit,aliasView,h,mappedMean_const,mean_const]
    · simp only [aliasStopped,if_neg h,mappedMean]
      cases hit : t (f i) with
      | some a =>
        simpa only [hit,aliasView,if_neg h] using
          (ih a (i::seen) t (fun r => score ((i,a)::r.1,r.2)))
      | none =>
        simp only [hit]
        apply mean_congr
        intro a
        simpa only [aliasView,if_neg h] using
          (ih a (i::seen) (put t (f i) a) (fun r => score ((i,a)::r.1,r.2)))

theorem hasAlias_congr (f : I → J) (s t : List I)
    (same : ∀ i, i ∈ s ↔ i ∈ t) : HasAlias f s ↔ HasAlias f t := by
  simp only [HasAlias,Alias]
  constructor <;> rintro ⟨i,hi,j,hj,ne,eq⟩
  · exact ⟨i,(same i).1 hi,j,(same j).1 hj,ne,eq⟩
  · exact ⟨i,(same i).2 hi,j,(same j).2 hj,ne,eq⟩

theorem hasAlias_cons (f : I → J) (seen : List I) (i : I) :
    HasAlias f (i::seen) ↔ HasAlias f seen ∨ Alias f seen i := by
  constructor
  · rintro ⟨j,hj,k,hk,ne,eq⟩
    rcases List.mem_cons.mp hj with rfl | hjTail
    · right
      refine ⟨k,?_,ne,eq⟩
      rcases List.mem_cons.mp hk with rfl | hkTail
      · exact False.elim (ne rfl)
      · exact hkTail
    · rcases List.mem_cons.mp hk with rfl | hkTail
      · exact Or.inr ⟨j,hjTail,Ne.symm ne,eq.symm⟩
      · exact Or.inl ⟨j,hjTail,k,hkTail,ne,eq⟩
  · rintro (⟨j,hj,k,hk,ne,eq⟩ | ⟨j,hj,ne,eq⟩)
    · exact ⟨j,by simp [hj],k,by simp [hk],ne,eq⟩
    · exact ⟨i,by simp,j,by simp [hj],ne,eq⟩

theorem aliasView_bad_iff (f : I → J) (seen : List I)
    (clean : ¬ HasAlias f seen) (r : View I A O) :
    (aliasView f seen r).2 = none ↔ HasAlias f (r.1.map Prod.fst ++ seen) := by
  rcases r with ⟨log,o⟩
  induction log generalizing seen with
  | nil => simp [aliasView,clean]
  | cons av tail ih =>
    rcases av with ⟨i,a⟩
    have perm : HasAlias f (((i,a)::tail).map Prod.fst ++ seen) ↔
        HasAlias f (tail.map Prod.fst ++ i::seen) := by
      apply hasAlias_congr
      intro i
      simp only [List.map_cons,List.cons_append,List.mem_cons,List.mem_append]
      tauto
    rw [perm]
    by_cases h : Alias f seen i
    · simp only [aliasView,if_pos h]
      constructor
      · intro _
        obtain ⟨j,hj,ne,eq⟩ := h
        exact ⟨i,by simp,j,by simp [hj],ne,eq⟩
      · intro _; trivial
    · have nextClean : ¬ HasAlias f (i::seen) := by
        rw [hasAlias_cons]; exact not_or.mpr ⟨clean,h⟩
      simpa only [aliasView,if_neg h] using ih (i::seen) nextClean

/-- Logical coordinate vs ordinary shared byte query. Honest other reads
cannot alias a salt coordinate by the separately proved frame census. -/
def physical {c : Nat} (address : Fin c → Bytes) : Sum (Fin c) Bytes → Bytes
  | .inl i => address i
  | .inr q => q

def SeedGuessTrace {c : Nat} (address : Fin c → Bytes)
    (log : List (Sum (Fin c) Bytes × State)) : Prop :=
  ∃ i salt q answer, (.inl i,salt) ∈ log ∧ (.inr q,answer) ∈ log ∧ address i = q

/-- Aliases in the logical oracle are EXACTLY the requested two-origin
input coincidences. Unexecuted coordinates are not included. -/
theorem alias_iff_seedGuess {c : Nat} (address : Fin c → Bytes)
    (distinct : Function.Injective address) (log : List (Sum (Fin c) Bytes × State)) :
    HasAlias (physical address) (log.map Prod.fst) ↔ SeedGuessTrace address log := by
  constructor
  · rintro ⟨u,hu,v,hv,ne,eq⟩
    obtain ⟨⟨u,a⟩,mu,rfl⟩ := List.mem_map.mp hu
    obtain ⟨⟨v,b⟩,mv,rfl⟩ := List.mem_map.mp hv
    cases u with
    | inl i => cases v with
      | inl j => exact False.elim (ne (congrArg Sum.inl (distinct eq)))
      | inr q => exact ⟨i,a,q,b,mu,mv,eq.symm⟩
    | inr q => cases v with
      | inl i => exact ⟨i,b,q,a,mv,mu,eq⟩
      | inr r => exact False.elim (ne (congrArg Sum.inr eq))
  · rintro ⟨i,a,q,b,mi,mq,eq⟩
    exact ⟨.inl i,List.mem_map.mpr ⟨_,mi,rfl⟩,
      .inr q,List.mem_map.mpr ⟨_,mq,rfl⟩,(by intro h; cases h),eq.symm⟩

/-- Identical until the SECOND matching read, in either chronological order.
All complete prefix tests agree. Salt cells in the ideal oracle (inl) have
independent uniform answers; shared byte reads (inr) retain their cache. -/
theorem identical_until_seedGuess {c : Nat} (address : Fin c → Bytes)
    (p : Program (Sum (Fin c) Bytes) State O)
    (score : View Bytes State (Option O) → ℚ) :
    lazyMean (lower (physical address) (aliasStopped (physical address) [] p))
      (fun _ => none) score =
    lazyMean (aliasStopped (physical address) [] p) (fun _ => none)
      (fun r => score (lowerView (physical address) r)) :=
  alias_lowering_law _ [] p _ _ (fun _ _ => rfl) score

/-- Equality of the EXACT bad-event masses in the FULL original runs. The
stopped games are an intermediate proof device, not the event definition. -/
theorem actual_bad_eq_ideal_bad {c : Nat} (address : Fin c → Bytes)
    (distinct : Function.Injective address) (p : Program (Sum (Fin c) Bytes) State O) :
    mappedMean (physical address) p (fun _ => none)
      (fun r => if SeedGuessTrace address r.1 then 1 else 0) =
    lazyMean p (fun _ => none) (fun r => if SeedGuessTrace address r.1 then 1 else 0) := by
  have test : ∀ r : View (Sum (Fin c) Bytes) State O,
      (aliasView (physical address) [] r).2 = none ↔ SeedGuessTrace address r.1 := by
    intro r
    rw [aliasView_bad_iff _ [] (by simp [HasAlias]),List.append_nil,alias_iff_seedGuess address distinct]
  calc
    _ = mappedMean (physical address) (aliasStopped (physical address) [] p)
        (fun _ => none) (fun r => if r.2 = none then 1 else 0) := by
      rw [mapped_stopping_law]
      congr 1
      funext r
      simp only [test]
    _ = lazyMean (lower (physical address) (aliasStopped (physical address) [] p))
        (fun _ => none) (fun r => if r.2 = none then 1 else 0) := by
      have map := mapped_lower_law (physical address)
        (aliasStopped (physical address) [] p) (fun _ => none)
        (fun r : View Bytes State (Option O) => if r.2 = none then (1:ℚ) else 0)
      apply Eq.trans ?_ map.symm
      congr 1
      funext r
      by_cases h : r.2 = none <;> simp [lowerView,h]
    _ = lazyMean (aliasStopped (physical address) [] p) (fun _ => none)
        (fun r => if r.2 = none then 1 else 0) := identical_until_seedGuess _ p _
    _ = _ := by
      rw [alias_stopping_law]
      congr 1
      funext r
      simp only [test]

#print axioms mapped_lower_law
#print axioms mappedMean_const
#print axioms mapped_stopping_law
#print axioms actual_bad_eq_ideal_bad
/-- Exact product-uniform ideal salt vector, sampled independently of the
shared-byte oracle; unused coordinates integrate out and cached repeats agree. -/
theorem ideal_independent_salts {c : Nat} (p : Program (Sum (Fin c) Bytes) State O)
    (score : View (Sum (Fin c) Bytes) State O → ℚ) :
    lazyMean p (fun _ => none) score = mean (fun salts : Fin c → State =>
      lazyMean p (Round102.install Sum.inl salts (fun _ => none)) score) := by
  exact Round102.presample_distinct Sum.inl (fun _ _ h => Sum.inl.inj h)
    p (fun _ => none) (fun _ => rfl) score

#print axioms ideal_independent_salts
/-- Executed salt targets only, retaining repeated logical reads. -/
def honestInputs {c : Nat} (address : Fin c → Bytes)
    (log : List (Sum (Fin c) Bytes × State)) : List Bytes :=
  log.filterMap fun av => match av.1 with
    | .inl i => some (address i) | .inr _ => none

def originReads {c : Nat} (address : Fin c → Bytes) (origin : Bytes → Round122.ReadOrigin)
    (log : List (Sum (Fin c) Bytes × State)) : List (Round122.ReadOrigin × Bytes) :=
  log.map fun av => match av.1 with
    | .inl i => (.honest,address i) | .inr q => (origin q,q)

/-- Shared honest reads must be in the audited OTHER-honest census. -/
def SharedOriginAttachment (origin : Bytes → Round122.ReadOrigin) (otherReads : List Bytes) : Prop :=
  ∀ q, origin q = .honest → q ∈ otherReads

theorem origin_satisfier (reads : List Bytes) :
    SharedOriginAttachment (fun _ => .adversary) reads := by
  intro q h; cases h

theorem origin_violator : ¬ SharedOriginAttachment (fun _ => .honest) [] := by
  intro h
  exact List.not_mem_nil (h [] rfl)

/-- Equality to ROUND122's unchanged bad event, including sampler origin,
forward guesses, aborted branches and repeated reads. -/
theorem seedGuessTrace_eq_origin {c : Nat} (address : Fin c → Bytes)
    (otherReads : List Bytes) (distinct : SaltInputsDistinct address otherReads)
    (origin : Bytes → Round122.ReadOrigin) (attach : SharedOriginAttachment origin otherReads)
    (log : List (Sum (Fin c) Bytes × State)) :
    SeedGuessTrace address log ↔
      Round122.SeedGuess (originReads address origin log) (honestInputs address log) := by
  constructor
  · rintro ⟨i,salt,q,answer,mi,mq,eq⟩
    refine ⟨origin q,q,?_,?_,?_⟩
    · exact List.mem_map.mpr ⟨(.inr q,answer),mq,rfl⟩
    · intro h
      exact distinct.2 i q (attach q h) eq
    · apply List.mem_filterMap.mpr
      exact ⟨(.inl i,salt),mi,congrArg some eq⟩
  · rintro ⟨o,q,mem,nonhonest,target⟩
    obtain ⟨⟨query,answer⟩,mq,eq⟩ := List.mem_map.mp mem
    obtain ⟨⟨saltQuery,salt⟩,mi,targetEq⟩ := List.mem_filterMap.mp target
    cases query with
    | inl i => simp only at eq; cases eq; exact False.elim (nonhonest rfl)
    | inr r =>
      cases eq
      cases saltQuery with
      | inl i => exact ⟨i,salt,_,answer,mi,mq,Option.some.inj targetEq⟩
      | inr r => cases targetEq

#print axioms origin_satisfier
#print axioms origin_violator
#print axioms seedGuessTrace_eq_origin
#print axioms lazyMean_const
#print axioms alias_stopping_law
#print axioms alias_lowering_law
#print axioms hasAlias_congr
#print axioms hasAlias_cons
#print axioms aliasView_bad_iff
#print axioms alias_iff_seedGuess
#print axioms identical_until_seedGuess
end AspisRR.Round123
end
