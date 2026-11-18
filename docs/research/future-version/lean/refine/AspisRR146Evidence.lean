import AspisRR146Embedding

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146.Evidence
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (replay)
open AspisRR.Round141.Seeded (A I Pi source leaf parent)
attribute [local instance] Classical.propDecidable

/-- The added shared read is present in BOTH prefix and honest program. -/
def shared (i : I) : Prop := i = source 1 7
def lastMode (a : A) : Mode := if a = 0 then .cache else .memo

def tail (l0 a root : A) : Code I A Pi :=
  .ask .memo (source 0 6) (fun _ =>
    .ask (lastMode l0) (source 0 6) (fun _ => .done (l0,a,root)))

theorem tail_lower (l0 a root : A) (seen : I → Prop) :
    lower (tail l0 a root) seen = if seen (source 0 6) then
      .ask .cache (source 0 6) (fun _ => .ask .cache (source 0 6) (fun _ => .done (l0,a,root)))
    else
      .ask .renew (source 0 6) (fun _ => .ask .cache (source 0 6) (fun _ => .done (l0,a,root))) := by
  by_cases hs : seen (source 0 6) <;> by_cases hl : l0 = 0 <;>
    simp [tail,lastMode,lower,hs,hl]

def honest : Code I A Pi :=
  .ask .renew (source 1 7) (fun _ =>
  .ask .renew (source 0 0) (fun l0 => .ask .renew (source 1 0) (fun l1 =>
    .ask .renew (leaf l0) (fun a => .ask .renew (leaf l1) (fun b =>
      .ask .cache (leaf l0) (fun _ =>
        .ask .renew (parent a b) (fun root => tail l0 a root)))))))

/-- The actual two branches choose different from the earlier label. -/
theorem mode_depends : lastMode 0 = .cache ∧ lastMode 1 = .memo := by
  decide

def pre : Program I A (A × A × A) :=
  .ask (source 1 7) (fun s => .ask (source 0 7) (fun a =>
    .ask (leaf a) (fun b => .done (s,a,b))))

def post (_ : Option Pi) (_ : A × A × A) : Program I A A :=
  .ask (source 0 7) (fun a => .done a)

/-- Complete-view predicate: logs, retained prefix answers, the shared
answer, the honest publication, and suffix answer/log all participate. -/
def E (r : CompleteView I A (A × A × A) Pi A) : Prop :=
  r.1.1.length = 3 ∧ r.2.1.1.length = 9 ∧ r.2.2.1.length = 1 ∧
    r.1.1.getLast? = some (leaf r.1.2.2.1,r.1.2.2.2) ∧
    r.2.1.1.head? = some (source 1 7,r.1.2.1) ∧
    r.2.1.2.map Prod.fst = some 0 ∧
    r.2.2.2 = r.1.2.2.1 ∧
    r.2.2.1.head? = some (source 0 7,r.2.2.2)

theorem valid : Valid honest (fun _ => False) := by
  simp [Valid,Core.Valid,lower,honest,tail,lastMode,source,leaf,parent]
  intro l0 l1 a b root
  by_cases h : l0 = 0 <;> simp [h,lower,Core.Valid]

theorem bounded : Bounded 9 honest := by
  simp [Bounded,Core.Bounded,lower,honest,tail,lastMode,source,leaf,parent]
  intro l0 l1 a b root
  by_cases h : l0 = 0 <;> simp [h,lower,Core.Bounded]

theorem actual_score (h : I → A) :
    score E (actual h pre honest post) = if h (source 0 0) = 0 then 1 else 0 := by
  simp [score,Core.score,E,actual,Core.actual,erase_lower,erase,pre,post,honest,tail,lastMode,eval]

theorem fresh_score (h : I → A) (u : Fin 9 → A) :
    score E (freshGame shared h (Round141.extend 0 u) pre honest post) =
      if u 1 = 0 then 1 else 0 := by
  by_cases hu : u 1 = u 2 <;>
    simp [hu,score,Core.score,E,freshGame,Core.freshGame,pre,post,eval,Core.fresh,Core.run,lower,honest,tail_lower,shared,
      Round139.cache,put,source,leaf,parent,Round141.extend]

theorem bad_formula (h : I → A) (u : Fin 9 → A) :
    Bad shared h (Round141.extend 0 u) pre honest ↔
      u 1 = u 2 ∨ u 1 = h (source 0 7) ∨ u 2 = h (source 0 7) := by
  by_cases hz : u 1 = 0 <;>
    simp [hz,Bad,Alias,PreAny,Core.Alias,Core.PreAny,Core.event,lower,pre,eval,honest,tail,lastMode,shared,
    Round139.cache,put,source,leaf,parent,Round141.extend]
  all_goals aesop

private theorem uniform_atom (a : A) :
    mean (fun b : A => if b = a then (1:ℚ) else 0) = 1/8 := by
  simp [mean,Fintype.card_fin]

/-- Tiny 8-by-8 finite check after symbolic reduction of the seven-slot run;
no table or recurrence is enumerated. -/
private theorem bad_two (c : A) :
    mean (fun a : A => mean (fun b : A =>
      if a = b ∨ a = c ∨ b = c then (1:ℚ) else 0)) = 11/32 := by
  simp only [mean,Fin.sum_univ_succ]
  fin_cases c <;> norm_num

theorem actual_mass : mean (fun h => score E (actual h pre honest post)) = 1/8 := by
  simp_rw [actual_score]
  rw [resample_cell (source 0 0)]
  simp only [Function.update_self,mean_const]
  exact uniform_atom 0

theorem fresh_mass :
    mean (fun h => mean (fun u : Fin 9 → A =>
      score E (freshGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 := by
  simp_rw [fresh_score]
  have inner : mean (fun u : Fin 9 → A => if u 1 = 0 then (1:ℚ) else 0) = 1/8 := by
    rw [AspisGeneric.mean_vector_succ]
    change mean (fun _ : A => mean (fun v : Fin 8 → A =>
      if v 0 = 0 then (1:ℚ) else 0)) = 1/8
    rw [mean_const,AspisGeneric.mean_vector_succ]
    simp only [Fin.cons_zero,mean_const]
    exact uniform_atom 0
  simp only [inner,mean_const]

theorem bad_mass :
    mean (fun h => mean (fun u : Fin 9 → A =>
      score (fun v => Bad shared h (Round141.extend 0 v) pre honest) u)) = 11/32 := by
  simp only [score,Core.score,bad_formula]
  have inner (h : I → A) : mean (fun u : Fin 9 → A =>
      if u 1 = u 2 ∨ u 1 = h (source 0 7) ∨ u 2 = h (source 0 7)
      then (1:ℚ) else 0) = 11/32 := by
    rw [AspisGeneric.mean_vector_succ]
    change mean (fun _ : A => mean (fun v : Fin 8 → A =>
      if v 0 = v 1 ∨ v 0 = h (source 0 7) ∨ v 1 = h (source 0 7)
      then (1:ℚ) else 0)) = 11/32
    rw [mean_const,AspisGeneric.mean_vector_succ]
    change mean (fun a : A => mean (fun v : Fin 7 → A =>
      if a = v 0 ∨ a = h (source 0 7) ∨ v 0 = h (source 0 7)
      then (1:ℚ) else 0)) = 11/32
    conv_lhs => arg 1; ext a; rw [AspisGeneric.mean_vector_succ]
    change mean (fun a : A => mean (fun b : A => mean (fun _ : Fin 6 → A =>
      if a = b ∨ a = h (source 0 7) ∨ b = h (source 0 7)
      then (1:ℚ) else 0))) = 11/32
    simp only [mean_const]
    exact bad_two _
  simp only [inner,mean_const]

/-- WHOLE conjunction for the completed (1)/(4) RENEW/CACHE special case.
The adaptive prefix retains three answers, CACHE follows its own RENEW,
and one shared address is actually asked by both prefix and honest code.
Exact law: 1/8=1/8. Corollary: 1/8 <= 1/8+11/32=15/32, Bad<1. -/
theorem joint_satisfier :
    Valid honest (fun _ => False) ∧ Bounded 9 honest ∧
    (∀ h, SharedAgree shared h (Round139.cache (eval h pre).1)) ∧
    (∀ h, (eval h pre).1.head? = some (source 1 7,h (source 1 7)) ∧
      (eval h (erase honest)).1.head? = some (source 1 7,h (source 1 7))) ∧
    mean (fun h => score E (actual h pre honest post)) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 9 → A =>
      score E (cachedGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 9 → A =>
      score E (freshGame shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 9 → A =>
      score (fun v => Bad shared h (Round141.extend 0 v) pre honest) u)) = 11/32 ∧
    (11/32:ℚ) < 1 ∧ (1/8:ℚ) ≤ 1/8+11/32 := by
  refine ⟨valid,bounded,fun h => prefix_agrees shared h pre,?_,actual_mass,?_,
    fresh_mass,bad_mass,by norm_num,by norm_num⟩
  · intro h; simp [eval,pre,honest,erase,tail,lastMode]
  · rw [← retained_sampling shared 0 9 pre honest post bounded valid]
    exact actual_mass

theorem transfer_instance :
    mean (fun h => score E (actual h pre honest post)) ≤
      mean (fun h => mean (fun u : Fin 9 → A =>
        score E (freshGame shared h (Round141.extend 0 u) pre honest post))) +
      mean (fun h => mean (fun u : Fin 9 → A =>
        score (fun v => Bad shared h (Round141.extend 0 v) pre honest) u)) :=
  event_transfer shared 0 9 pre honest post bounded valid E


#print axioms tail_lower
#print axioms mode_depends
#print axioms valid
#print axioms bounded
#print axioms actual_score
#print axioms fresh_score
#print axioms bad_formula
#print axioms actual_mass
#print axioms fresh_mass
#print axioms bad_mass
#print axioms joint_satisfier
#print axioms transfer_instance
end AspisRR.Round146.Evidence
