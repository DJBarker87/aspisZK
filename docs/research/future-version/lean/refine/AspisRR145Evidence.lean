import AspisRR145Transfer

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round145.Evidence
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (Mode fresh cached run replay)
open AspisRR.Round143 (CompleteView actual cachedGame Valid)
open AspisRR.Round141.Seeded (A I Pi source leaf parent)
attribute [local instance] Classical.propDecidable

/-- The added shared read is present in BOTH prefix and honest program. -/
def shared (i : I) : Prop := i = source 1 7
def modes (j : Nat) : Mode := if j = 5 then .cache else .renew

def honest : Program I A Pi :=
  .ask (source 1 7) (fun _ =>
  .ask (source 0 0) (fun l0 => .ask (source 1 0) (fun l1 =>
    .ask (leaf l0) (fun a => .ask (leaf l1) (fun b =>
      .ask (leaf l0) (fun _ =>
        .ask (parent a b) (fun root => .done (l0,a,root))))))))

def pre : Program I A (A × A × A) :=
  .ask (source 1 7) (fun s => .ask (source 0 7) (fun a =>
    .ask (leaf a) (fun b => .done (s,a,b))))

def post (_ : Option Pi) (_ : A × A × A) : Program I A A :=
  .ask (source 0 7) (fun a => .done a)

/-- Complete-view predicate: logs, retained prefix answers, the shared
answer, the honest publication, and suffix answer/log all participate. -/
def E (r : CompleteView I A (A × A × A) Pi A) : Prop :=
  r.1.1.length = 3 ∧ r.2.1.1.length = 7 ∧ r.2.2.1.length = 1 ∧
    r.1.1.getLast? = some (leaf r.1.2.2.1,r.1.2.2.2) ∧
    r.2.1.1.head? = some (source 1 7,r.1.2.1) ∧
    r.2.1.2.map Prod.fst = some 0 ∧
    r.2.2.2 = r.1.2.2.1 ∧
    r.2.2.1.head? = some (source 0 7,r.2.2.2)

theorem valid : Valid modes honest (fun _ => False) 0 := by
  simp [Valid,modes,honest]

theorem bounded : Round141.Bounded 7 honest := by
  simp [Round141.Bounded,honest]

theorem actual_score (h : I → A) :
    score E (actual h pre honest post) = if h (source 0 0) = 0 then 1 else 0 := by
  simp [score,E,actual,pre,post,honest,eval]

theorem fresh_score (h : I → A) (u : Fin 7 → A) :
    score E (freshGame modes shared h (Round141.extend 0 u) pre honest post) =
      if u 1 = 0 then 1 else 0 := by
  by_cases hu : u 1 = u 2 <;>
    simp [hu,score,E,freshGame,pre,post,eval,fresh,run,modes,honest,shared,
      Round139.cache,put,source,leaf,parent,Round141.extend]

theorem bad_formula (h : I → A) (u : Fin 7 → A) :
    Bad modes shared h (Round141.extend 0 u) pre honest ↔
      u 1 = u 2 ∨ u 1 = h (source 0 7) ∨ u 2 = h (source 0 7) := by
  simp [Bad,Alias,PreAny,event,pre,eval,honest,modes,shared,
    Round139.cache,put,source,leaf,parent,Round141.extend]
  aesop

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
    mean (fun h => mean (fun u : Fin 7 → A =>
      score E (freshGame modes shared h (Round141.extend 0 u) pre honest post))) = 1/8 := by
  simp_rw [fresh_score]
  have inner : mean (fun u : Fin 7 → A => if u 1 = 0 then (1:ℚ) else 0) = 1/8 := by
    rw [AspisGeneric.mean_vector_succ]
    change mean (fun _ : A => mean (fun v : Fin 6 → A =>
      if v 0 = 0 then (1:ℚ) else 0)) = 1/8
    rw [mean_const,AspisGeneric.mean_vector_succ]
    simp only [Fin.cons_zero,mean_const]
    exact uniform_atom 0
  simp only [inner,mean_const]

theorem bad_mass :
    mean (fun h => mean (fun u : Fin 7 → A =>
      score (fun v => Bad modes shared h (Round141.extend 0 v) pre honest) u)) = 11/32 := by
  simp only [score,bad_formula]
  have inner (h : I → A) : mean (fun u : Fin 7 → A =>
      if u 1 = u 2 ∨ u 1 = h (source 0 7) ∨ u 2 = h (source 0 7)
      then (1:ℚ) else 0) = 11/32 := by
    rw [AspisGeneric.mean_vector_succ]
    change mean (fun _ : A => mean (fun v : Fin 6 → A =>
      if v 0 = v 1 ∨ v 0 = h (source 0 7) ∨ v 1 = h (source 0 7)
      then (1:ℚ) else 0)) = 11/32
    rw [mean_const,AspisGeneric.mean_vector_succ]
    change mean (fun a : A => mean (fun v : Fin 5 → A =>
      if a = v 0 ∨ a = h (source 0 7) ∨ v 0 = h (source 0 7)
      then (1:ℚ) else 0)) = 11/32
    conv_lhs => arg 1; ext a; rw [AspisGeneric.mean_vector_succ]
    change mean (fun a : A => mean (fun b : A => mean (fun _ : Fin 4 → A =>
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
    Valid modes honest (fun _ => False) 0 ∧ Round141.Bounded 7 honest ∧
    (∀ h, SharedAgree shared h (Round139.cache (eval h pre).1)) ∧
    (∀ h, (eval h pre).1.head? = some (source 1 7,h (source 1 7)) ∧
      (eval h honest).1.head? = some (source 1 7,h (source 1 7))) ∧
    mean (fun h => score E (actual h pre honest post)) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 7 → A =>
      score E (cachedGame modes shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 7 → A =>
      score E (freshGame modes shared h (Round141.extend 0 u) pre honest post))) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 7 → A =>
      score (fun v => Bad modes shared h (Round141.extend 0 v) pre honest) u)) = 11/32 ∧
    (11/32:ℚ) < 1 ∧ (1/8:ℚ) ≤ 1/8+11/32 := by
  refine ⟨valid,bounded,fun h => prefix_agrees shared h pre,?_,actual_mass,?_,
    fresh_mass,bad_mass,by norm_num,by norm_num⟩
  · intro h; simp [eval,pre,honest]
  · rw [← retained_sampling modes shared 0 7 pre honest post bounded valid]
    exact actual_mass

theorem transfer_instance :
    mean (fun h => score E (actual h pre honest post)) ≤
      mean (fun h => mean (fun u : Fin 7 → A =>
        score E (freshGame modes shared h (Round141.extend 0 u) pre honest post))) +
      mean (fun h => mean (fun u : Fin 7 → A =>
        score (fun v => Bad modes shared h (Round141.extend 0 v) pre honest) u)) :=
  event_transfer modes shared 0 7 pre honest post bounded valid E

/-- Preserve the two round144 fixtures verbatim by application. Old Bad1,
new Bad0 for a genuine shared prefix; arbitrary-D obstruction remains. -/
theorem shared_witness :
    mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      if Round142.PreAny (Round139.cache (eval base Round144.Shared.ask).1)
        Round144.Shared.modes Round144.Shared.shared base (Round141.extend false u)
        Round144.Shared.ask (fun _ => none) 0 then (1:ℚ) else 0)) = 1 ∧
    mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      if Bad Round144.Shared.modes Round144.Shared.shared base (Round141.extend false u)
        Round144.Shared.ask Round144.Shared.ask then (1:ℚ) else 0)) = 0 := by
  constructor <;> simp [Bad,Alias,PreAny,event,Round142.PreAny,Round142.event,
    Round144.Shared.modes,Round144.Shared.shared,Round144.Shared.ask,
    Round139.cache,eval,put,mean_const]
theorem shared_interpreters (base : Unit → Bool) (u : Nat → Bool) :
    let d := Round139.cache (eval base Round144.Shared.ask).1
    cached Round144.Shared.modes Round144.Shared.shared base d u Round144.Shared.ask
      (fun _ => none) 0 =
    fresh Round144.Shared.modes Round144.Shared.shared base d u Round144.Shared.ask
      (fun _ => none) 0 := (Round144.Shared.genuine_prefix_point base u).2.2.1
-- The unchanged arbitrary-prefix obstruction is cited in the record;
-- its source and receipt remain the accepted round144 artifacts.

theorem round140_collision :
    Alias (fun _ => .renew) Round140.shared Round140.H (Round140.tape 0)
      Round140.honest (fun _ => none) 0 := Round144.round140_collision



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
#print axioms shared_witness
#print axioms shared_interpreters
#print axioms round140_collision
#print axioms Round144.round143_violators
end AspisRR.Round145.Evidence
