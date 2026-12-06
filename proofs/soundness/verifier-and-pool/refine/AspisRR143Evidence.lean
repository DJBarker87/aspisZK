import AspisRR143Transfer
import AspisRR142Evidence

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round143.Evidence
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round142
open AspisRR.Round141.Seeded (A I Pi source leaf parent shared)
open AspisRR.Round142.Evidence (modes honest)
attribute [local instance] Classical.propDecidable

/-- An adaptive prefix: its second address is chosen by its first answer.
The entire pair of answers is retained. Its first address is an honest source. -/
def pre : Program I A (A × A) :=
  .ask (source 0 0) (fun a => .ask (leaf a) (fun b => .done (a,b)))

def post (_ : Option Pi) (_ : A × A) : Program I A A :=
  .ask (source 0 0) (fun a => .done a)

def E (r : CompleteView I A (A × A) Pi A) : Prop :=
  r.1.1.length = 2 ∧ r.2.1.1.length = 6 ∧ r.2.2.1.length = 1 ∧
    r.1.1.getLast? = some (leaf r.1.2.1,r.1.2.2) ∧
    r.2.1.2.map Prod.fst = some r.1.2.1 ∧
    r.2.2.2 = r.1.2.1 ∧
    r.2.2.1.head? = some (source 0 0,r.2.2.2)

theorem valid : Valid modes (honest 0) (fun _ => False) 0 := by
  simp [Valid,modes,honest]

theorem bounded : Round141.Bounded 6 (honest 0) := by
  simp [Round141.Bounded,honest]

theorem actual_point (h : I → A) : E (actual h pre (honest 0) post) := by
  simp [E,actual,pre,post,honest,eval]

/-- One real-shaped satisfier of the WHOLE conjunction: finite alphabet,
structural CACHE validity, bound, an adaptive prefix and nonempty suffix,
plus exact actual/cached masses for a complete-view test. -/
theorem joint_satisfier :
    Valid modes (honest 0) (fun _ => False) 0 ∧
    Round141.Bounded 6 (honest 0) ∧
    (∀ h, (eval h pre).1.length = 2 ∧ (eval h (post none (0,0))).1.length = 1) ∧
    mean (fun h => score E (actual h pre (honest 0) post)) = 1 ∧
    mean (fun h => mean (fun u : Fin 6 → A =>
      score E (cachedGame modes shared h (Round141.extend 0 u) pre (honest 0) post))) = 1 := by
  have ha : mean (fun h => score E (actual h pre (honest 0) post)) = 1 := by
    simp [score,actual_point,mean_const]
  refine ⟨valid,bounded,?_,ha,?_⟩
  · intro h; simp [pre,post,eval]
  · rw [← hop01 modes shared 0 6 pre (honest 0) post bounded valid]; exact ha

private theorem fresh_score (h : I → A) (u : Fin 6 → A) :
    score E (freshGame modes shared h (Round141.extend 0 u) pre (honest 0) post) =
      if u 0 = h (source 0 0) then 1 else 0 := by
  by_cases hu : u 0 = u 1 <;>
    simp [hu,score,E,freshGame,pre,post,eval,fresh,run,modes,honest,shared,
    Round139.cache,put,source,leaf,parent,Round141.extend] <;>
    split_ifs <;> simp_all

theorem bad_point (h : I → A) (u : Nat → A) :
    Bad modes shared h u pre (honest 0) := by
  apply Or.inr
  simp [PreAny,event,pre,eval,honest,modes,Round139.cache,put,source,leaf,parent]

private theorem uniform_atom (a : A) :
    mean (fun b : A => if b = a then (1:ℚ) else 0) = 1/8 := by
  simp [mean,Fintype.card_fin]

/-- Exact masses on the SAME joint satisfier: 1 <= 1/8 + 1 = 9/8.
PreAny is certain because the honest source was in the prefix. -/
theorem transfer_masses :
    mean (fun h => score E (actual h pre (honest 0) post)) = 1 ∧
    mean (fun h => mean (fun u : Fin 6 → A =>
      score E (freshGame modes shared h (Round141.extend 0 u) pre (honest 0) post))) = 1/8 ∧
    mean (fun h => mean (fun u : Fin 6 → A =>
      score (fun v => Bad modes shared h (Round141.extend 0 v) pre (honest 0)) u)) = 1 ∧
    (1:ℚ) ≤ 1/8 + 1 := by
  refine ⟨joint_satisfier.2.2.2.1,?_,?_,by norm_num⟩
  · simp_rw [fresh_score]
    have atom (h : I → A) : mean (fun u : Fin 6 → A =>
        if u 0 = h (source 0 0) then (1:ℚ) else 0) = 1/8 := by
      rw [AspisGeneric.mean_vector_succ]
      simp only [Fin.cons_zero,mean_const]
      exact uniform_atom _
    simp only [atom,mean_const]
  · simp [score,bad_point,mean_const]

/-- This is the actual instantiated corollary, as well as the exact masses. -/
theorem transfer_instance :
    mean (fun h => score E (actual h pre (honest 0) post)) ≤
      mean (fun h => mean (fun u : Fin 6 → A =>
        score E (freshGame modes shared h (Round141.extend 0 u) pre (honest 0) post))) +
      mean (fun h => mean (fun u : Fin 6 → A =>
        score (fun v => Bad modes shared h (Round141.extend 0 v) pre (honest 0)) u)) :=
  event_transfer modes shared 0 6 pre (honest 0) post bounded valid E

/-- One-bit one-read consistency diagnostic, the exact_hop_34_false shape:
retained baseline read=true and subsequent same read=false has mass zero;
an independent replacement oracle gives mass 1/4. -/
theorem independent_suffix_violator :
    mean (fun h : Unit → Bool =>
      if h () = true ∧ h () = false then (1:ℚ) else 0) = 0 ∧
    mean (fun h : Unit → Bool => mean (fun k : Unit → Bool =>
      if h () = true ∧ k () = false then (1:ℚ) else 0)) = 1/4 := by
  constructor
  · apply (mean_congr (fun h => ?_)).trans (mean_const 0)
    cases h () <;> simp
  · have bit_mean (f : Bool → ℚ) : mean (fun h : Unit → Bool => f (h ())) = mean f := by
      rw [resample_cell ()]
      simp only [Function.update_self,mean_const]
    calc
      _ = mean (fun h : Unit → Bool => mean (fun b : Bool =>
          if h () = true ∧ b = false then (1:ℚ) else 0)) :=
        mean_congr (fun h => bit_mean (fun b => if h () = true ∧ b = false then 1 else 0))
      _ = mean (fun a : Bool => mean (fun b : Bool =>
          if a = true ∧ b = false then (1:ℚ) else 0)) :=
        bit_mean (fun a => mean (fun b : Bool => if a = true ∧ b = false then 1 else 0))
      _ = 1/4 := by norm_num [mean,Fintype.sum_bool,Finset.filter_insert,Finset.filter_singleton]

/-- Dropping D1 on a prefix-address honest read destroys the exact law:
the actual answers always agree; independent tape answers agree with mass1/2. -/
theorem dropped_prefix_violator :
    mean (fun h : Unit → Bool => if h () = h () then (1:ℚ) else 0) = 1 ∧
    mean (fun h : Unit → Bool => mean (fun a : Bool =>
      if (Round142.cached (fun _ => .renew) (fun _ : Unit => False) h
        (fun _ => none) (fun _ => a)
        (.ask () (fun b => .done b)) (fun _ => none) 0).2 = some (h ())
      then (1:ℚ) else 0)) = 1/2 := by
  constructor
  · simp [mean_const]
  · have inner (h : Unit → Bool) : mean (fun a : Bool =>
        if (Round142.cached (fun _ => .renew) (fun _ : Unit => False) h
          (fun _ => none) (fun _ => a)
          (.ask () (fun b => .done b)) (fun _ => none) 0).2 = some (h ())
        then (1:ℚ) else 0) = 1/2 := by
      cases h () <;> norm_num [cached,run,mean,Fintype.sum_bool]
    simp [inner,mean_const]

/-- No observer coins occur in event_transfer. If a normalized additive error
1 is used after an unnormalized observer prefix of weight2, it becomes false.
The homogeneous weighted union inequality itself does not require sum=1. -/
theorem observer_weight_violator :
    (∑ _ : Unit, (2:ℚ)) = 2 ∧
    (∑ _ : Unit, (2:ℚ) * 1) = 2 ∧
    (∑ _ : Unit, (2:ℚ) * 0) = 0 ∧
    ¬ (∑ _ : Unit, (2:ℚ) * 1) ≤ (∑ _ : Unit, (2:ℚ) * 0) + 1 := by
  norm_num

#print axioms valid
#print axioms bounded
#print axioms actual_point
#print axioms joint_satisfier
#print axioms bad_point
#print axioms transfer_masses
#print axioms transfer_instance
#print axioms independent_suffix_violator
#print axioms dropped_prefix_violator
#print axioms observer_weight_violator
end AspisRR.Round143.Evidence
