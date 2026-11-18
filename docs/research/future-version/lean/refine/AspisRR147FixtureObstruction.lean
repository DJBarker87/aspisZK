import AspisRR147Actual
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round147.Original
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open Round146 (Code Mode)
attribute [local instance] Classical.propDecidable
abbrev A := Fin 8
abbrev I := (Fin 2) ⊕ ((Fin 3 × A) ⊕ (A ⊕ (A × A)))
abbrev Pi := A × A × A
def source (t : Fin 3) (s : A) : I := .inr (.inl (t,s))
def leaf (l : A) : I := .inr (.inr (.inl l))
def parent (a b : A) : I := .inr (.inr (.inr (a,b)))
def shared (i : I) : Prop := i = .inl 0
def lastMode (a : A) : Mode := if a = 0 then .cache else .memo
def tail (s l a root : A) : Code I A Pi :=
  .ask .memo (source 2 s) (fun _ =>
    .ask (lastMode l) (source 2 s) (fun _ => .done (l,a,root)))
def honest (c : Unit → A) : Code I A Pi :=
  .ask .renew (.inl 0) (fun _ =>
    .ask .renew (source 0 (c ())) (fun l0 =>
    .ask .renew (source 1 (c ())) (fun l1 =>
    .ask .renew (leaf l0) (fun a =>
    .ask .renew (leaf l1) (fun b =>
    .ask .cache (leaf l0) (fun _ =>
    .ask .renew (parent a b) (fun root => tail (c ()) l0 a root)))))))
def pre : Program I A (A × A × A) :=
  .ask (.inl 0) (fun s => .ask (.inl 1) (fun a =>
    .ask (leaf a) (fun b => .done (s,a,b))))
def post (_ : Option Pi) (_ : A × A × A) : Program I A A :=
  .ask (source 0 0) (fun a => .done a)
def det (pi : Option Pi) (i : I) : Option A :=
  match pi with
  | none => none
  | some x => if i = leaf x.1 then some x.2.1 else none

theorem run_formula (h : I → A) (s : A) (u : Nat → A) :
    run shared h u (honest (fun _ => s)) =
      ([(.inl 0,h (.inl 0)),(source 0 s,u 1),(source 1 s,u 2),
        (leaf (u 1),u 3),(leaf (u 2),u 4),(leaf (u 1),if u 1 = u 2 then u 4 else u 3),
        (parent (u 3) (u 4),u 6),(source 2 s,u 7),(source 2 s,u 7)],
        some (u 1,u 3,u 6)) := by
  by_cases hc : u 1 = u 2 <;> by_cases hu : u 1 = 0 <;>
    simp [run,Round146.direct_fresh,Round146.run,honest,tail,lastMode,hu,hc,
      shared,source,leaf,parent,put]
  all_goals split_ifs <;> simp_all

theorem trace_formula (h : I → A) (s : A) (u : Nat → A) :
    trace shared h u (honest (fun _ => s)) (fun _ => none) 0 =
      [(.renew,false),(.renew,true),(.renew,true),(.renew,true),(.renew,true),
        (.cache,false),(.renew,true),(.memo,true),(lastMode (u 1),false)] := by
  by_cases hc : u 1 = u 2 <;> by_cases hu : u 1 = 0 <;>
    simp [trace,honest,tail,lastMode,hu,hc,shared,source,leaf,parent,put]
  all_goals split_ifs <;> simp_all

theorem valid (s : A) : Round146.Valid (honest (fun _ => s)) (fun _ => False) := by
  simp [Round146.Valid,Round146.Core.Valid,Round146.lower,honest,tail,lastMode,source,leaf,parent]
  intro l0 l1 a b root
  by_cases h : l0 = 0 <;> simp [h,Round146.lower,Round146.Core.Valid]
theorem bounded (s : A) : Round146.Bounded 9 (honest (fun _ => s)) := by
  simp [Round146.Bounded,Round146.Core.Bounded,Round146.lower,honest,tail,lastMode,source,leaf,parent]
  intro l0 l1 a b root
  by_cases h : l0 = 0 <;> simp [h,Round146.lower,Round146.Core.Bounded]

def coins : Set Unit := Set.univ
def slots : Set Nat := {2,4}

/-- The literal round146 publication and the natural round141 carriers do
NOT satisfy the requested non-carrier logged-answer clause: slot5 is a
CACHE hit, and therefore cannot itself be designated a carrier. -/
theorem not_address_only : ¬AddressOnly coins slots shared (fun _ => (0:A)) honest := by
  let u : Nat → A := fun j => if j = 4 then 1 else 0
  let v : Nat → A := fun j => if j = 2 then 1 else u j
  have rest : Round141.SameRest coins slots (fun _ : Unit => (0:A)) (fun _ => 0) u v := by
    refine ⟨by simp [coins],?_⟩
    intro j hj
    have h2 : j ≠ 2 := by intro e; subst j; simp [slots] at hj
    simp [v,h2]
  intro ao
  have ans := (ao.1 (fun _ => 0) (fun _ => 0) u v rest).2.2.2.1 5 (by simp [slots])
  norm_num [run_formula,u,v] at ans

theorem cache_leak_mass :
    mean (fun x : A => if
      ((run shared (fun _ => 0) (fun j => if j = 2 then x else if j = 4 then 1 else 0)
        (honest (fun _ => 0))).1[5]?).map Prod.snd ≠ some 0 then (1:ℚ) else 0) = 1/8 := by
  norm_num [run_formula,mean,Fin.sum_univ_succ]

theorem coverage (h : I → A) (s : A) : Coverage shared det (honest (fun _ => s)) h := by
  intro u
  change (∀ i a, det (run shared h u (honest (fun _ => s))).2 i = some a → _) ∧ _
  have f : ∀ i a, det (run shared h u (honest (fun _ => s))).2 i = some a →
      ¬shared i ∧ (i,a) ∈ (run shared h u (honest (fun _ => s))).1 := by
    intro i a hd
    simp only [run_formula,det] at hd
    split_ifs at hd with hi
    · have ha := Option.some.inj hd
      subst i; subst a
      simp [run_formula,shared,leaf]
  refine ⟨f,?_⟩
  intro i
  constructor
  · intro hs
    cases hd : det (run shared h u (honest (fun _ => s))).2 i with
    | none => simp [hd] at hs
    | some a => exact ⟨a,rfl,(f i a hd).2⟩
  · rintro ⟨a,ha,_⟩; simp [ha]

def windows : I → List A
  | .inl _ => []
  | .inr (.inl (_,s)) => [s]
  | .inr (.inr (.inl l)) => [l]
  | .inr (.inr (.inr (a,b))) => [a,b]
def fullTape (rest : Fin 7 → A) (v : Fin 3 → A) : Fin 9 → A :=
  ![rest 0,rest 1,v 1,rest 2,v 2,rest 3,rest 4,rest 5,rest 6]
def tape (rest : Fin 7 → A) (v : Fin 3 → A) := Round141.extend (0:A) (fullTape rest v)

theorem rest_product (rest : Fin 7 → A) (v w : Fin 3 → A) :
    Round141.SameRest coins slots (fun _ : Unit => v 0) (fun _ => w 0) (tape rest v) (tape rest w) := by
  constructor
  · simp [coins]
  · intro j hj
    match j with
    | 0 | 1 | 3 | 5 | 6 | 7 | 8 => rfl
    | 2 | 4 => simp [slots] at hj
    | n+9 => simp [tape,Round141.extend]

theorem window_map (h : I → A) (rest : Fin 7 → A) (v : Fin 3 → A) (i : I)
    (hi : Round139.Hidden shared det (run shared h (tape rest v) (honest (fun _ => v 0))).2
      (Round139.freshCache shared (run shared h (tape rest v) (honest (fun _ => v 0))).1) i) :
    ∃ k, v k ∈ windows i := by
  obtain ⟨ns,hc,hd⟩ := hi
  have read : ∃ a, (i,a) ∈ (run shared h (tape rest v) (honest (fun _ => v 0))).1 := by
    apply (cache_domain _ i).mp
    simpa [Round139.freshCache,ns] using hc
  obtain ⟨a,read⟩ := read
  have ne : i ≠ leaf ((tape rest v) 1) := by
    intro e; simp [run_formula,det,e] at hd
  simp only [run_formula,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at read
  rcases read with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ |
    ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact False.elim (ns rfl)
  · exact ⟨0,by simp [windows,source]⟩
  · exact ⟨0,by simp [windows,source]⟩
  · exact False.elim (ne rfl)
  · exact ⟨1,by simp [windows,leaf,tape,fullTape,Round141.extend]⟩
  · exact False.elim (ne rfl)
  · exact ⟨2,by simp [windows,parent,tape,fullTape,Round141.extend]⟩
  · exact ⟨0,by simp [windows,source]⟩
  · exact ⟨0,by simp [windows,source]⟩

theorem budget (h : I → A) (s : A) (u : Nat → A) :
    ((eval (Round139.programmed det (run shared h u (honest (fun _ => s))).2 h)
      (post (run shared h u (honest (fun _ => s))).2 (eval h pre).2)).1.flatMap
        (fun r => windows r.1)).length ≤ 1 := by
  simp [post,eval,source,windows]

#print axioms run_formula
#print axioms trace_formula
#print axioms valid
#print axioms bounded
#print axioms not_address_only
#print axioms cache_leak_mass
#print axioms coverage
#print axioms rest_product
#print axioms window_map
#print axioms budget
end AspisRR.Round147.Original
