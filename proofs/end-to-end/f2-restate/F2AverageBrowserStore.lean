import F2AverageBrowserQueries

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std
open IdealKeyRecovery ExtractorCost F2CountExt
open F2WitnessIdeal (run_bind qs_bind)
open R0P (poseidonPermutation)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] R0P.poseidonPermutation

def wrote (r : Report) (i : Index) (c : Note) :=
  ∃ ns input a, i = index ns input ∧ r.result = .ok ⟨input,none,c⟩ ∧
    r.attempts = [a] ∧ a.call = browserSelfNote .change c.value.val ∧
    a.result = .ok c ∧ recorded c a.queries

theorem cache_origin (a : Account) (ns : String) (input : Note) (v : Nat)
    (m : Cache) (raw : Tape) (f : Resolve) (i : Index) (c : Note) :
    let z := step (.withdrawal a ns input v) f m raw
    z.cache i = some c → m i = some c ∨ wrote z.report i c := by
  intro z
  by_cases hm : (m (index ns input)).map (fun c => c.value.val) = some v
  · obtain ⟨y,hc,hv⟩ := Option.map_eq_some_iff.mp hm
    simp only [z,step,prepare,hit a ns input y v m _ hc hv]
    exact Or.inl
  · simp only [z,step,prepare,miss a ns input v m _ hm,withdraw.fresh]
    cases hg : generate a (browserSelfNote .change v) ⟨[],raw⟩ with
    | mk out t =>
      cases out with
      | error => exact Or.inl
      | ok y =>
        by_cases hi : i = index ns input
        · subst i
          intro h
          change put m _ (some y) _ = some c at h
          simp only [put,ite_true,Option.some.injEq] at h
          subst c
          obtain ⟨hv,_⟩ := cost _ _ _ _ _ hg
          change y.value.val = v at hv
          obtain ⟨hy,ht⟩ := Prod.mk.inj hg
          have hq := draw_queries _ _ _ _ hy
          subst t
          refine .inr ⟨ns,input,_,rfl,rfl,rfl,?_,hy,hq⟩
          rw [hv]
        · exact fun h => .inl ((other m _ _ (some y) hi).symm.trans h)

def commit (task : Task) (z : Step) (ok : Bool) : Cache :=
  match task with
  | .payment .. => z.cache
  | .withdrawal _ ns input _ => settle z.cache ns input ok

theorem commit_origin (task : Task) (f : Resolve) (m : Cache) (raw : Tape)
    (ok : Bool) (i : Index) (c : Note) :
    let z := step task f m raw
    commit task z ok i = some c → m i = some c ∨ wrote z.report i c := by
  cases task with
  | payment => exact Or.inl
  | withdrawal a ns input v =>
    intro z h
    apply cache_origin a ns input v m raw f i c
    cases ok with
    | false => exact h
    | true =>
      by_cases hi : i = index ns input
      · simp only [commit,settle,ite_true,put,hi] at h
        contradiction
      · exact (other z.cache _ _ none hi).symm.trans h

#print axioms cache_origin
#print axioms commit_origin
end AspisE2E.F2Average.Browser
