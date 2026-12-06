import CampaignBound
import ProgrammedHybridCarrier

/-! A campaign monitor only truncates its trace. In particular its folded
base-oracle query carrier is contained in that of the original campaign,
including after submission inlining. No budget assumption is needed. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.Cover
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.FiniteTree ManySpend.CampaignBound
variable {Public Request Publication Q A Ctx R S : Type}

inductive TracePrefix : PTrace Public Request Publication Q A Ctx R →
    PTrace Public Request Publication Q A Ctx S → Prop
  | done (r : R) (U : PTrace Public Request Publication Q A Ctx S) : TracePrefix (.done r) U
  | read (o : Origin) (q : Q)
      (f : A → PTrace Public Request Publication Q A Ctx R)
      (g : A → PTrace Public Request Publication Q A Ctx S)
      (next : ∀ a, TracePrefix (f a) (g a)) : TracePrefix (.read o q f) (.read o q g)
  | mark (e : Event Public Request Publication Ctx)
      (T : PTrace Public Request Publication Q A Ctx R)
      (U : PTrace Public Request Publication Q A Ctx S)
      (next : TracePrefix T U) : TracePrefix (.mark e T) (.mark e U)
  | program (i : Nat) (points : Patch Q A)
      (T : PTrace Public Request Publication Q A Ctx R)
      (U : PTrace Public Request Publication Q A Ctx S)
      (next : TracePrefix T U) : TracePrefix (.program i points T) (.program i points U)

 theorem prefix_bind {Z : Type} (T : PTrace Public Request Publication Q A Ctx Z)
    (f : Z → PTrace Public Request Publication Q A Ctx R)
    (g : Z → PTrace Public Request Publication Q A Ctx S)
    (next : ∀ z, TracePrefix (f z) (g z)) : TracePrefix (T.bind f) (T.bind g) := by
  induction T with
  | done z => exact next z
  | read o q k ih => exact .read o q _ _ ih
  | mark e k ih => exact .mark e _ _ ih
  | program i p k ih => exact .program i p _ _ ih

 theorem addresses_map [Fintype A] (p : Program Q A R) (f : R → S) :
    addresses (p.bind (fun r => .done (f r))) = addresses p := by
  induction p with
  | done r => rfl
  | ask q next ih => simp only [Program.bind, addresses, ih]

 theorem prefix_addresses [DecidableEq Q] [Fintype A]
    {T : PTrace Public Request Publication Q A Ctx R}
    {U : PTrace Public Request Publication Q A Ctx S} (pre : TracePrefix T U) :
    ∀ s, addresses (fold T s) ⊆ addresses (fold U s) := by
  induction pre with
  | done r U => intro s; exact Finset.empty_subset _
  | read o q f g next ih =>
    intro s
    cases hp : findPatch s.patches q with
    | some p => simpa only [fold, hp, addresses_map] using ih p.1 {s with reads := (q,o)::s.reads}
    | none =>
      intro x hx
      simp only [fold, hp, addresses, addresses_map, Finset.mem_insert,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with h | ⟨a, ha⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ih a _ ha⟩
  | mark e T U next ih => intro s; simpa only [fold, addresses_map] using ih s
  | program i p T U next ih => intro s; simpa only [fold, addresses_map] using ih (install i p s).1

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (env : Environment Public Witness Publication Q A Ctx Seed)

 theorem monitor_trace_prefix (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s cc p c st ss i j o,
    TracePrefix (pscheduled RP env mode d (monitorC r s cc p C) c st ss i j o)
      (pscheduled RP env mode d C c st ss i j o) := by
  induction C with
  | stop b => intros; exact .done _ _
  | ask q next ih =>
    intro r s cc p c st ss i j o
    by_cases h : 1 ≤ r
    · simp only [monitorC, if_pos h, pscheduled]
      exact .read _ _ _ _ (fun a => ih a _ _ _ _ _ _ _ _ _ _)
    · simp only [monitorC, if_neg h, pscheduled]; exact .done _ _
  | call req del next ih =>
    intro r s cc p c st ss i j o
    by_cases h : 1 ≤ cc
    · simp only [monitorC, if_pos h, pscheduled]
      apply prefix_bind
      intro z
      exact .mark _ _ _ (ih _ _ _ _ _ _ _ _ _ _ _)
    · simp only [monitorC, if_neg h, pscheduled]; exact .done _ _
  | prove x w next ih =>
    intro r s cc p c st ss i j o
    by_cases h : 1 ≤ p
    · simp only [monitorC, if_pos h, pscheduled]
      apply prefix_bind
      intro z
      exact .mark _ _ _ (ih _ _ _ _ _ _ _ _ _ _ _)
    · simp only [monitorC, if_neg h, pscheduled]; exact .done _ _
  | submit code next ih =>
    intro r s cc p c st ss i j o
    by_cases h : 1 ≤ s
    · simp only [monitorC, if_pos h, pscheduled]
      apply prefix_bind
      intro z
      apply prefix_bind
      intro v
      exact .mark _ _ _ (ih _ _ _ _ _ _ _ _ _ _ _)
    · simp only [monitorC, if_neg h, pscheduled]; exact .done _ _
  | advance x next ih =>
    intro r s cc p c st ss i j o
    simp only [monitorC, pscheduled]
    exact .mark _ _ _ (ih _ _ _ _ _ _ _ _ _ _)

 theorem monitor_inline_addresses [DecidableEq Q] [Fintype A]
    (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (r s cc p : Nat) (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (os : OracleState Q A) :
    addresses (fold (pscheduled RP env mode d (monitorC r s cc p (ManySpend.CampaignBound.inline C)) c st ss i j o) os) ⊆
    addresses (fold (pscheduled RP env mode d C c st ss i j o) os) := by
  have h := prefix_addresses (monitor_trace_prefix RP env mode d (ManySpend.CampaignBound.inline C) r s cc p c st ss i j o) os
  rwa [pscheduled_inline] at h

end ManySpend.Cover
end
#print axioms ManySpend.Cover.prefix_addresses
#print axioms ManySpend.Cover.monitor_trace_prefix
#print axioms ManySpend.Cover.monitor_inline_addresses
