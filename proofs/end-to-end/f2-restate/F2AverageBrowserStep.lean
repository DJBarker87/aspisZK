import F2AverageBrowserReceipt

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

theorem withdrawal_tape (a : Account) (ns : String) (input : Note) (v : Nat)
    (m : Cache) (s : State) :
    let p := withdraw a ns input v m s
    tape p.state = tape s ∧ p.state.log.map Attempt.call =
      s.log.map Attempt.call ++ browserWithdrawPlan ((m (index ns input)).map fun n => n.value.val) v := by
  by_cases hm : (m (index ns input)).map (fun c => c.value.val) = some v
  · obtain ⟨c,hc,hv⟩ := Option.map_eq_some_iff.mp hm
    rw [hit a ns input c v m s hc hv]
    simp only [hc,Option.map_some,hv,browserWithdraw_cached_plan,List.append_nil,and_self]
  · rw [miss a ns input v m s hm,browserWithdraw_fresh_plan _ v hm]
    have ht := conserved a (browserSelfNote .change v) s
    have hl : (generate a (browserSelfNote .change v) s).2.log.map Attempt.call =
        s.log.map Attempt.call ++ [browserSelfNote .change v] := by simp [generate]
    unfold withdraw.fresh
    cases hg : generate a (browserSelfNote .change v) s with
    | mk out t =>
      rw [hg] at ht hl
      cases out <;> exact ⟨ht,hl⟩

inductive Task where
  | payment (a : Account) (input : Note) (pay fee : Nat)
  | withdrawal (a : Account) (ns : String) (input : Note) (change : Nat)

def prepare (m : Cache) (s : State) : Task → Prepared
  | .payment a input pay fee => transfer a input pay fee m s
  | .withdrawal a ns input v => withdraw a ns input v m s

structure Report where
  attempts : List Attempt
  result : Except (BrowserNotesFailure Error) Choice
  event : Option Checked.Event

def used (r : Report) : Tape := r.attempts.flatMap Attempt.cells ++ reads r.event

structure Step where
  report : Report
  cache : Cache
  raw : Tape

def step (task : Task) (f : Resolve) (m : Cache) (raw : Tape) : Step :=
  let p := prepare m ⟨[],raw⟩ task
  let z := runSeal f p
  ⟨⟨p.state.log,p.result,z.1⟩,p.cache,z.2⟩

theorem step_exact (task : Task) (f : Resolve) (m : Cache) (raw : Tape) :
    let z := step task f m raw
    used z.report ++ z.raw = raw := by
  have he : tape (prepare m ⟨[],raw⟩ task).state = raw := by
    cases task with
    | payment => exact (keep _ _ _ _ _ _).2.1
    | withdrawal => exact (withdrawal_tape _ _ _ _ _ _).1
  simp only [step,used,List.append_assoc,seal_exact]
  exact he

theorem retry_step (a b : Account) (ns : String) (input next : Note) (v : Nat)
    (m : Cache) (raw : Tape) (f g : Resolve) (y : Choice)
    (h : (step (.withdrawal a ns input v) f m raw).report.result = .ok y)
    (hi : index ns next = index ns input) :
    let first := step (.withdrawal a ns input v) f m raw
    let second := step (.withdrawal b ns next v) g first.cache first.raw
    second.report.attempts = [] ∧ second.cache = first.cache ∧
      second.report.result = .ok ⟨next,none,y.change⟩ ∧
      reads second.report.event ++ second.raw = first.raw := by
  intro first second
  have hr := (retry a b ns input next v m ⟨[],raw⟩ ⟨[],first.raw⟩ y h hi).1
  have he : withdraw b ns next v first.cache ⟨[],first.raw⟩ =
      ⟨.ok ⟨next,none,y.change⟩,⟨[],first.raw⟩,first.cache⟩ := hr
  unfold second
  simp only [step,prepare,he]
  exact ⟨trivial,trivial,trivial,seal_exact _ _⟩

#print axioms withdrawal_tape
#print axioms step_exact
#print axioms retry_step
end AspisE2E.F2Average.Browser
