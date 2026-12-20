import F2AverageBrowserSource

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

open Checked (Event Job)
abbrev Resolve := Choice → Option Template

def resolve (f : Resolve) (p : Prepared) : Option Job :=
  match p.result with
  | .error _ => none
  | .ok y => (f y).bind (assemble y)

def runSeal (f : Resolve) (p : Prepared) : Option Event × Tape :=
  match resolve f p with
  | none => (none,p.state.raw)
  | some j =>
    let z := Checked.cursor j (Checked.snapshot j) p.state.raw
    (some ⟨j,z.1⟩,z.2)

def reads : Option Event → Tape
  | none => []
  | some e => e.result.2.map Prod.snd

theorem seal_exact (f : Resolve) (p : Prepared) :
    reads (runSeal f p).1 ++ (runSeal f p).2 = p.state.raw := by
  rw [runSeal]
  split
  · rfl
  · exact Checked.recover 2 _ _

theorem reaches (f : Resolve) (p : Prepared) (e : Event) (h : (runSeal f p).1 = some e) :
    ∃ y b, p.result = .ok y ∧ f y = some b ∧ assemble y b = some e.job ∧
      e.result = (Checked.cursor e.job (Checked.snapshot e.job) p.state.raw).1 ∧
      (runSeal f p).2 = (Checked.cursor e.job (Checked.snapshot e.job) p.state.raw).2 := by
  cases hz : resolve f p with
  | none => simp only [runSeal,hz] at h; contradiction
  | some j =>
    simp only [runSeal,hz] at h ⊢
    cases Option.some.inj h
    unfold resolve at hz
    split at hz
    · contradiction
    · rename_i y hy
      obtain ⟨b,hb,hj⟩ := Option.bind_eq_some_iff.mp hz
      exact ⟨y,b,hy,hb,hj,rfl,rfl⟩

theorem cached_seal (f : Resolve) (a : Account) (ns : String) (input c : Note)
    (m : Cache) (s : State) (hc : m (index ns input) = some c)
    (b : Template) (hb : f ⟨input,none,c⟩ = some b)
    (j : Job) (hj : assemble ⟨input,none,c⟩ b = some j) :
    let p := withdraw a ns input c.value.val m s
    let z := Checked.cursor j (Checked.snapshot j) s.raw
    p.state = s ∧ p.cache = m ∧ j.change = opening c ∧ j.recipient = none ∧
      runSeal f p = (some ⟨j,z.1⟩,z.2) := by
  rw [hit a ns input c _ m s hc rfl]
  obtain ⟨h₁,h₂,_⟩ := source _ _ _ hj
  refine ⟨rfl,rfl,h₁,h₂,?_⟩
  simp only [runSeal,resolve,hb,Option.bind_some,hj]

theorem transfer_seal (f : Resolve) (a : Account) (input : Note) (pay fee : Nat)
    (m : Cache) (s : State) (e : Event)
    (h : (runSeal f (transfer a input pay fee m s)).1 = some e) :
    let p := transfer a input pay fee m s
    (∃ k, input.key = some k ∧ matchesInput k input e.job.q.request) ∧
    p.state.raw.length + (if input.value.val-pay-fee = 0 then 32 else 24) ≤ s.raw.length ∧
    e.result = (Checked.cursor e.job (Checked.snapshot e.job) p.state.raw).1 ∧
    (runSeal f p).2 = (Checked.cursor e.job (Checked.snapshot e.job) p.state.raw).2 := by
  obtain ⟨y,b,hy,_,hj,hr,ht⟩ := reaches _ _ _ h
  obtain ⟨hi,_,_,_,_,_,_,_,_,_,_,hl⟩ := discarded _ _ _ _ _ _ _ hy
  obtain ⟨_,_,_,_,_,_,k,hk,_,hm⟩ := source _ _ _ hj
  rw [hi] at hk hm
  exact ⟨⟨k,hk,hm⟩,hl,hr,ht⟩

#print axioms seal_exact
#print axioms reaches
#print axioms cached_seal
#print axioms transfer_seal
end AspisE2E.F2Average.Browser
