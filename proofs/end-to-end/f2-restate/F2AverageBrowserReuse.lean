import F2AverageBrowserCampaign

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

open Checked (Job)

def Reused (c : Note) (j : Job) :=
  j.change = opening c ∧ j.recipient = none ∧ (Checked.fields j.q.request).change = cm c

theorem hit_reached (n : Nat) (x : Sample) (a : Account) (ns : String) (input c : Note)
    (f : Resolve) (e : Checked.Event) (h : (after n x).cache (index ns input) = some c)
    (he : (step (.withdrawal a ns input c.value.val) f
      (after n x).cache (after n x).raw).report.event = some e) :
    let s := after n x
    let z := step (.withdrawal a ns input c.value.val) f s.cache s.raw
    z.report.attempts = [] ∧ z.cache = s.cache ∧ Reused c e.job ∧
      e.result = (Checked.cursor e.job (Checked.snapshot e.job) s.raw).1 ∧
      z.raw = (Checked.cursor e.job (Checked.snapshot e.job) s.raw).2 ∧
      (x.initial (index ns input) = some c ∨
        ∃ r ∈ s.past, wrote r (index ns input) c ∧
          (Checked.fields e.job.q.request).change = F2Fac.wordsOf c.commitment) := by
  intro s z
  let p := withdraw a ns input c.value.val s.cache ⟨[],s.raw⟩
  have hp : p = ⟨.ok ⟨input,none,c⟩,⟨[],s.raw⟩,s.cache⟩ :=
    hit _ _ _ _ _ _ _ h rfl
  obtain ⟨y,b,hy,_,hj,hr,ht⟩ := reaches f p e he
  rw [hp] at hy
  cases hy
  obtain ⟨hc,hrc,hcm,_⟩ := source _ _ _ hj
  have hn : p.state.raw = s.raw := by rw [hp]
  rw [hn] at hr ht
  refine ⟨congrArg (fun w : Prepared => w.state.log) hp,
    congrArg Prepared.cache hp,⟨hc,hrc,hcm⟩,hr,ht,?_⟩
  rcases (at_prefix n x).2 _ _ h with hi|⟨r,hm,hw⟩
  · exact .inl hi
  · refine .inr ⟨r,hm,hw,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,hcom,_⟩ := hw
    exact hcm.trans (congrArg F2Fac.wordsOf hcom.symm)

open ManySpend.FiniteLaw ManySpend.PublicSampler HonestCall

theorem hit_mass (n : Nat) (raw : Law Sample) (a : Account) (ns : String)
    (input c : Note) (f : Resolve) (test : Sample → Step → Prop) :
    raw.mass (fun x =>
      let s := after n x
      s.cache (index ns input) = some c ∧
        test x (step (.withdrawal a ns input c.value.val) f s.cache s.raw)) =
    raw.mass (fun x =>
      let s := after n x
      let result := Except.ok (ε := BrowserNotesFailure Error) (Choice.mk input none c)
      let z := runSeal f ⟨result,⟨[],s.raw⟩,s.cache⟩
      s.cache (index ns input) = some c ∧
        test x ⟨⟨[],result,z.1⟩,s.cache,z.2⟩) := by
  apply HonestCall.Rev2.mass_congr_support
  intro x _
  dsimp only
  by_cases h : (after n x).cache (index ns input) = some c
  · simp only [step,prepare,hit a ns input c _ _ _ h rfl]
  · simp only [h,false_and]

#print axioms hit_reached
#print axioms hit_mass
end AspisE2E.F2Average.Browser
