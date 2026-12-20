import F2AverageBrowserDraw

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

structure Attempt where
  call : CallerNote
  cells : Tape
  queries : List PState
  result : Except Error Note

structure State where
  log : List Attempt
  raw : Tape

def generate (a : Account) (c : CallerNote) (s : State) : Except Error Note × State :=
  let d := draw a c (s.raw.map word)
  let k := s.raw.length - d.rest.length
  (d.result,⟨s.log ++ [⟨c,s.raw.take k,d.queries,d.result⟩],s.raw.drop k⟩)

def tape (s : State) := s.log.flatMap Attempt.cells ++ s.raw

theorem conserved (a : Account) (c : CallerNote) (s : State) :
    tape (generate a c s).2 = tape s := by
  simp only [generate,tape,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc,List.take_append_drop]

theorem residual (a : Account) (c : CallerNote) (s : State) :
    (generate a c s).2.raw.map word = (draw a c (s.raw.map word)).rest := by
  let d := draw a c (s.raw.map word)
  obtain ⟨pre,hp⟩ := (draw_valid a c (s.raw.map word)).1
  change pre ++ d.rest = s.raw.map word at hp
  have hl : s.raw.length - d.rest.length = pre.length := by
    have he := congrArg List.length hp
    rw [List.length_append,List.length_map] at he
    omega
  change (s.raw.drop (s.raw.length - d.rest.length)).map word = d.rest
  rw [hl,List.map_drop,← hp,List.drop_left]

theorem cost (a : Account) (c : CallerNote) (s t : State) (x : Note)
    (h : generate a c s = (.ok x,t)) :
    x.value.val = c.value ∧ x.commitment 7 ≠ 0 ∧
    t.raw.length + (if c.mode = .nativeOutputKey then 16 else 8) ≤ s.raw.length := by
  obtain ⟨h₁,_⟩ := Prod.mk.inj h
  have hv := (draw_valid a c (s.raw.map word)).2.2 x h₁
  have he : t.raw.map word = (draw a c (s.raw.map word)).rest := by
    have hr := residual a c s
    rw [h] at hr
    exact hr
  rw [← he,List.length_map,List.length_map] at hv
  exact hv

theorem plan_conserved (a : Account) (cs : List CallerNote) (s : State) :
    tape (runCallerNotes (generate a) cs s).state = tape s ∧
    (runCallerNotes (generate a) cs s).state.log.map Attempt.call =
      s.log.map Attempt.call ++ (runCallerNotes (generate a) cs s).attempted := by
  induction cs generalizing s with
  | nil => simp [runCallerNotes]
  | cons c cs ih =>
    have he : (generate a c s).2.log.map Attempt.call = s.log.map Attempt.call ++ [c] := by
      simp [generate]
    have ht := conserved a c s
    cases hg : generate a c s with
    | mk out next =>
      rw [hg] at he ht
      cases out with
      | error => simp only [runCallerNotes,hg]; exact ⟨ht,he⟩
      | ok x =>
        obtain ⟨hh,hl⟩ := ih next
        simp only [runCallerNotes,hg]
        exact ⟨hh.trans ht,by simp only [hl,show next.log.map Attempt.call = _ from he,
          List.append_assoc,List.singleton_append]⟩

#print axioms conserved
#print axioms residual
#print axioms cost
#print axioms plan_conserved
end AspisE2E.F2Average.Browser
