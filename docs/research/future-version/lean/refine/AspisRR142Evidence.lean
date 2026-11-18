import AspisRR142Suffix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round142.Evidence
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round141.Seeded
attribute [local instance] Classical.propDecidable

def modes (j : Nat) : Mode := if j = 4 then .cache else .renew

def honest (seed : A) : Program I A Pi :=
  .ask (source 0 seed) (fun l0 => .ask (source 1 seed) (fun l1 =>
    .ask (leaf l0) (fun a => .ask (leaf l1) (fun b =>
      .ask (leaf l0) (fun _ =>
        .ask (parent a b) (fun root => .done (l0,a,root)))))))

def tape (j : Nat) : A := if j = 1 then 1 else if j = 2 then 2 else
  if j = 3 then 3 else if j = 5 then 4 else 0

def D : Table I A := put (fun _ => none) (source 0 7) 6
def badD : Table I A := put D (source 0 0) 5

/-- The CACHE is always valid, even on the colliding tapes. -/
theorem never_error (s : A) (u : Nat → A) :
    (fresh modes shared H D u (honest s) (fun _ => none) 0).2 =
      some (u 0,u 2,u 5) := by
  by_cases h : u 0 = u 1 <;>
    simp [fresh,run,modes,shared,honest,put,source,leaf,parent,h]

/-- One witness of the WHOLE conjunction: nonempty retained prefix, valid
CACHE, no Alias, no PreAny, full-log equality, output and suffix equality. -/
theorem joint_satisfier :
    D (source 0 7) = some 6 ∧
    ¬Alias modes shared H tape (honest 0) (fun _ => none) 0 ∧
    ¬PreAny D modes shared H tape (honest 0) (fun _ => none) 0 ∧
    (fresh modes shared H D tape (honest 0) (fun _ => none) 0).2 = some (0,2,4) ∧
    cached modes shared H D tape (honest 0) (fun _ => none) 0 =
      fresh modes shared H D tape (honest 0) (fun _ => none) 0 ∧
    (∀ i, complete (replay D (cached modes shared H D tape (honest 0) (fun _ => none) 0).1) H i =
      if D i = none then complete (Round139.freshCache shared
        (fresh modes shared H D tape (honest 0) (fun _ => none) 0).1) H i
      else (D i).getD (H i)) := by
  have na : ¬Alias modes shared H tape (honest 0) (fun _ => none) 0 := by
    norm_num [Alias,event,modes,shared,honest,tape,put,source,leaf,parent]
  have np : ¬PreAny D modes shared H tape (honest 0) (fun _ => none) 0 := by
    norm_num [PreAny,event,modes,shared,honest,tape,D,put,source,leaf,parent]
  exact ⟨by simp [D,put],na,np,by simpa [tape] using never_error 0 tape,
    hop12_point modes shared H D tape (honest 0) na np,
    suffix_oracle modes shared H D tape (honest 0) na np⟩

/-- Same program/tape; only D1 changes. The first source's answer differs.
There is still no Alias, so PreAny is necessary. -/
theorem prefix_violator :
    PreAny badD modes shared H tape (honest 0) (fun _ => none) 0 ∧
    ¬Alias modes shared H tape (honest 0) (fun _ => none) 0 ∧
    cached modes shared H badD tape (honest 0) (fun _ => none) 0 ≠
      fresh modes shared H badD tape (honest 0) (fun _ => none) 0 := by
  refine ⟨?_,joint_satisfier.2.1,?_⟩
  · norm_num [PreAny,event,modes,shared,honest,tape,badD,D,put,source,leaf,parent]
  · intro h
    have first := congrArg (fun r : View I A (Option Pi) => r.1.head?) h
    norm_num [cached,fresh,run,modes,shared,honest,tape,badD,D,put,source,leaf,parent] at first

/-- A deliberate reread marked RENEW is Alias on EVERY tape. -/
def reread : Program Nat A Unit := .ask 9 (fun _ => .ask 9 (fun _ => .done ()))

theorem reread_alias (u : Nat → A) :
    Alias (fun _ => .renew) (fun _ : Nat => False) (fun _ => (0:A)) u reread (fun _ => none) 0 := by
  simp [Alias,event,reread,put]

theorem reread_mass :
    mean (fun u : Fin 2 → A => if Alias (fun _ => .renew)
      (fun _ : Nat => False) (fun _ => (0:A))
      (Round141.extend 0 u) reread (fun _ => none) 0 then (1:ℚ) else 0) = 1 := by
  simp [reread_alias,mean_const]

/-- A D1-only CACHE entry is a program error in BOTH interpreters. -/
theorem invalid_cache :
    cached (fun _ => .cache) shared H badD tape
      (.ask (source 0 0) (fun a => .done a)) (fun _ => none) 0 = ([],none) ∧
    fresh (fun _ => .cache) shared H badD tape
      (.ask (source 0 0) (fun a => .done a)) (fun _ => none) 0 = ([],none) := by
  constructor <;> rfl

/-- No single fixed schedule can choose slot1's mode from slot0's answer.
Such an answer-dependent mode proposal is rejected by this interface. -/
theorem adaptive_mode_rejected :
    ¬∃ m : Nat → Mode, ∀ a : Bool, m 1 = if a then .cache else .renew := by
  rintro ⟨m,hm⟩
  have h0 := hm false
  have h1 := hm true
  simp only [Bool.false_eq_true,ite_false,ite_true] at h0 h1
  rw [h0] at h1
  cases h1

/-- Round140's colliding leaf shape remains two RENEWs and Alias; CACHE
rereading that leaf later does not remove the renewal collision. -/
theorem collision_is_alias (s : A) :
    Alias modes shared H (Round141.Seeded.collisionTape 0)
      (honest s) (fun _ => none) 0 := by
  simp [Alias,event,modes,shared,honest,Round141.Seeded.collisionTape,put,source,leaf,parent]

/-- All old renew-only views are preserved, not just a fixture output. This
rewrites any round141 view predicate/test, including its Hit theorem. -/
theorem renew_predicate {J B Z : Type} [DecidableEq J]
    (S : J → Prop) (base : J → B) (D1 : Table J B) (u : Nat → B)
    (p : Program J B Z) (j : Nat) (test : View J B (Option Z) → Prop) :
    test (fresh (fun _ => .renew) S base D1 u p (fun _ => none) j) ↔
    test ((Round139.fresh S base u p j).1,some (Round139.fresh S base u p j).2) := by
  rw [renew_only]

/-- Reuse by application of the accepted round141 whole-premise theorem;
renew_only/renew_predicate transport every run occurring in it. -/
theorem round141_preserved :
    Round141.AddressOnly coins slots shared H Round141.Seeded.honest ∧
    (∀ s, Round141.Coverage shared det (Round141.Seeded.honest (fun _ => s)) H) ∧
    (mean (fun s : A => Round139.freshMean shared H
      (Round141.Seeded.honest (fun _ => s)) Round141.Seeded.hitScore) ≤ 3/7) :=
  ⟨Round141.Seeded.address_only,Round141.Seeded.coverage,Round141.Seeded.seeded_bound⟩

#print axioms never_error
#print axioms joint_satisfier
#print axioms prefix_violator
#print axioms reread_alias
#print axioms reread_mass
#print axioms invalid_cache
#print axioms adaptive_mode_rejected
#print axioms collision_is_alias
#print axioms renew_predicate
#print axioms round141_preserved
end AspisRR.Round142.Evidence
