import AspisRR147Hit
import AspisRR141Violators
import AspisRR146Diagnostics

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round147.Violators
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

/-- Exact old-program embedding, including the successful publication tag. -/
theorem renew_run {I A O : Type} [DecidableEq I] (S : I → Prop) (H : I → A)
    (u : Nat → A) (p : Program I A O) :
    run S H u (Round146.fixed (fun _ => .renew) p 0) =
      ((Round139.fresh S H u p 0).1,some (Round139.fresh S H u p 0).2) := by
  simpa only [run,Round146.fresh,Round146.emptyCode,Round146.fixed_run] using
    Round142.renew_only S H (fun _ => none) (fun _ => none) u p 0

abbrev A := Fin 8
def S (_ : Nat) : Prop := False
def H (_ : Nat) : A := 0
def unread : Round146.Code Nat A Unit := .done ()
def unreadDet (_ : Option Unit) (i : Nat) : Option A := if i = 1 then some 1 else none
def query : Program Nat A A := .ask 1 (fun a => .done a)

theorem unread_coverage : ¬Coverage S unreadDet unread H := by
  intro h
  have r := ((h (fun _ => 0)).1 1 1 (by simp [unreadDet,Round146.fresh,Round146.Core.fresh,Round146.Core.run,Round146.lower,unread])).2
  simp [Round146.fresh,Round146.Core.fresh,Round146.Core.run,Round146.lower,unread] at r

theorem unread_mass : mean (fun _ : Fin 1 → A =>
    if eval H query ≠ eval (Round139.programmed unreadDet (some ()) H) query
    then (1:ℚ) else 0) = 1 := by
  norm_num [eval,H,query,Round139.programmed,unreadDet,mean_const]

/-- A first CACHE attempts a name but logs no actual read. Naming it in det
is therefore excluded by Coverage; it is not a new cache exception. -/
def cacheOnly : Round146.Code Nat A Unit := .ask .cache 1 (fun _ => .done ())
theorem cache_only : ¬Coverage S unreadDet cacheOnly H ∧
    mean (fun u : Fin 1 → A => if eval H query ≠
      eval (Round139.programmed unreadDet (run S H (Round141.extend 0 u) cacheOnly).2 H) query
      then (1:ℚ) else 0) = 1 := by
  constructor
  · intro h
    have r := ((h (fun _ => 0)).1 1 1 (by simp [unreadDet])).2
    simp [cacheOnly,Round146.fresh,Round146.Core.fresh,Round146.Core.run,Round146.lower] at r
  · norm_num [run,cacheOnly,Round146.fresh,Round146.Core.fresh,Round146.Core.run,Round146.lower,
      eval,H,query,Round139.programmed,unreadDet,mean_const]

/-- Literal round141 public-source violator, now a moded run. -/
def publicSource := Round146.fixed (fun _ => .renew) Round141.Violators.publicSource 0

theorem public_map : ¬∀ v : Fin 1 → A,
    Round139.Hidden S (fun (_ : Option Unit) (_ : Nat) => none)
      (run S H (fun _ => v 0) publicSource).2
      (Round139.freshCache S (run S H (fun _ => v 0) publicSource).1) 10 →
    ∃ k, v k ∈ Round141.Violators.publicWindows 10 := by
  intro h
  have bad := h (fun _ => 1) (by
    norm_num [publicSource,renew_run,Round139.fresh,Round141.Violators.publicSource,
      Round139.Hidden,S,Round139.freshCache,Round139.cache,put])
  norm_num [Round141.Violators.publicWindows] at bad

theorem public_mass : mean (fun v : Fin 1 → A =>
    if Round139.touched (Round139.Hidden S (fun (_ : Option Unit) (_ : Nat) => none)
        (run S H (fun _ => v 0) publicSource).2
        (Round139.freshCache S (run S H (fun _ => v 0) publicSource).1))
      H Round141.Violators.publicSuffix then (1:ℚ) else 0) = 1 ∧
    (1:ℚ) > 1/(8-1) := by
  norm_num [publicSource,renew_run,Round139.fresh,Round141.Violators.publicSource,
    Round141.Violators.publicSuffix,Round139.touched,Round139.Hidden,S,Round139.freshCache,Round139.cache,put,mean_const]

/-- Literal publishing violator: the publication conjunct already fails. -/
def publishing := Round146.fixed (fun _ => .renew) Round140.publishesLabel 0

theorem publishing_ao : ¬AddressOnly (Set.univ : Set Unit) ({1} : Set Nat)
    Round140.shared Round140.H (fun _ : Unit → Round140.A => publishing) := by
  intro h
  have hr : Round141.SameRest (Set.univ : Set Unit) ({1} : Set Nat)
      (fun _ => (0:Round140.A)) (fun _ => (0:Round140.A))
      (Round140.tape 0) (Round140.tape 1) := by
    refine ⟨by simp,?_⟩
    intro j hj
    exact Round140.tapes_same_rest 0 1 j (by simpa using hj)
  have eq := (h.1 _ _ _ _ hr).1
  norm_num [publishing,renew_run,Round140.publishesLabel,Round139.fresh,Round140.shared,Round140.tape] at eq

theorem publishing_mass : mean (fun u : Fin 3 → Round140.A =>
    let r := run Round140.shared Round140.H (Round141.extend 0 u) publishing
    if Round139.touched (Round139.Hidden Round140.shared (fun (_ : Option Round140.Pi) (_ : Nat) => none)
      r.2 (Round139.freshCache Round140.shared r.1)) Round140.H
      (.ask (r.2.getD (0,0,0)).1.val (fun a => .done a)) then (1:ℚ) else 0) = 1 ∧
    (1:ℚ) > 1/3 := by
  norm_num [publishing,renew_run,Round140.publishesLabel,Round139.fresh,
    Round140.shared,Round139.Hidden,Round139.freshCache,Round139.cache,put,Round139.touched,mean_const]

/-- A carrier coin selects CACHE versus MEMO on a prior read and is also
published. Both the original-mode and publication conjuncts fail. Merely
changing modes with a fixed publication cannot defeat programmed blindness. -/
def modeProgram (c : Unit → A) : Round146.Code A A A :=
  .ask .renew (c ()) (fun _ =>
    .ask (if c () = 0 then .cache else .memo) (c ()) (fun _ => .done (c ())))
def modePost (pi : Option A) : Program A A A := .ask (pi.getD 0) (fun a => .done a)
def modeShared (_ : A) : Prop := False
def modeH (_ : A) : A := 0

theorem mode_ao : ¬AddressOnly (Set.univ : Set Unit) (∅ : Set Nat) modeShared modeH modeProgram := by
  intro h
  have eq := (h.1 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) ⟨by simp,by simp⟩).1
  norm_num [run,Round146.direct_fresh,Round146.run,modeProgram,modeShared,put] at eq

theorem mode_sequence :
    (trace modeShared modeH (fun _ => 0) (modeProgram (fun _ => 0)) (fun _ => none) 0).map Prod.fst =
      [.renew,.cache] ∧
    (trace modeShared modeH (fun _ => 0) (modeProgram (fun _ => 1)) (fun _ => none) 0).map Prod.fst =
      [.renew,.memo] := by simp [trace,modeProgram,modeShared,put]

theorem mode_mass : mean (fun s : A =>
    let r := run modeShared modeH (fun _ => 0) (modeProgram (fun _ => s))
    if Round139.touched (Round139.Hidden modeShared (fun (_ : Option A) (_ : A) => none)
      r.2 (Round139.freshCache modeShared r.1)) modeH (modePost r.2) then (1:ℚ) else 0) = 1 ∧
    (1:ℚ) > (1:ℚ)*1/(Fintype.card A-(1:ℚ)) := by
  have point (s : A) : (let r := run modeShared modeH (fun _ => 0) (modeProgram (fun _ => s))
    if Round139.touched (Round139.Hidden modeShared (fun (_ : Option A) (_ : A) => none)
      r.2 (Round139.freshCache modeShared r.1)) modeH (modePost r.2) then (1:ℚ) else 0) = 1 := by
    by_cases hs : s = 0 <;> simp [run,Round146.direct_fresh,Round146.run,modeProgram,modeShared,
      hs,put,Round139.touched,modePost,Round139.Hidden,Round139.freshCache,Round139.cache]
  simp only [point,mean_const]
  norm_num

/-- The mode/publication violator has real own hits and a one-window map;
the failure is not an invalid CACHE or an omitted address carrier. -/
theorem mode_other_premises (s : A) :
    Round146.Valid (modeProgram (fun _ => s)) (fun _ => False) ∧
    Round146.Bounded 2 (modeProgram (fun _ => s)) ∧
    (∀ u i, Round139.Hidden modeShared (fun (_ : Option A) (_ : A) => none)
      (run modeShared modeH u (modeProgram (fun _ => s))).2
      (Round139.freshCache modeShared (run modeShared modeH u (modeProgram (fun _ => s))).1) i → s ∈ [i]) ∧
    (∀ u, ((eval modeH (modePost (run modeShared modeH u (modeProgram (fun _ => s))).2)).1.flatMap
      (fun r => [r.1])).length ≤ 1) := by
  by_cases hs : s = 0 <;>
    simp [Round146.Valid,Round146.Core.Valid,Round146.Bounded,Round146.Core.Bounded,
      Round146.lower,run,Round146.direct_fresh,Round146.run,modeProgram,modeShared,modeH,
      hs,put,Round139.Hidden,Round139.freshCache,Round139.cache,modePost,eval,eq_comm]
  all_goals
    intro u i hi
    by_contra hn
    simp [hn,Ne.symm hn] at hi

/-- Re-check final definitions by application to already compiled witnesses. -/
theorem collision : Round146.Alias Round140.shared Round140.H (Round140.tape 0)
    (Round146.fixed (fun _ => .renew) Round140.honest 0) := Round146.Diagnostics.round140_collision

theorem shared_bad_zero :
    mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      Round146.score (fun v => Round146.Bad Round144.Shared.shared base (Round141.extend false v)
        Round144.Shared.ask (Round146.fixed Round144.Shared.modes Round144.Shared.ask 0)) u)) = 0 :=
  Round146.Diagnostics.shared_witness.2

#print axioms renew_run
#print axioms unread_coverage
#print axioms unread_mass
#print axioms cache_only
#print axioms public_map
#print axioms public_mass
#print axioms publishing_ao
#print axioms publishing_mass
#print axioms mode_ao
#print axioms mode_sequence
#print axioms mode_mass
#print axioms mode_other_premises
#print axioms collision
#print axioms shared_bad_zero
end AspisRR.Round147.Violators
