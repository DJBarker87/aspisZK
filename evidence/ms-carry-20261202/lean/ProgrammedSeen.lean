import ProgrammedCampaignSplice

/-! The exact public observation of one interface call, including bottom,
withheld delivery and failure of the public policy check. No acceptance or
exposure premise is used, and no concrete native program is reduced. -/
set_option autoImplicit false
namespace ManySpend.CallSeen
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

theorem visible_append (l m : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) :
    visible (l ++ m) = visible l ++ visible m := List.filterMap_append

theorem visible_cons (e : Entry Public Request Publication Q A Ctx)
    (l : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) :
    visible (e :: l) = (visibleEntry e).toList ++ visible l := by
  cases h : visibleEntry e <;> simp [visible, List.filterMap_cons, h]

theorem visible_nil : visible ([] : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) = [] := rfl

theorem plift_visible {R : Type} (origin : Origin)
    (hidden : ∀ q a, visibleEntry (Entry.read origin q a : Entry Public Request Publication Q A Ctx) = none)
    (H : Q → A) (p : Program Q A R) :
    ∀ s, visible (entries ((plift origin p : PTrace Public Request Publication Q A Ctx R).runFrom H s).journal) = [] := by
  induction p with
  | done r => intro s; rfl
  | ask q next ih =>
    intro s
    cases hp : findPatch s.patches q <;>
      simp only [plift, lift, embed, PTrace.runFrom, hp, entries_inl, entries_append,
        visible_append, visible, List.filterMap_cons, hidden, List.nil_append, List.filterMap_nil,
        entries_inr, entries_nil] <;>
      exact ih _ _

theorem embedded_phase_visible {S M : Type}
    (F : Phases Public Request Publication Q A Ctx S Seed M)
    (so co : Origin)
    (hs : ∀ q a, visibleEntry (Entry.read so q a : Entry Public Request Publication Q A Ctx) = none)
    (hc : ∀ q a, visibleEntry (Entry.read co q a : Entry Public Request Publication Q A Ctx) = none)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (st : S) (sc cc : Seed)
    (H : Q → A) (s : OracleState Q A) :
    visible (entries ((embed (phaseCall F so co i c r x st sc cc)).runFrom H s).journal) = [] := by
  have h1 := plift_visible (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) so hs H (F.sampler i c r x st sc) s
  simp only [plift] at h1
  simp only [phaseCall, embed, embed_bind, PTrace.runFrom, runFrom_bind, entries_inl,
    entries_append, visible_append, visible_cons, visibleEntry, Option.toList, List.nil_append, h1]
  exact plift_visible co hc H _ _

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem simPhase_visible (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore)
    (sc cc : Seed) (H : Q → A) (s : OracleState Q A) :
    visible (entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal) = [] := by
  have h1 := plift_visible (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) (.simulator i .sampler) (fun _ _ => rfl) H
    (RP.simulateP.sampler i c r x ss sc) s
  simp only [simPhaseCall, PTrace.runFrom, runFrom_bind, entries_inl,
    entries_append, visible_append, visible_cons, visibleEntry, Option.toList, List.nil_append, h1]
  simp only [entries_map_inr, entries_nil, visible_nil, List.nil_append, List.append_nil]
  exact plift_visible (.simulator i .code) (fun _ _ => rfl) H _ _

/-- Internal reads and checked/start marks reveal no extra Seen value.
The request itself remains public whether it passes policy or not. -/
theorem checked_visible (world : World) (d : Draw Secrets Q A Seed) (i : Nat)
    (c : Ctx) (r : Request) (st : Store) (ss : SimStore) (H : Q → A) (s : OracleState Q A) :
    visible (entries ((pcheckedCall RP world d i c r st ss).runFrom H s).journal) = [.called r] := by
  cases world with
  | real =>
    simp only [pcheckedCall, checkedCall]
    split <;>
      simp only [embed, embed_bind, PTrace.runFrom, runFrom_bind, entries_inl,
        entries_append, visible_append, visible_cons, visibleEntry, Option.toList,
        List.nil_append, entries_nil, visible_nil, List.append_nil]
    · have hp := embedded_phase_visible (RP.base.honest d.family) (.sampler i) (.code i)
        (fun _ _ => rfl) (fun _ _ => rfl) i c r (RP.base.publicOf d.family c r) st
        (d.samplerCoins i) (d.codeCoins i) H s
      rw [hp]
      rfl
  | simulated =>
    simp only [pcheckedCall]
    split <;>
      simp only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
        visible_append, visible_cons, visibleEntry, Option.toList, List.nil_append,
        entries_nil, visible_nil, List.append_nil]
    · rw [simPhase_visible]
      rfl

/-- Joint Seen mapping of an entire reached call and continuation. Bottom is
the reply `none`; withholding removes only the reply value, never the request
or execution of the continuation. -/
theorem call_visible (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (H : Q → A) (s : OracleState Q A) :
    let a := (pcheckedCall RP (mode i) d i c r st ss).runFrom H s
    let z := (pscheduled RP E mode d (next (if deliver then some a.result.1 else none))
      c a.result.2.1 a.result.2.2 (i+1) j o).runFrom H a.final
    pobservation ((pscheduled RP E mode d (.call r deliver next) c st ss i j o).runFrom H s) =
      (z.result.1, [.called r] ++ (if deliver then [.reply a.result.1] else []) ++ visible (entries z.journal)) := by
  dsimp only
  simp only [pscheduled, runFrom_bind, PTrace.runFrom, pobservation,
    entries_append, entries_inl, visible_append, checked_visible]
  cases deliver <;> simp only [visible, List.filterMap_cons, visibleEntry, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.cons_append, List.append_nil, List.append_assoc]

end ManySpend.CallSeen
#print axioms ManySpend.CallSeen.plift_visible
#print axioms ManySpend.CallSeen.embedded_phase_visible
#print axioms ManySpend.CallSeen.simPhase_visible
#print axioms ManySpend.CallSeen.checked_visible
#print axioms ManySpend.CallSeen.call_visible
