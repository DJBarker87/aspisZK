import F2AverageSourceCompiler

/-! Each outer input supplies a controller and an adaptive source request
function. Both act on the same chronological history. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Source
open Aeneas.Std PTOP.R2L F2Night F2Morning Live
open Native (Policy Receipt Tape)
open ManySpend.Multi (CompiledPayment)

structure Setup where
  H : List U8 → DeliveryDigest
  ctrl : Policy
  next : List Receipt → Option Input
  hist : List Receipt

variable (avail : Nat → Fin 16 → Bool) {n : Nat}

def proposal (s : Setup) : Propose := fun h => (s.next h).bind (compile avail)

structure Sample (n : Nat) where
  setup : Setup
  raw : Tape n

def log (x : Sample n) := output x.setup.H x.setup.ctrl (proposal avail x.setup)
  n x.setup.hist x.raw

def schedule (x : Sample n) := rows (log avail x)

theorem reached (s : Setup) (m : Nat) (hist : List Receipt) (raw : List RawFillCell) :
    let es := (walk s.ctrl (proposal avail s) m hist raw).1
    es.length ≤ m ∧ ∀ e ∈ es, ∃ h, e.proposal = proposal avail s h ∧ s.ctrl h = some e.action := by
  induction m generalizing hist raw with
  | zero => simp [walk]
  | succ m ih =>
    cases ha : s.ctrl hist with
    | none => simp [walk,ha]
    | some a =>
      let z := runEntropyCursor 2 a.program raw
      obtain ⟨hl,he⟩ := ih (z.1 :: hist) z.2
      simp only [walk,ha,List.length_cons,List.mem_cons]
      refine ⟨Nat.succ_le_succ hl,?_⟩
      rintro e (rfl|hm)
      · exact ⟨hist,rfl,ha⟩
      · exact he _ hm

theorem length_le (x : Sample n) : (schedule avail x).length ≤ n := by
  unfold schedule rows
  rw [List.length_map]
  unfold log output issued
  refine le_trans ?_ (reached avail x.setup n x.setup.hist (List.ofFn x.raw)).1
  exact List.length_filterMap_le _ _

theorem origin (x : Sample n) (j : Fin (schedule avail x).length) :
    let c := (schedule avail x)[j]
    ∃ h a q, x.setup.ctrl h = some a ∧ x.setup.next h = some q ∧
      c.effects = effects avail q ∧ c.compiled.public_statement.live_snapshot = q.snapshot ∧
      I3.CompileReturn32 c.payment c.compiled := by
  intro c
  let es := (walk x.setup.ctrl (proposal avail x.setup) n x.setup.hist (List.ofFn x.raw)).1
  obtain ⟨e,he,p,hp,_,ho⟩ := provenance x.setup.H es c _ (paired (log avail x) j)
  obtain ⟨h,hx,ha⟩ := (reached avail x.setup n x.setup.hist (List.ofFn x.raw)).2 e he
  rw [hx] at hp
  obtain ⟨q,hq,hc⟩ := Option.bind_eq_some_iff.mp hp
  exact ⟨h,e.action,q,ha,hq,bound_return avail _ q _ hc _ _ ho⟩

theorem compiled (x : Sample n) (j : Fin (schedule avail x).length) :
    I3.CompileReturn32 (schedule avail x)[j].payment (schedule avail x)[j].compiled := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := origin avail x j
  exact h

theorem config (x : Sample n) (j : Fin (schedule avail x).length) :
    ∃ q, (schedule avail x)[j].effects = effects avail q := by
  obtain ⟨_,_,q,_,_,h,_⟩ := origin avail x j
  exact ⟨q,h⟩

#print axioms reached
#print axioms length_le
#print axioms origin
#print axioms compiled
#print axioms config
end AspisE2E.F2Average.Source
