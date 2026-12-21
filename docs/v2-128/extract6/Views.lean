import extract5.Chain
import joint3.Combined
import b3witness.ChainFixture

noncomputable section
namespace V2Model.B3Replay.Joint3Wired
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Geom V2.Sound.RO
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2
open V2Model.FG V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2Model.B3Witness.ChainFixture
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {I V : Type} {h n r : ℕ} (g : Game d1 I V h n r 2) (send : Submit g)
    (hacc : g.accept = acceptsB3 2517)
    (menu : Menu g v2Geometry) (P : ReplayLog (I × Option V) V n r 2)

local notation "G" => extended g send
open V2.Cost V2.Cost.CostM V2.Sound.RO.Exchange.Strict.Run

theorem validateOf (hacc : g.accept = acceptsB3 2517) :
    ∀ z a, g.accept z a → Payment.validPublic a.pay :=
  fun z a ha => by rw [hacc] at ha; exact ha.1

local notation "R" => recovery G (batch G P (validateOf g hacc))

/-- Include both supported dialogue laws and all views on which the
reduction evaluates the ledger. The solver log P.trace is a separate object. -/
def Used (x : Keys h) (v : View (I × Option V)) : Prop :=
  (∃ t, P.observe (plan G x) t = v) ∨
  ∃ o, (o ∈ (Retry.real g menu x).support ∨ o ∈ (Sample.sim g x).support) ∧
    projectView (label o) = v

/-- Evaluate the submission on this view, including the actual disclosures. -/
def submitted (x : Keys h) (v : View (I × Option V)) :=
  match v.2.head?.bind Prod.snd with
  | none => (plan g x).submit (erase v)
  | some y => send (g.initialView x) (erase v) ((erase v).2.map (answer g x)) y

theorem submitted_eq (x : Keys h) (v : View (I × Option V)) :
    (plan G x).submit v = submitted g send x v := by
  simp only [submitted,plan,Hist.extended,erase,List.map_map,Function.comp_def,answer]
  rfl

local notation "Mnu" => Hist.rows g send menu

/-- The selector charges comparisons for repeats. A fresh payment has no
matching request, so its rows come from this tape's byte log. -/
theorem freshRows (z : Sample h n r) (i : Fin 2)
    (fr : Live.fresh (plan G z.1).family (view G R z) (offered G R z i)) :
    (allRows G Mnu P z).val i =
      (Pin3.runBatch (P.trace (plan G z.1) z.2) ((plan G z.1).submit (view G R z))).val i := by
  let b := plan G z.1
  let v := P.observe b z.2
  let a := b.submit v i
  have miss : v.2.find? (fun j => (matchesM a (b.family j)).val) = none := by
    apply List.find?_eq_none.mpr
    intro j hj same
    exact fr j hj ((equalBytes _ _).mp same)
  simp only [allRows,bind_val,tabM_val,selectM,findM_val,pure_val]
  rw [miss]
  rfl

def entryOf (a : Offer) (hv : validate a.pay = some a.pay.toStatement) (y : Witness M) :
    SpendEntryB3 := ⟨publicPaymentOfValidated _ _ hv,B3.readRows a.pay.toStatement y⟩

variable (unused : SpendEntryB3)

def replayEntry (z : Sample h n r) (i : Fin 2) : SpendEntryB3 :=
  let a := offered G R z i
  if acc : (G).accept (view G R z).1 a then
    let hv := (validated _ _).mpr ⟨validateOf g hacc _ _ acc,rfl⟩
    ((allRows G Mnu P z).val i).map (entryOf a hv) |>.getD (unused)
  else unused

theorem evaluated (z : Sample h n r) (i : Fin 2) (ok : (R).ok z.1 z.2)
    (acc : (G).accept (view G R z).1 (offered G R z i)) :
    let a := offered G R z i
    ∃ (hv : validate a.pay = some a.pay.toStatement) (y : Witness M),
      (allRows G Mnu P z).val i = some y ∧ Valid (baseB3 a.pay.toStatement v2Geometry) y ∧
      replayEntry g send hacc menu P unused z i = entryOf a hv y ∧
      Spend (entryOf a hv y).pub (entryOf a hv y).wit := by
  intro a
  have hv := (validated _ _).mpr ⟨validateOf g hacc _ _ acc,rfl⟩
  obtain ⟨y,hit,valid⟩ := chosenRows G Mnu P (validateOf g hacc) z ok i acc
  refine ⟨hv,y,hit,valid,?_,(readRows_valid v2Geometry _ _ y hv valid).1⟩
  simp only [replayEntry,dite_eq_left acc,hit,Option.map_some,Option.getD_some,a]

def replayEntries : SpendsB3 G R where
  extractB3 := replayEntry g send hacc menu P unused
  correct z ok := by
    intro i a acc
    obtain ⟨_,_,_,_,eq,sp⟩ := evaluated g send hacc menu P unused z i ok acc
    rw [eq]
    exact ⟨rfl,sp⟩

theorem replayBound : BoundEntries G R (replayEntries g send hacc menu P unused) := by
  intro z ok i a acc
  obtain ⟨hv,_,_,_,eq,_⟩ := evaluated g send hacc menu P unused z i ok acc
  exact ⟨hv,congrArg SpendEntryB3.pub eq⟩

/-- For each view use its own trace for acceptance and its own submitted
offers. Every tape with that observation has a separate solver log. -/
def Binding : Prop :=
  ∀ x v, Used g send menu P x v →
    (plan G x).submit v = submitted g send x v ∧
    ∀ t, P.observe (plan G x) t = v → (R).ok x t → ∀ i,
      let a := submitted g send x v i
      acceptsB3 2517 v.1 a →
      ∃ (hv : validate a.pay = some a.pay.toStatement) (y : Witness M),
        (allRows G Mnu P (x,t)).val i = some y ∧
        Valid (baseB3 a.pay.toStatement v2Geometry) y ∧
        (replayEntries g send hacc menu P unused).extractB3 (x,t) i = entryOf a hv y ∧
        (Live.fresh (plan G x).family v a →
          (Pin3.runBatch (P.trace (plan G x) t) (submitted g send x v)).val i = some y)

theorem atUsed : Binding g send hacc menu P unused := by
  intro x v _
  refine ⟨submitted_eq g send x v,?_⟩
  intro t obs ok i
  rw [← submitted_eq,← obs]
  intro a acc
  rw [← hacc] at acc
  obtain ⟨hv,y,hit,air,eq,_⟩ := evaluated g send hacc menu P unused (x,t) i ok acc
  exact ⟨hv,y,hit,air,eq,fun fr => (freshRows g send hacc menu P (x,t) i fr).symm.trans hit⟩

#print axioms atUsed
#print axioms freshRows
#print axioms replayBound
end V2Model.B3Replay.Joint3Wired
