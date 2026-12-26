import Couple.Interface

noncomputable section
namespace V2Model.B3.Scope
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3
open V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Public validation checks the fee and the amount separately. -/
def high (x : Keys 1) : Public := { Build.wData (x 0) with fee := 1073741823 }

theorem publicOK (x : Keys 1) : validPublic (high x) := by
  have h := Build.wData_validPublic (x 0)
  refine ⟨⟨h.1.1,h.1.2.1,?_,?_,h.1.2.2.2.2⟩,h.2⟩
  · change (1073741823 : M).val < 2^30
    decide
  · exact iff_of_false (show (1073741823 : M) ≠ 0 by decide) Build.wAddrOne_ne_zero

def request (x : Keys 1) : PublicPayment :=
  ⟨high x,publicOK x,⟨1, fun _ => 187, ⟨0, by decide⟩⟩,fun _ => 0⟩

def impossible : Redirect3.Game d1 Unit (Result × RO.Digest) 1 1 1 1 :=
  { Build.game with wallet := fun x _ => request x, serial := Build.game.serial }

theorem noRows (x : Keys 1) (geo : Geometry M F G) (a : Witness M) :
    ¬ Valid (baseB3 (impossible.wallet x ()).data.toStatement geo) a := by
  intro h
  obtain ⟨input,paid,change,bound,_,_,_,_,_,withdrawal,balance⟩ :=
    spendB3 geo a (high x) ((validated _ _).mpr ⟨publicOK x,rfl⟩) h
  have pos := (withdrawal rfl).2
  have fee : (high x).fee.val = 1073741823 := by change (1073741823 : M).val = _; decide
  change input.val = paid.val + change.val + (high x).fee.val at balance
  omega

theorem noMenu (geo : Geometry M F G) : ¬ Nonempty (Menu impossible geo) := by
  rintro ⟨m⟩
  exact noRows 0 geo _ (m.valid 0 ())

variable {I V : Type} {h n r k : ℕ} (g : Redirect3.Game d1 I V h n r k)

/-- The index may be a function of all keys. The caller can choose any
adaptive strategy over the indicated family of withdrawals. -/
structure Family : Prop where
  payment : ∀ x i, (g.wallet x i).data = Build.wData (x (g.spend x i).key)
  deposit : ∀ x i, (g.spend x i).path.salt d1 x = Build.inputSalt

def menu (f : Family g) : Menu g Geom.v2Geometry where
  rows x i := Build.wTraceLog (x (g.spend x i).key)
  valid x i := by rw [f.payment]; exact Build.valid _
  key x i := Build.key _
  salt x i := (Build.salt _).trans (f.deposit x i).symm

def experiment (f : Family g) : Experiment g :=
  Retry.experiment g (menu g f) (fun _ _ => Build.wTraceCoeff_normal _)

theorem perKey (f : Family g) (x : Keys h) :
    V2.ZK3.Close (Retry.real g (menu g f) x) (Sample.sim g x) (D n r) :=
  Retry.perKey g (menu g f) x (fun _ => Build.wTraceCoeff_normal _)

#print axioms noMenu
#print axioms menu
#print axioms experiment
#print axioms perKey
end V2Model.B3.Scope
