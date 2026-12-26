import Rank5.Reach
import Rank5.Rows

noncomputable section
namespace V2Model.B3.Rank
open V2.Sound V2.ZK5 V2.ZK5.Honest V2.ZK5.StrictRank
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {Y : Type}
abbrev Decoder (Y : Type) := V F 600 → V F 1622 → V F 270 → PMF Y

def points (e : Enumeration) (i : Pool) :=
  Trial.pointsOf e Trial.Domain.node (Trial.remaining i)

variable (p : Concrete.Points)
local notation "O" => Concrete.blocks p
local notation "B" => Concrete.balance

/-- Retain the joint openings and both complete inactive helper vectors.
A common continuation may also inspect the translated positive coefficients. -/
def observed (f : Decoder Y) (b : V F 270) : PMF Y :=
  (uniformOfFintype ((O).balanced B)).bind fun x =>
    f ((O).openings B x) (keep O B x) (maskPart O B x + b)

theorem translate (ok : four O) (f : Decoder Y) (b c : V F 270) :
    observed p f b = observed p f c := by
  have two : (2 : F) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using IOP.Payment.B3Copy.characteristic 2 (by decide) (by decide)
  obtain ⟨D,clear,fixed,unit⟩ := sectionD O B Concrete.terminal two ok
    (Concrete.spare_zero p) (Concrete.constant_unit p)
  let d := D (b-c)
  have delta : maskPart O B d = b-c := LinearMap.congr_fun unit (b-c)
  let read := fun (a : V F 270) (x : (O).balanced B) =>
    f ((O).openings B x) (keep O B x) (maskPart O B x + a)
  have eq := reindex (Equiv.addRight d) (read b) (read c) (by
    intro x
    change read b x = read c (x+d)
    unfold read
    rw [map_add,map_add,map_add,delta,add_assoc,sub_add_cancel,
      show (O).openings B d = 0 from clear _,show keep O B d = 0 from fixed _,add_zero,add_zero])
  simpa only [PMF.bind_map,Function.id_comp,observed,read] using
    congrArg (fun q : PMF (PMF Y) => q.bind id) eq

/-- A sequence of changes to offsets at fixed successful draws. -/
inductive Changes (e : Enumeration) : PMF Y → PMF Y → Prop
  | same (q) : Changes e q q
  | step (i : Pool) (ok : ¬ miss e i) (f : Decoder Y) (b c : V F 270) :
      Changes e (observed (points e i) f b) (observed (points e i) f c)
  | trans {q r s} : Changes e q r → Changes e r s → Changes e q s

theorem equal {e : Enumeration} {q r : PMF Y} (h : Changes e q r) : q = r := by
  induction h with
  | same => rfl
  | step i ok f b c =>
    have pass := (publishes e Trial.Domain.node i i).mp (not_ne_iff.mp ok)
    exact translate (points e i) pass.2.2.1 f b c
  | trans _ _ a b => exact a.trans b

#print axioms translate
#print axioms equal
end V2Model.B3.Rank
