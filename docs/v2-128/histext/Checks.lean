import histext.Joint
import joint.Dialogue

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Every direction vector indexes a lane and a pair without wraparound. -/
theorem range {d : ℕ} (b : Bits d) : number b < 2^d := by
  induction d with
  | zero => simp [number]
  | succ d ih =>
    have h := ih (fun i => b i.castSucc)
    unfold number at *
    rw [Fin.sum_univ_castSucc,pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last] at *
    split <;> omega

theorem address (b : Bits 23) :
    (lane b).val = number (d := 3) (fun i => b ⟨20+i.val,by omega⟩) ∧
    (index b).val = number (d := 20) (fun i => b ⟨i.val,by omega⟩) :=
  ⟨Nat.mod_eq_of_lt (range _),Nat.mod_eq_of_lt (range _)⟩

/-- The imported D1 byte reader is the PIN-4 reader. -/
theorem wire :
    V2.Cost3.magicPrefix = "ASPIS5F4".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 ∧
    V2.Cost3.magicPrefix ≠ "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
  decide

namespace Example
open Together.Example V2.Sound.RO V2.ZK3.Campaign.Seeded.Online.Wire

def response : Result → Exchange.Bytes
  | .proof _ bs => bs
  | _ => []

def forward : Submit game := fun p _ _ state _ =>
  { One.offer p with proof := response state.1 }

def record (d : Digest) (res : Result) : Live.CampaignOut Unit Out := ([([],d)],[()],res,d)

theorem finalReply (x : Keys 1) (d : Digest) (res : Result) :
    ((plan (extended game forward) x).submit (projectView (label (record d res))) 0).proof =
      response res := by
  rw [submits game forward x _ (by simp [record])]
  rfl

/-- No function of the old arguments can forward all final responses. -/
theorem separates (x : Keys 1) (d : Digest) :
    ¬ ∃ f : View Unit → Fin 1 → Offer, ∀ res,
      f (projectView (record d res)) = offers game forward x (record d res) := by
  rintro ⟨f,h⟩
  have a := congrArg (fun v : Fin 1 → Offer => (v 0).proof)
    ((h .failedSeed).symm.trans (h (.proof 0 [1])))
  change ([] : Exchange.Bytes) = [1] at a
  contradiction

theorem compare :
    Close ((Live.jointCampaign law (Retry.real game menu)).map
      (transcript game forward (openings game (walletOfAir game menu))))
      ((Live.jointCampaign law (Sample.sim game)).map (transcript game forward (derived game)))
      (D 1 1) :=
  privacy game forward menu normalised law meter (by decide)
end Example

open Together
local notation "U" => D1Route.Concrete.auxiliary

set_option exponentiation.threshold 768
set_option maxHeartbeats 700000 in
/-- Illustration with the same auxiliary cap in each of the three
additional searches. Existence of the work logs is a separate premise. -/
theorem illustrations :
    limit 128 U 0 < (2743000000 : ℝ)/10^9/2^37 ∧
    limit 155 U 0 < (659008280 : ℝ)/10^9/2^37 := by
  have rate : 2^96+(U+reserve) = 468476125062759189902433764507648 := by decide
  have upper (level : ℕ) :
      limit level U 0 ≤ (1 : ℝ)/2^130 + (659000012/10^9/2^37 +
        keyCost (2^20+5*2^20) (2^20) (2^40) (2^96+(U+reserve)) 6 +
        searches (design level) (2^96+(U+reserve)) + 0 +
        treeCost level (2^96+(U+reserve))) := by
    unfold limit
    refine add_le_add enclosure.2.2.le ((min_le_right _ _).trans ?_)
    exact add_le_add (add_le_add (add_le_add (add_le_add Figures.recovery96.le
      le_rfl) le_rfl) le_rfl) le_rfl
  constructor
  · refine (upper 128).trans_lt ?_
    rw [rate]
    norm_num [keyCost,FG.Capacity.exclusions,V2.Sound.p,searches,design,treeCost,capped,birthday]
  · refine (upper 155).trans_lt ?_
    rw [rate]
    norm_num [keyCost,FG.Capacity.exclusions,V2.Sound.p,searches,design,treeCost,capped,birthday]

#print axioms range
#print axioms address
#print axioms wire
#print axioms Example.finalReply
#print axioms Example.separates
#print axioms Example.compare
#print axioms illustrations
end V2Model.B3.Hist
