import Couple.Lanes
import Couple.Copies
import b3model.Example
import b3model.Bridge

noncomputable section
namespace V2Model.B3.Build
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3
open V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable (K : Payment.Digest)

theorem valid : Valid (baseB3 (wStmt K) Geom.v2Geometry) (wTraceLog K) :=
  (exactAir _ _ _).mp ⟨wTraceLog_lanes K,copies K⟩

theorem read (r c : ℕ) (hr : r < 1023) (hc : c < 27) :
    cellM (wTraceLog K) r c = wTraceRaw K r c := by
  simp only [cellM,wTraceLog,Equiv.apply_symm_apply,Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (show r < 1024 by omega),Nat.ne_of_lt hr,↓reduceIte]
  rfl

theorem key : rowDigest (wTraceLog K) 12 0 = K := by
  funext i
  unfold rowDigest
  rw [zero_add,read K _ _ (by decide) (by omega)]
  change (if i.val < 24 then wSk K i.val else 0) = _
  simp [wSk,i.isLt,show i.val < 24 by omega]

theorem salt : noteSalt (wTraceLog K) 28 = inputSalt := by
  funext i
  unfold noteSalt
  split
  · rw [read K _ _ (by decide) (by omega)]
    change (if 10+i.val < 24 then wAbs1 K (10+i.val) else 0) = _
    simp [wAbs1,show 10+i.val < 24 by omega,show 10+i.val < 14 by omega]
    rfl
  · rw [read K _ _ (by decide) (by omega)]
    change (if i.val-4 < 24 then wAbs2 (i.val-4) else 0) = _
    simp [wAbs2,show i.val-4 < 24 by omega,show i.val-4 < 6 by omega,
      show i.val-4+4 = i.val by omega]
    rfl

theorem zeroChange : cellM (wTraceLog K) 508 6 = 0 ∧ cellM (wTraceLog K) 1012 10 = 0 := by
  rw [read K 508 6 (by decide) (by decide),read K 1012 10 (by decide) (by decide)]
  exact ⟨rfl,rfl⟩

/-- Necessary condition from both PIN-5 entry guards. -/
def passesChange (a : Witness M) := cellM a 508 6 ≠ 0

theorem rejected : ¬ passesChange (wTraceLog K) := fun ok => ok (zeroChange K).1

def request : PublicPayment := ⟨wData K,wData_validPublic K,⟨1, fun _ => 187, ⟨0, by decide⟩⟩,fun _ => 0⟩

def game : Game d1 Unit (Result × V2.Sound.RO.Digest) 1 1 1 1 where
  start := PublicPayment
  initialView x := request (x 0)
  wallet x _ := request (x 0)
  spend _ _ := One.target
  recipient _ := false
  plaintext _ _ := []
  strategy _ := .pay () fun _ res => .ask (match res with
    | .proof _ b => b
    | _ => []) fun d => .done (PMF.pure (res,d))
  submit p _ _ _ := One.offer p
  accept _ a := ∃ k, a = One.offer (request k)
  inventory _ _ := []
  serial x _ := by
    have z := V2.Redirect.openedB3 (valid (x 0))
    rw [openedWords (valid (x 0)),key,salt] at z
    exact z
  limit := by decide

def menu : Menu game Geom.v2Geometry where
  rows x _ := wTraceLog (x 0)
  valid x _ := valid (x 0)
  key x _ := key (x 0)
  salt x _ := salt (x 0)

#print axioms menu
#print axioms rejected
end V2Model.B3.Build
